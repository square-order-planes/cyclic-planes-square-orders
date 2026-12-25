/*
 * impl_b_flint.c
 *
 * Implementation B (Independent Pure-Integer FLINT Verifier):
 * Completely separate C implementation built on FLINT 3.x (nmod_poly, nmod_mat).
 * Uses 100% exact 64-bit integer modular arithmetic (ZERO floats, ZERO doubles,
 * ZERO OpenBLAS, ZERO code shared with Implementation A).
 *
 * Capabilities:
 *   1. Independent primitive polynomial discovery (via FLINT nmod_poly irreducibility
 *      and primitive-order verification with an independent splitmix64 RNG stream)
 *      and independent Singer Baer subplane D0^(B) construction.
 *   2. Direct rank & kernel computation on the UNDECOMPOSED <p0>-reduced second-moment
 *      system (all nd0 row orbits, NOT assuming half-step row collapse or block theorems)
 *      via FLINT nmod_mat_lu and nmod_mat_nullspace.
 *   3. Independent verification of Implementation A's recorded (rank x rank) nonsingular
 *      pivot submatrix certificate (--verify-cert <cert.bin>), plus independent full-row
 *      verification of A's recorded kernel vector, plus verification that D0^(B) != D0^(A)
 *      while exhibiting an explicit multiplier r with r * D0^(A) = D0^(B) (mod v2).
 *   4. Exact Hensel lift mod p^2 (e.g. m=361, p=13^2=169) verified against all rows mod p^2.
 *
 * Build:
 *   gcc -O3 -march=native -fopenmp -Wall -Wextra -o impl_b_flint impl_b_flint.c -lflint -lgmp -lm
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <omp.h>
#include <flint/flint.h>
#include <flint/nmod.h>
#include <flint/nmod_poly.h>
#include <flint/nmod_poly_factor.h>
#include <flint/nmod_mat.h>
#include <flint/ulong_extras.h>

static double wall_s(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

/* Independent splitmix64 PRNG (different algorithm & seeding from Impl A) */
static uint64_t sm64_state;
static uint64_t sm64_next(void) {
    uint64_t z = (sm64_state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static uint64_t fnv1a_i32(const int32_t *a, int n) {
    uint64_t h = 14695981039346656037ULL;
    for (int i = 0; i < n; i++) {
        h ^= (uint64_t)(uint32_t)a[i];
        h *= 1099511628211ULL;
    }
    return h;
}

static int cmp_i32(const void *a, const void *b) {
    int32_t x = *(const int32_t *)a, y = *(const int32_t *)b;
    return (x > y) - (x < y);
}

#define MAX_DEG 64

/* Find a primitive monic polynomial of degree deg over GF(p0) using FLINT nmod_poly */
static void flint_find_prim_poly(ulong p0, int deg, uint64_t seed_b, int32_t *coeffs_out) {
    ulong order = 1;
    for (int i = 0; i < deg; i++) order *= p0;
    order -= 1;

    n_factor_t fac;
    n_factor_init(&fac);
    n_factor(&fac, order, 1);

    sm64_state = 0x517cc1b727220a95ULL ^ (seed_b * 0x94d049bb133111ebULL)
                 ^ ((uint64_t)p0 << 17) ^ ((uint64_t)deg << 3);

    nmod_poly_t f, finv, xp;
    nmod_poly_init(f, p0);
    nmod_poly_init(finv, p0);
    nmod_poly_init(xp, p0);

    for (;;) {
        nmod_poly_zero(f);
        nmod_poly_set_coeff_ui(f, 0, 1 + (sm64_next() % (p0 - 1)));
        for (int i = 1; i < deg; i++)
            nmod_poly_set_coeff_ui(f, i, sm64_next() % p0);
        nmod_poly_set_coeff_ui(f, deg, 1);

        if (!nmod_poly_is_irreducible(f)) continue;
        nmod_poly_reverse(finv, f, deg + 1);
        nmod_poly_inv_series(finv, finv, deg + 1);

        int prim = 1;
        for (int i = 0; i < fac.num; i++) {
            nmod_poly_powmod_x_ui_preinv(xp, order / fac.p[i], f, finv);
            if (nmod_poly_is_one(xp)) { prim = 0; break; }
        }
        if (prim) {
            for (int i = 0; i <= deg; i++) coeffs_out[i] = (int32_t)nmod_poly_get_coeff_ui(f, i);
            break;
        }
    }
    nmod_poly_clear(f);
    nmod_poly_clear(finv);
    nmod_poly_clear(xp);
}

typedef struct {
    int p0, r0, m, v1, v2, deg;
    int32_t prim_poly[MAX_DEG];
    int32_t *D0;
    uint8_t *is_D0, *is_K, *T;
    int nY0, nd0;
    int32_t *Y_rep, *Y_len, *D_rep;
    uint64_t D0_hash;
} SingerB;

static void build_singer_b_from_poly(int p0, int r0, const int32_t *poly_in, SingerB *sb) {
    memset(sb, 0, sizeof(*sb));
    sb->p0 = p0; sb->r0 = r0;
    int m = 1;
    for (int i = 0; i < r0; i++) m *= p0;
    sb->m = m;
    sb->v1 = m * m - m + 1;
    sb->v2 = m * m + m + 1;
    sb->deg = 3 * r0;
    int deg = sb->deg, v2 = sb->v2;
    memcpy(sb->prim_poly, poly_in, sizeof(int32_t) * (size_t)(deg + 1));

    /* Use FLINT nmod_poly to compute Frobenius matrix F(x) = x^m mod f */
    nmod_poly_t f, finv, base, xm, xm2;
    nmod_poly_init(f, (ulong)p0);
    nmod_poly_init(finv, (ulong)p0);
    nmod_poly_init(base, (ulong)p0);
    nmod_poly_init(xm, (ulong)p0);
    nmod_poly_init(xm2, (ulong)p0);
    for (int i = 0; i <= deg; i++) nmod_poly_set_coeff_ui(f, i, (ulong)poly_in[i]);
    if (!nmod_poly_is_irreducible(f)) {
        fprintf(stderr, "FATAL (Impl B): supplied polynomial is not irreducible!\n");
        exit(1);
    }
    nmod_poly_reverse(finv, f, deg + 1);
    nmod_poly_inv_series(finv, finv, deg + 1);

    ulong Tr[MAX_DEG][MAX_DEG];
    memset(Tr, 0, sizeof(Tr));
    for (int j = 0; j < deg; j++) {
        nmod_poly_zero(base);
        nmod_poly_set_coeff_ui(base, j, 1);
        nmod_poly_powmod_ui_binexp_preinv(xm, base, (ulong)m, f, finv);
        nmod_poly_powmod_ui_binexp_preinv(xm2, xm, (ulong)m, f, finv);
        for (int i = 0; i < deg; i++) {
            ulong v = (i == j ? 1UL : 0UL)
                    + nmod_poly_get_coeff_ui(xm, i)
                    + nmod_poly_get_coeff_ui(xm2, i);
            Tr[i][j] = v % (ulong)p0;
        }
    }
    nmod_poly_clear(finv); nmod_poly_clear(base); nmod_poly_clear(xm); nmod_poly_clear(xm2);

    /* Walk x^k mod f for k = 0..v2-1 */
    sb->D0 = (int32_t *)malloc((size_t)(m + 1) * sizeof(int32_t));
    sb->is_D0 = (uint8_t *)calloc((size_t)v2, 1);
    ulong cur[MAX_DEG] = {0}, nxt[MAX_DEG] = {0};
    cur[0] = 1;
    int cnt = 0;
    for (int k = 0; k < v2; k++) {
        int is_zero = 1;
        for (int r = 0; r < deg; r++) {
            ulong s = 0;
            for (int c = 0; c < deg; c++) s += Tr[r][c] * cur[c];
            if (s % (ulong)p0 != 0) { is_zero = 0; break; }
        }
        if (is_zero) {
            if (cnt >= m + 1) { fprintf(stderr, "FATAL (Impl B): |D0| > m+1\n"); exit(1); }
            sb->D0[cnt++] = k;
            sb->is_D0[k] = 1;
        }
        ulong top = cur[deg - 1];
        nxt[0] = 0;
        for (int i = 1; i < deg; i++) nxt[i] = cur[i - 1];
        if (top) {
            for (int i = 0; i < deg; i++) {
                ulong sub = (top * (ulong)poly_in[i]) % (ulong)p0;
                nxt[i] = (nxt[i] + (ulong)p0 - sub) % (ulong)p0;
            }
        }
        memcpy(cur, nxt, sizeof(ulong) * (size_t)deg);
    }
    nmod_poly_clear(f);
    if (cnt != m + 1) { fprintf(stderr, "FATAL (Impl B): |D0|=%d != %d\n", cnt, m + 1); exit(1); }

    /* Canonicalize 0 not in D0 if 3 | v2 */
    if (v2 % 3 == 0 && sb->is_D0[0]) {
        int shift = (!sb->is_D0[v2 / 3]) ? (2 * v2) / 3 : (v2 / 3);
        memset(sb->is_D0, 0, (size_t)v2);
        for (int i = 0; i <= m; i++) {
            sb->D0[i] = (sb->D0[i] + shift) % v2;
            sb->is_D0[sb->D0[i]] = 1;
        }
    }

    /* Independently verify D0 is a p0-fixed PDS in Z_{v2} */
    uint8_t *seen = (uint8_t *)calloc((size_t)v2, 1);
    for (int i = 0; i <= m; i++) {
        if (!sb->is_D0[(int)(((int64_t)p0 * sb->D0[i]) % v2)]) {
            fprintf(stderr, "FATAL (Impl B): D0 not p0-fixed!\n"); exit(1);
        }
        for (int j = 0; j <= m; j++) {
            if (i == j) continue;
            int d = sb->D0[i] - sb->D0[j];
            if (d < 0) d += v2;
            if (d == 0 || seen[d]) { fprintf(stderr, "FATAL (Impl B): D0 not PDS!\n"); exit(1); }
            seen[d] = 1;
        }
    }
    free(seen);

    /* Build K(D0) and T */
    uint8_t *sums = (uint8_t *)calloc((size_t)v2, 1);
    for (int i = 0; i <= m; i++)
        for (int j = i; j <= m; j++)
            sums[(sb->D0[i] + sb->D0[j]) % v2] = 1;

    sb->is_K = (uint8_t *)calloc((size_t)v2, 1);
    sb->T = (uint8_t *)calloc((size_t)v2, 1);
    int inv2 = (v2 + 1) / 2;
    int kcnt = 0;
    for (int u = 0; u < v2; u++) {
        if (sb->is_D0[u]) sb->T[u] = 1;
        if (!sums[u]) {
            int y = (int)(((int64_t)u * inv2) % v2);
            sb->is_K[y] = 1;
            sb->T[y] = 2;
            kcnt++;
        }
    }
    free(sums);
    if (kcnt != (sb->v1 - 1) / 2) { fprintf(stderr, "FATAL (Impl B): |K| mismatch\n"); exit(1); }

    /* Partition K \ {0} into <p0>-orbits */
    uint8_t *vis = (uint8_t *)calloc((size_t)v2, 1);
    sb->Y_rep = (int32_t *)malloc((size_t)(kcnt + 1) * sizeof(int32_t));
    sb->Y_len = (int32_t *)malloc((size_t)(kcnt + 1) * sizeof(int32_t));
    sb->nY0 = 0;
    for (int y = 1; y < v2; y++) {
        if (!sb->is_K[y] || vis[y]) continue;
        int len = 0, c = y;
        while (!vis[c]) {
            vis[c] = 1; len++;
            c = (int)(((int64_t)c * p0) % v2);
        }
        sb->Y_rep[sb->nY0] = y;
        sb->Y_len[sb->nY0] = len;
        sb->nY0++;
    }

    /* Partition Z_{v2} \ {0} into <-1, p0>-orbits (UNDECOMPOSED: ALL nd0 rows kept!) */
    memset(vis, 0, (size_t)v2);
    sb->D_rep = (int32_t *)malloc((size_t)(v2 / 2 + 1) * sizeof(int32_t));
    sb->nd0 = 0;
    for (int d = 1; d < v2; d++) {
        if (vis[d]) continue;
        int c = d;
        while (!vis[c]) {
            vis[c] = 1;
            vis[(v2 - c) % v2] = 1;
            c = (int)(((int64_t)c * p0) % v2);
        }
        sb->D_rep[sb->nd0++] = d;
    }
    free(vis);

    int32_t *D0s = (int32_t *)malloc((size_t)(m + 1) * sizeof(int32_t));
    memcpy(D0s, sb->D0, sizeof(int32_t) * (size_t)(m + 1));
    qsort(D0s, (size_t)(m + 1), sizeof(int32_t), cmp_i32);
    sb->D0_hash = fnv1a_i32(D0s, m + 1);
    free(D0s);
}

static void free_singer_b(SingerB *sb) {
    free(sb->D0); free(sb->is_D0); free(sb->is_K); free(sb->T);
    free(sb->Y_rep); free(sb->Y_len); free(sb->D_rep);
}

/* Verify explicit isomorphism r * D0_A + g = D0_B (mod v2) */
static int find_baer_iso(const SingerB *A, const SingerB *B, int *out_r, int *out_g) {
    int v2 = A->v2, m = A->m;
    int a_unit = -1;
    for (int i = 0; i <= m; i++) {
        if (n_gcd((ulong)A->D0[i], (ulong)v2) == 1) { a_unit = A->D0[i]; break; }
    }
    if (a_unit < 0) return 0;
    ulong inv_a = n_invmod((ulong)a_unit, (ulong)v2);
    int gs[3] = {0, v2 / 3, (2 * v2) / 3};
    int ng = (v2 % 3 == 0) ? 3 : 1;
    for (int gi = 0; gi < ng; gi++) {
        int g = gs[gi];
        for (int i = 0; i <= m; i++) {
            ulong diff = (ulong)((B->D0[i] - g + v2) % v2);
            ulong r = n_mulmod2_preinv(diff, inv_a, (ulong)v2, n_preinvert_limb((ulong)v2));
            if (n_gcd(r, (ulong)v2) != 1) continue;
            int ok = 1;
            for (int j = 0; j <= m; j++) {
                int y = (int)(((uint64_t)r * (uint64_t)A->D0[j] + (uint64_t)g) % (uint64_t)v2);
                if (!B->is_D0[y]) { ok = 0; break; }
            }
            if (ok) { *out_r = (int)r; *out_g = g; return 1; }
        }
    }
    return 0;
}

/* Fill FLINT nmod_mat_t M for given row_d[0..nrows-1] and col_oid[0..ncols-1] at eigenvalue lam mod p */
static void fill_nmod_mat(const SingerB *sb, nmod_mat_t M, ulong p, ulong lam,
                          int nrows, const int32_t *row_d, int ncols, const int32_t *col_oid) {
    int v2 = sb->v2;
    int maxL = 3 * sb->r0;
    ulong *lp = (ulong *)malloc((size_t)maxL * sizeof(ulong));
    lp[0] = 1 % p;
    for (int t = 1; t < maxL; t++) lp[t] = (lp[t - 1] * lam) % p;

    int32_t *oy = (int32_t *)malloc((size_t)ncols * (size_t)maxL * sizeof(int32_t));
    int32_t *ol = (int32_t *)malloc((size_t)ncols * sizeof(int32_t));
    for (int c = 0; c < ncols; c++) {
        int j = col_oid[c];
        int L = sb->Y_len[j];
        ol[c] = L;
        int cur = sb->Y_rep[j];
        for (int t = 0; t < L; t++) {
            oy[(size_t)c * maxL + t] = cur;
            cur = (int)(((int64_t)cur * sb->p0) % v2);
        }
    }

    const uint8_t *T = sb->T;
    #pragma omp parallel for schedule(static)
    for (int i = 0; i < nrows; i++) {
        int d = row_d[i];
        int dm = v2 - d;
        ulong *rowptr = nmod_mat_entry_ptr(M, i, 0);
        for (int c = 0; c < ncols; c++) {
            int L = ol[c];
            const int32_t *yc = oy + (size_t)c * maxL;
            __uint128_t s = 0;
            for (int t = 0; t < L; t++) {
                int y = yc[t];
                int pa = y + d;  if (pa >= v2) pa -= v2;
                int pb = y + dm; if (pb >= v2) pb -= v2;
                ulong w = (ulong)T[pa] + (ulong)T[pb];
                if (w) s += (__uint128_t)w * lp[t];
            }
            rowptr[c] = (ulong)(s % p);
        }
    }
    free(lp); free(oy); free(ol);
}

/* Verify a kernel vector ker[0..ncols-1] mod modM against ALL nd0 unreduced rows (including half-step!) */
static int verify_ker_all_nd0(const SingerB *sb, ulong modM, ulong lam_M,
                              int ncols, const int32_t *col_oid, const uint64_t *ker) {
    int v2 = sb->v2;
    uint64_t *z = (uint64_t *)calloc((size_t)v2, sizeof(uint64_t));
    int nz = 0;
    for (int c = 0; c < ncols; c++) {
        uint64_t v = ker[c] % modM;
        if (!v) continue;
        nz++;
        int j = col_oid[c];
        int L = sb->Y_len[j];
        int cur = sb->Y_rep[j];
        for (int t = 0; t < L; t++) {
            z[cur] = v;
            cur = (int)(((int64_t)cur * sb->p0) % v2);
            v = (uint64_t)(((__uint128_t)v * lam_M) % modM);
        }
    }
    if (nz == 0) { free(z); return 0; }
    int *sy = (int *)malloc((size_t)v2 * sizeof(int));
    uint64_t *sz = (uint64_t *)malloc((size_t)v2 * sizeof(uint64_t));
    int ns = 0;
    for (int y = 0; y < v2; y++) if (z[y]) { sy[ns] = y; sz[ns] = z[y]; ns++; }
    free(z);

    int fails = 0;
    const uint8_t *T = sb->T;
    #pragma omp parallel for reduction(+:fails) schedule(static)
    for (int i = 0; i < sb->nd0; i++) {
        int d = sb->D_rep[i];
        int dm = v2 - d;
        __uint128_t acc = 0;
        for (int s = 0; s < ns; s++) {
            int y = sy[s];
            int pa = y + d;  if (pa >= v2) pa -= v2;
            int pb = y + dm; if (pb >= v2) pb -= v2;
            ulong w = (ulong)T[pa] + (ulong)T[pb];
            if (w) acc += (__uint128_t)sz[s] * w;
        }
        if ((uint64_t)(acc % modM) != 0) fails++;
    }
    free(sy); free(sz);
    return (fails == 0);
}

/* Certificate header (must match blas_rank_solver.c binary layout) */
#define CERT_MAGIC 0x524B435452454331ULL

typedef struct {
    uint64_t magic;
    int32_t p0, r0, m, v1, v2;
    uint64_t p, lam, seed, D0_hash;
    int32_t deg;
    int32_t prim_poly[MAX_DEG];
    int32_t nrows, ncols, rank, nfree;
} CertHeader;

static void save_cert_b(const char *path, const SingerB *sb, ulong p, ulong lam, uint64_t seed_b,
                        int nrows, int ncols, int rank, const int32_t *piv_rows_d, const int32_t *piv_cols_oid,
                        int nfree, const int32_t *free_cols_oid, const uint64_t *ker) {
    FILE *fp = fopen(path, "wb");
    if (!fp) { fprintf(stderr, "FATAL: cannot write %s\n", path); exit(1); }
    CertHeader h;
    memset(&h, 0, sizeof(h));
    h.magic = CERT_MAGIC;
    h.p0 = sb->p0; h.r0 = sb->r0; h.m = sb->m; h.v1 = sb->v1; h.v2 = sb->v2;
    h.p = p; h.lam = lam; h.seed = seed_b; h.D0_hash = sb->D0_hash;
    h.deg = sb->deg;
    memcpy(h.prim_poly, sb->prim_poly, sizeof(int32_t) * (size_t)(sb->deg + 1));
    h.nrows = nrows; h.ncols = ncols; h.rank = rank; h.nfree = nfree;
    fwrite(&h, sizeof(h), 1, fp);
    fwrite(piv_rows_d, sizeof(int32_t), (size_t)rank, fp);
    fwrite(piv_cols_oid, sizeof(int32_t), (size_t)rank, fp);
    if (nfree > 0) fwrite(free_cols_oid, sizeof(int32_t), (size_t)nfree, fp);
    if (ker) fwrite(ker, sizeof(uint64_t), (size_t)ncols, fp);
    fclose(fp);
}

/* Solve undecomposed <p0>-reduced system directly using FLINT nmod_mat_lu + optional Hensel lift mod p^2 */
static void run_undecomposed(int p0, int r0, ulong p, int lift_p2, uint64_t seed_b,
                             const char *cert_out, const char *cert_p2_out) {
    double t0 = wall_s();
    int32_t poly[MAX_DEG] = {0};
    flint_find_prim_poly((ulong)p0, 3 * r0, seed_b, poly);
    SingerB sb;
    build_singer_b_from_poly(p0, r0, poly, &sb);
    double t_od = wall_s() - t0;

    ulong lam = ((ulong)p0 * (ulong)p0) % p;
    int32_t *col_oid = (int32_t *)malloc((size_t)sb.nY0 * sizeof(int32_t));
    int ncols = 0;
    for (int j = 0; j < sb.nY0; j++) {
        if (n_powmod2(lam, (ulong)sb.Y_len[j], p) == 1) col_oid[ncols++] = j;
    }
    int nrows = sb.nd0; /* UNDECOMPOSED: ALL nd0 row orbits including half-step rows! */

    printf("==================================================================================\n");
    printf("[IMPL B - FLINT nmod_mat] m=%d (%d^%d) | v1=%d | v2=%d | seed_b=%llu | D0_hash=%016llx | od=%.2fs\n",
           sb.m, p0, r0, sb.v1, sb.v2, (unsigned long long)seed_b, (unsigned long long)sb.D0_hash, t_od);
    printf("  prim_poly(deg %d): [", sb.deg);
    for (int i = 0; i <= sb.deg; i++) printf("%d%s", sb.prim_poly[i], i < sb.deg ? "," : "]\n");
    printf("  UNDECOMPOSED <p0>-reduced system: p=%lu lam=%lu dims=%dx%d (%.2f GB)\n",
           p, lam, nrows, ncols, (double)nrows * (double)ncols * 8.0 / 1e9);
    fflush(stdout);

    double tb = wall_s();
    nmod_mat_t M;
    nmod_mat_init(M, nrows, ncols, p);
    fill_nmod_mat(&sb, M, p, lam, nrows, sb.D_rep, ncols, col_oid);
    double dt_b = wall_s() - tb;

    double te = wall_s();
    /* Extract full LU with row permutation P to get pivot rows & cols directly! */
    slong *P = (slong *)malloc((size_t)nrows * sizeof(slong));
    slong rk = nmod_mat_lu(P, M, 0);
    double dt_lu = wall_s() - te;
    slong co = (slong)ncols - rk;

    /* Identify pivot columns and free column from upper triangular factor U in M */
    int32_t *piv_rows_d = (int32_t *)malloc((size_t)rk * sizeof(int32_t));
    int32_t *piv_cols_oid = (int32_t *)malloc((size_t)rk * sizeof(int32_t));
    int32_t *piv_cols_idx = (int32_t *)malloc((size_t)rk * sizeof(int32_t));
    int32_t *free_cols_idx = (int32_t *)malloc((size_t)(co > 0 ? co : 1) * sizeof(int32_t));
    int32_t *free_cols_oid = (int32_t *)malloc((size_t)(co > 0 ? co : 1) * sizeof(int32_t));
    int cur_r = 0, nf = 0;
    for (int c = 0; c < ncols; c++) {
        if (cur_r < rk && nmod_mat_entry(M, cur_r, c) != 0) {
            piv_rows_d[cur_r] = sb.D_rep[P[cur_r]];
            piv_cols_idx[cur_r] = c;
            piv_cols_oid[cur_r] = col_oid[c];
            cur_r++;
        } else {
            free_cols_idx[nf] = c;
            free_cols_oid[nf] = col_oid[c];
            nf++;
        }
    }
    if (cur_r != rk || nf != co) {
        fprintf(stderr, "FATAL (Impl B): LU pivot scan mismatch (%d/%ld, %d/%ld)\n", cur_r, rk, nf, co);
        exit(1);
    }

    uint64_t *ker = NULL;
    int ker_ok = 0;
    if (co == 1) {
        int fc = free_cols_idx[0];
        ker = (uint64_t *)calloc((size_t)ncols, sizeof(uint64_t));
        ker[fc] = 1;
        for (slong r = rk - 1; r >= 0; r--) {
            int pc = piv_cols_idx[r];
            __uint128_t s = 0;
            const ulong *urow = nmod_mat_entry_ptr(M, r, 0);
            for (int c = pc + 1; c < ncols; c++) {
                if (urow[c] && ker[c]) s += (__uint128_t)urow[c] * ker[c];
            }
            ulong rhs = (p - (ulong)(s % p)) % p;
            ulong diag = urow[pc];
            ker[pc] = (rhs * n_invmod(diag, p)) % p;
        }
        /* Normalize first nonzero entry to 1 */
        ulong ninv = 1;
        for (int c = 0; c < ncols; c++) if (ker[c]) { ninv = n_invmod(ker[c], p); break; }
        for (int c = 0; c < ncols; c++) ker[c] = (ker[c] * ninv) % p;
        ker_ok = verify_ker_all_nd0(&sb, p, lam, ncols, col_oid, ker);
    }

    printf("  [RESULT B] p=%lu: rk=%ld / %d, corank=%ld, ker_all_nd0_ok=%d | bld=%.2fs lu=%.2fs\n",
           p, rk, ncols, co, ker_ok, dt_b, dt_lu);
    fflush(stdout);

    if (co != 1 || !ker_ok) {
        fprintf(stderr, "FATAL (Impl B): expected corank=1 and ker_ok=1!\n");
        exit(1);
    }

    if (cert_out) {
        save_cert_b(cert_out, &sb, p, lam, seed_b, nrows, ncols, (int)rk,
                    piv_rows_d, piv_cols_oid, (int)co, free_cols_oid, ker);
        printf("  [CERT B SAVED] %s\n", cert_out);
    }

    /* Optional exact Hensel lift to Z/p^2 Z (e.g. m=361, p=13^2=169) */
    if (lift_p2) {
        double tl = wall_s();
        ulong p2 = p * p;
        ulong lam2 = ((ulong)p0 * (ulong)p0) % p2;
        int fc = free_cols_idx[0];
        /* Compute residual r_i = (M_p2 * ker)[piv_row_i] / p mod p for i = 0..rk-1 */
        int maxL = 3 * sb.r0;
        ulong *lp2 = (ulong *)malloc((size_t)maxL * sizeof(ulong));
        lp2[0] = 1;
        for (int t = 1; t < maxL; t++) lp2[t] = (lp2[t - 1] * lam2) % p2;
        nmod_mat_t rhs_v;
        nmod_mat_init(rhs_v, rk, 1, p);
        #pragma omp parallel for schedule(static)
        for (slong i = 0; i < rk; i++) {
            int d = piv_rows_d[i];
            int dm = sb.v2 - d;
            __uint128_t acc = 0;
            for (int c = 0; c < ncols; c++) {
                int j = col_oid[c];
                int L = sb.Y_len[j];
                int cur = sb.Y_rep[j];
                uint64_t entry = 0;
                for (int t = 0; t < L; t++) {
                    int pa = cur + d;  if (pa >= sb.v2) pa -= sb.v2;
                    int pb = cur + dm; if (pb >= sb.v2) pb -= sb.v2;
                    ulong w = (ulong)sb.T[pa] + (ulong)sb.T[pb];
                    if (w) entry = (entry + w * lp2[t]) % p2;
                    cur = (int)(((int64_t)cur * sb.p0) % sb.v2);
                }
                acc += (__uint128_t)entry * ker[c];
            }
            ulong rmod = (ulong)(acc % p2);
            if (rmod % p != 0) {
                fprintf(stderr, "FATAL (Impl B Hensel): residual not div by p!\n");
                exit(1);
            }
            nmod_mat_entry(rhs_v, i, 0) = (p - (rmod / p)) % p;
        }
        free(lp2);

        /* Solve L * U_piv * delta = rhs_v mod p using already-factored M (with row perm P applied to rhs_v?
           No! piv_rows_d[i] = sb.D_rep[P[i]], so rhs_v[i] IS ALREADY permuted by P!!) */
        /* Forward substitution: L * y = rhs_v (L is unit lower in M[0..rk-1, 0..rk-1]) */
        ulong *y = (ulong *)malloc((size_t)rk * sizeof(ulong));
        for (slong i = 0; i < rk; i++) {
            __uint128_t s = nmod_mat_entry(rhs_v, i, 0);
            const ulong *lrow = nmod_mat_entry_ptr(M, i, 0);
            for (slong j = 0; j < i; j++) s += (__uint128_t)(p - lrow[j]) * y[j];
            y[i] = (ulong)(s % p);
        }
        /* Backward substitution: U_piv * delta = y */
        uint64_t *ker2 = (uint64_t *)calloc((size_t)ncols, sizeof(uint64_t));
        for (int c = 0; c < ncols; c++) ker2[c] = ker[c];
        ulong *delta = (ulong *)calloc((size_t)ncols, sizeof(ulong));
        delta[fc] = 0;
        for (slong i = rk - 1; i >= 0; i--) {
            int pc = piv_cols_idx[i];
            __uint128_t s = y[i];
            const ulong *urow = nmod_mat_entry_ptr(M, i, 0);
            for (slong j = i + 1; j < rk; j++) {
                int c = piv_cols_idx[j];
                if (urow[c] && delta[c]) s += (__uint128_t)(p - urow[c]) * delta[c];
            }
            delta[pc] = ((ulong)(s % p) * n_invmod(urow[pc], p)) % p;
        }
        for (int c = 0; c < ncols; c++) ker2[c] = (ker[c] + p * delta[c]) % p2;
        /* Normalize first unit entry to 1 mod p^2 */
        ulong ninv2 = 1;
        for (int c = 0; c < ncols; c++) {
            if (ker2[c] % p != 0) { ninv2 = n_invmod(ker2[c], p2); break; }
        }
        for (int c = 0; c < ncols; c++) ker2[c] = (ker2[c] * ninv2) % p2;
        int ok2 = verify_ker_all_nd0(&sb, p2, lam2, ncols, col_oid, ker2);
        printf("  [HENSEL LIFT Z/%luZ] all_nd0_rows_ok=%d (%.2fs)\n", p2, ok2, wall_s() - tl);
        if (!ok2) { fprintf(stderr, "FATAL (Impl B): Z/p^2Z lift verification failed!\n"); exit(1); }
        if (cert_p2_out) {
            save_cert_b(cert_p2_out, &sb, p2, lam2, seed_b, nrows, ncols, (int)rk,
                        piv_rows_d, piv_cols_oid, (int)co, free_cols_oid, ker2);
            printf("  [CERT B p^2 SAVED] %s\n", cert_p2_out);
        }
        free(y); free(delta); free(ker2); nmod_mat_clear(rhs_v);
    }

    nmod_mat_clear(M);
    free(P); free(col_oid); free(piv_rows_d); free(piv_cols_oid);
    free(piv_cols_idx); free(free_cols_idx); free(free_cols_oid); free(ker);
    free_singer_b(&sb);
}

/* Verify Implementation A's recorded (rank x rank) pivot submatrix certificate via FLINT nmod_mat_lu */
static void run_verify_cert(const char *cert_path, uint64_t compare_seed_b, const char *lift_p2_out) {
    FILE *fp = fopen(cert_path, "rb");
    if (!fp) { fprintf(stderr, "FATAL: cannot open %s\n", cert_path); exit(1); }
    CertHeader h;
    if (fread(&h, sizeof(h), 1, fp) != 1 || h.magic != CERT_MAGIC) {
        fprintf(stderr, "FATAL: invalid cert header in %s\n", cert_path); exit(1);
    }
    int32_t *prow_d = (int32_t *)malloc((size_t)h.rank * sizeof(int32_t));
    int32_t *pcol_o = (int32_t *)malloc((size_t)h.rank * sizeof(int32_t));
    int32_t *fcol_o = (h.nfree > 0) ? (int32_t *)malloc((size_t)h.nfree * sizeof(int32_t)) : NULL;
    uint64_t *ker = (h.nfree == 1) ? (uint64_t *)malloc((size_t)h.ncols * sizeof(uint64_t)) : NULL;
    if (fread(prow_d, sizeof(int32_t), (size_t)h.rank, fp) != (size_t)h.rank) exit(1);
    if (fread(pcol_o, sizeof(int32_t), (size_t)h.rank, fp) != (size_t)h.rank) exit(1);
    if (h.nfree > 0 && fread(fcol_o, sizeof(int32_t), (size_t)h.nfree, fp) != (size_t)h.nfree) exit(1);
    if (ker && fread(ker, sizeof(uint64_t), (size_t)h.ncols, fp) != (size_t)h.ncols) exit(1);
    fclose(fp);

    SingerB sa;
    build_singer_b_from_poly(h.p0, h.r0, h.prim_poly, &sa);
    if (sa.D0_hash != h.D0_hash) {
        fprintf(stderr, "FATAL (Impl B): D0_hash mismatch (%016llx vs %016llx)!\n",
                (unsigned long long)sa.D0_hash, (unsigned long long)h.D0_hash);
        exit(1);
    }

    /* Also check distinctness & explicit isomorphism vs Impl B's own primitive polynomial */
    if (compare_seed_b > 0) {
        int32_t poly_b[MAX_DEG] = {0};
        flint_find_prim_poly((ulong)h.p0, 3 * h.r0, compare_seed_b, poly_b);
        SingerB sb;
        build_singer_b_from_poly(h.p0, h.r0, poly_b, &sb);
        int iso_r = 0, iso_g = 0;
        int iso_ok = find_baer_iso(&sa, &sb, &iso_r, &iso_g);
        printf("  [BAER CROSS-CHECK] D0_A=%016llx vs D0_B(seed=%llu)=%016llx (distinct=%d, iso r=%d g=%d ok=%d)\n",
               (unsigned long long)sa.D0_hash, (unsigned long long)compare_seed_b,
               (unsigned long long)sb.D0_hash, (sa.D0_hash != sb.D0_hash), iso_r, iso_g, iso_ok);
        free_singer_b(&sb);
    }

    /* Independently verify A's kernel vector on ALL nd0 rows */
    int32_t *active_cols = (int32_t *)malloc((size_t)sa.nY0 * sizeof(int32_t));
    int nc = 0;
    for (int j = 0; j < sa.nY0; j++) {
        if (n_powmod2((ulong)h.lam, (ulong)sa.Y_len[j], (ulong)h.p) == 1) active_cols[nc++] = j;
    }
    if (nc != h.ncols) { fprintf(stderr, "FATAL: active ncols mismatch (%d != %d)\n", nc, h.ncols); exit(1); }
    int ker_ok = ker ? verify_ker_all_nd0(&sa, (ulong)h.p, (ulong)h.lam, nc, active_cols, ker) : 1;

    /* Independently verify A's (rank x rank) pivot submatrix is nonsingular mod p via FLINT nmod_mat_lu */
    double tb = wall_s();
    nmod_mat_t S;
    nmod_mat_init(S, h.rank, h.rank, (ulong)h.p);
    fill_nmod_mat(&sa, S, (ulong)h.p, (ulong)h.lam, h.rank, prow_d, h.rank, pcol_o);
    double dt_b = wall_s() - tb;

    double te = wall_s();
    slong *P = (slong *)malloc((size_t)h.rank * sizeof(slong));
    slong rk = nmod_mat_lu(P, S, 0);
    double dt_lu = wall_s() - te;
    int ok = (rk == h.rank && ker_ok);

    printf("[VERIFY-CERT B (FLINT)] %s: m=%d p=%llu lam=%llu sub=%dx%d => rk=%ld, ker_all_rows=%d (%s) | bld=%.2fs lu=%.2fs\n",
           cert_path, sa.m, (unsigned long long)h.p, (unsigned long long)h.lam,
           h.rank, h.rank, rk, ker_ok, ok ? "NONSINGULAR CERTIFIED" : "FAILED", dt_b, dt_lu);
    fflush(stdout);

    if (ok && lift_p2_out && ker) {
        double tl = wall_s();
        ulong p = (ulong)h.p, p2 = p * p;
        ulong lam2 = ((ulong)h.p0 * (ulong)h.p0) % p2;
        int maxL = 3 * sa.r0;
        ulong *lp2 = (ulong *)malloc((size_t)maxL * sizeof(ulong));
        lp2[0] = 1;
        for (int t = 1; t < maxL; t++) lp2[t] = (lp2[t - 1] * lam2) % p2;
        ulong *rhs_raw = (ulong *)malloc((size_t)h.rank * sizeof(ulong));
        #pragma omp parallel for schedule(static)
        for (int i = 0; i < h.rank; i++) {
            int d = prow_d[i], dm = sa.v2 - d;
            __uint128_t acc = 0;
            for (int c = 0; c < nc; c++) {
                int j = active_cols[c], L = sa.Y_len[j], cur = sa.Y_rep[j];
                uint64_t entry = 0;
                for (int t = 0; t < L; t++) {
                    int pa = cur + d;  if (pa >= sa.v2) pa -= sa.v2;
                    int pb = cur + dm; if (pb >= sa.v2) pb -= sa.v2;
                    ulong w = (ulong)sa.T[pa] + (ulong)sa.T[pb];
                    if (w) entry = (entry + w * lp2[t]) % p2;
                    cur = (int)(((int64_t)cur * sa.p0) % sa.v2);
                }
                acc += (__uint128_t)entry * ker[c];
            }
            ulong rmod = (ulong)(acc % p2);
            if (rmod % p != 0) { fprintf(stderr, "FATAL: Hensel residual not div by p!\n"); exit(1); }
            rhs_raw[i] = (p - (rmod / p)) % p;
        }
        free(lp2);
        /* Solve P * S * delta_piv = P * rhs_raw => L * U * delta_piv = rhs_raw[P[i]] */
        ulong *y = (ulong *)malloc((size_t)h.rank * sizeof(ulong));
        for (int i = 0; i < h.rank; i++) {
            __uint128_t s = rhs_raw[P[i]];
            const ulong *lrow = nmod_mat_entry_ptr(S, i, 0);
            for (int j = 0; j < i; j++) s += (__uint128_t)(p - lrow[j]) * y[j];
            y[i] = (ulong)(s % p);
        }
        ulong *delta_piv = (ulong *)calloc((size_t)h.rank, sizeof(ulong));
        for (int i = h.rank - 1; i >= 0; i--) {
            __uint128_t s = y[i];
            const ulong *urow = nmod_mat_entry_ptr(S, i, 0);
            for (int j = i + 1; j < h.rank; j++) if (urow[j] && delta_piv[j]) s += (__uint128_t)(p - urow[j]) * delta_piv[j];
            delta_piv[i] = ((ulong)(s % p) * n_invmod(urow[i], p)) % p;
        }
        /* Map pcol_o[j] -> active col index */
        int *oid_to_col = (int *)malloc((size_t)sa.nY0 * sizeof(int));
        for (int j = 0; j < sa.nY0; j++) oid_to_col[j] = -1;
        for (int c = 0; c < nc; c++) oid_to_col[active_cols[c]] = c;
        uint64_t *ker2 = (uint64_t *)malloc((size_t)nc * sizeof(uint64_t));
        for (int c = 0; c < nc; c++) ker2[c] = ker[c];
        for (int j = 0; j < h.rank; j++) {
            int c = oid_to_col[pcol_o[j]];
            ker2[c] = (ker[c] + p * delta_piv[j]) % p2;
        }
        ulong ninv2 = 1;
        for (int c = 0; c < nc; c++) if (ker2[c] % p != 0) { ninv2 = n_invmod((ulong)ker2[c], p2); break; }
        for (int c = 0; c < nc; c++) ker2[c] = (ker2[c] * ninv2) % p2;
        int ok2 = verify_ker_all_nd0(&sa, p2, lam2, nc, active_cols, ker2);
        printf("  [HENSEL LIFT CERT A -> Z/%luZ] all_nd0_rows_ok=%d (%.2fs)\n", p2, ok2, wall_s() - tl);
        if (!ok2) { fprintf(stderr, "FATAL: Hensel lift of cert A failed!\n"); exit(1); }
        save_cert_b(lift_p2_out, &sa, p2, lam2, h.seed, h.nrows, h.ncols, h.rank,
                    prow_d, pcol_o, h.nfree, fcol_o, ker2);
        printf("  [CERT A p^2 SAVED] %s\n", lift_p2_out);
        free(rhs_raw); free(y); free(delta_piv); free(oid_to_col); free(ker2);
    }

    free(active_cols);
    nmod_mat_clear(S);
    free(P); free(prow_d); free(pcol_o); free(fcol_o); free(ker);
    free_singer_b(&sa);
    if (!ok) exit(1);
}

int main(int argc, char **argv) {
    flint_set_num_threads(omp_get_max_threads());
    int p0 = 0, r0 = 0, lift_p2 = 0;
    ulong p = 0;
    uint64_t seed_b = 100;
    const char *cert_out = NULL;
    const char *cert_p2_out = NULL;
    const char *verify_cert = NULL;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--order") == 0 && i + 2 < argc) { p0 = atoi(argv[++i]); r0 = atoi(argv[++i]); }
        else if (strcmp(argv[i], "--p") == 0 && i + 1 < argc) { p = strtoull(argv[++i], NULL, 10); }
        else if (strcmp(argv[i], "--seed") == 0 && i + 1 < argc) { seed_b = strtoull(argv[++i], NULL, 10); }
        else if (strcmp(argv[i], "--lift-p2") == 0) { lift_p2 = 1; }
        else if (strcmp(argv[i], "--cert-out") == 0 && i + 1 < argc) { cert_out = argv[++i]; }
        else if (strcmp(argv[i], "--cert-p2-out") == 0 && i + 1 < argc) { cert_p2_out = argv[++i]; }
        else if (strcmp(argv[i], "--verify-cert") == 0 && i + 1 < argc) { verify_cert = argv[++i]; }
        else { fprintf(stderr, "Unknown arg: %s\n", argv[i]); return 1; }
    }

    if (verify_cert) {
        run_verify_cert(verify_cert, seed_b, cert_p2_out);
        return 0;
    }
    if (p0 <= 0 || r0 <= 0 || p <= 3) {
        fprintf(stderr, "Usage: %s --order p0 r0 --p P [--seed S] [--lift-p2] [--cert-out F] [--cert-p2-out F] | --verify-cert F [--cert-p2-out F]\n", argv[0]);
        return 1;
    }
    run_undecomposed(p0, r0, p, lift_p2, seed_b, cert_out, cert_p2_out);
    return 0;
}
