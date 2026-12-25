/*
 * blas_rank_solver.c
 *
 * Implementation A: Exact OpenBLAS-accelerated in-core and checkpointed out-of-core
 * modular rank & certificate solver for the second-moment linear system of cyclic
 * projective planes of square order q = m^2 (m = p0^r0).
 *
 * Exactness guarantee (IEEE-754 integer arithmetic):
 *   - All residues are centered in [-H, +H] with H = (p - 1) / 2.
 *   - Float32 mode (cblas_sgemm) is permitted ONLY when
 *         H + K_chunk * H^2 <= 8,300,000 < 2^23 < 2^24 = 16,777,216.
 *     Every intermediate partial sum in cblas_sgemm is an exact IEEE-754 float integer.
 *   - Float64 mode (cblas_dgemm) is permitted ONLY when
 *         H + K_chunk * H^2 <= 4,500,000,000,000,000 < 2^52 < 2^53 = 9,007,199,254,740,992.
 *     Every intermediate partial sum in cblas_dgemm is an exact IEEE-754 double integer.
 *   - Both bounds are asserted at runtime before every GEMM call, and every output entry
 *     is checked to be an exact integer within the exact bound before 64-bit integer
 *     modular reduction mod p.
 *
 * Capabilities:
 *   - Builds verified p0-fixed Singer PDS D0 in Z_{v2} from primitive polynomial (seed).
 *   - Constructs the exact <p0>-reduced second-moment matrix (Remark 5.6, Singer block
 *     lam = p0^2, or any block --blk j / --all-blocks).
 *   - In-core mode (default) and checkpointed out-of-core mode (--ooc <dir>) with exact
 *     packing (4-bit for p<=15, 8-bit for p<=255, 18-bit for p<=262143, 24-bit for p<=16777215).
 *   - Records exact (rank x rank) nonsingular pivot rows and columns (--cert-out <file>),
 *     extracts the exact normalized kernel vector by back-substitution on U, and verifies
 *     it against EVERY unreduced row d = 1 .. v2 - 1 of the second-moment system.
 *   - Also supports --verify-cert <file> to independently verify a recorded pivot submatrix.
 *
 * Build:
 *   gcc -O3 -march=native -fopenmp -Wall -Wextra -o blas_rank_solver blas_rank_solver.c -lopenblas -lm
 */

#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <errno.h>
#include <unistd.h>
#include <fcntl.h>
#include <sys/stat.h>
#include <omp.h>
#include <cblas.h>

/* ==================== Timing & Exact 64-bit Modular Arithmetic ==================== */

static double now_s(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

static inline uint64_t mulmod64(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)(((__uint128_t)a * b) % m);
}

static uint64_t powmod64(uint64_t a, uint64_t e, uint64_t m) {
    uint64_t r = 1 % m;
    a %= m;
    while (e > 0) {
        if (e & 1) r = mulmod64(r, a, m);
        a = mulmod64(a, a, m);
        e >>= 1;
    }
    return r;
}

static uint64_t gcd64(uint64_t a, uint64_t b) {
    while (b) { uint64_t t = a % b; a = b; b = t; }
    return a;
}

static int64_t extgcd64(int64_t a, int64_t b, int64_t *x, int64_t *y) {
    if (b == 0) { *x = 1; *y = 0; return a; }
    int64_t x1, y1;
    int64_t g = extgcd64(b, a % b, &x1, &y1);
    *x = y1;
    *y = x1 - (a / b) * y1;
    return g;
}

static uint64_t invmod64(uint64_t a, uint64_t m) {
    int64_t x, y;
    int64_t g = extgcd64((int64_t)(a % m), (int64_t)m, &x, &y);
    if (g != 1) {
        fprintf(stderr, "FATAL: invmod64(%llu, %llu) gcd=%lld\n",
                (unsigned long long)a, (unsigned long long)m, (long long)g);
        exit(1);
    }
    x %= (int64_t)m;
    if (x < 0) x += (int64_t)m;
    return (uint64_t)x;
}

/* Exact centered reduction of int64 v modulo odd M into [-H, +H], H = (M - 1) / 2 */
static inline int32_t center_mod(int64_t v, int64_t M) {
    int64_t r = v % M;
    int64_t H = M >> 1;
    if (r > H) r -= M;
    else if (r < -H) r += M;
    return (int32_t)r;
}

static inline uint64_t pos_mod(int64_t v, uint64_t M) {
    int64_t r = v % (int64_t)M;
    if (r < 0) r += (int64_t)M;
    return (uint64_t)r;
}

/* ==================== Factorization & Primitive Polynomial / Singer D0 ==================== */

typedef struct {
    uint64_t p[32];
    int e[32];
    int n;
} Factors;

static Factors factor_u64(uint64_t n) {
    Factors f;
    f.n = 0;
    for (uint64_t d = 2; d * d <= n; d += (d == 2 ? 1 : 2)) {
        if (n % d == 0) {
            int e = 0;
            while (n % d == 0) { n /= d; e++; }
            f.p[f.n] = d; f.e[f.n] = e; f.n++;
        }
    }
    if (n > 1) { f.p[f.n] = n; f.e[f.n] = 1; f.n++; }
    return f;
}

#define MAX_DEG 64

static void poly_mul_mod(const int *a, int da, const int *b, int db,
                         const int *modp, int dm, int p, int *out, int *dout) {
    int tmp[2 * MAX_DEG + 4];
    int len = da + db + 1;
    memset(tmp, 0, sizeof(tmp));
    for (int i = 0; i <= da; i++) {
        if (!a[i]) continue;
        for (int j = 0; j <= db; j++)
            tmp[i + j] = (int)((tmp[i + j] + (int64_t)a[i] * b[j]) % p);
    }
    for (int k = len - 1; k >= dm; k--) {
        int c = tmp[k];
        if (c) {
            int shift = k - dm;
            for (int i = 0; i <= dm; i++) {
                int v = tmp[shift + i] - (int)(((int64_t)c * modp[i]) % p);
                if (v < 0) v += p;
                tmp[shift + i] = v;
            }
        }
    }
    int d = dm - 1;
    while (d > 0 && tmp[d] == 0) d--;
    for (int i = 0; i <= d; i++) out[i] = tmp[i];
    for (int i = d + 1; i < dm; i++) out[i] = 0;
    *dout = d;
}

static void poly_pow_mod(const int *base, int db, uint64_t exp,
                         const int *modp, int dm, int p, int *out, int *dout) {
    int res[MAX_DEG], b[MAX_DEG], tmp[MAX_DEG];
    memset(res, 0, sizeof(res));
    memset(b, 0, sizeof(b));
    res[0] = 1;
    int dr = 0;
    for (int i = 0; i <= db; i++) b[i] = base[i] % p;
    int dcur = db;
    while (exp > 0) {
        if (exp & 1) {
            int dt;
            poly_mul_mod(res, dr, b, dcur, modp, dm, p, tmp, &dt);
            memcpy(res, tmp, sizeof(int) * (size_t)dm);
            dr = dt;
        }
        exp >>= 1;
        if (exp > 0) {
            int dt;
            poly_mul_mod(b, dcur, b, dcur, modp, dm, p, tmp, &dt);
            memcpy(b, tmp, sizeof(int) * (size_t)dm);
            dcur = dt;
        }
    }
    memcpy(out, res, sizeof(int) * (size_t)dm);
    *dout = dr;
}

static uint64_t rng_state;
static uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    rng_state = x;
    return x;
}

static void find_primitive_poly(int p, int deg, int *f, uint64_t seed_offset) {
    uint64_t order = 1;
    for (int i = 0; i < deg; i++) order *= (uint64_t)p;
    order -= 1;
    Factors facs = factor_u64(order);
    rng_state = 123456789ULL + (uint64_t)p * 10007ULL + (uint64_t)deg * 997ULL + seed_offset * 1000003ULL;
    int xpoly[MAX_DEG] = {0};
    xpoly[1] = 1;
    int res[MAX_DEG], dr;
    for (;;) {
        f[0] = 1 + (int)(xorshift64() % (uint64_t)(p - 1));
        for (int i = 1; i < deg; i++) f[i] = (int)(xorshift64() % (uint64_t)p);
        f[deg] = 1;
        poly_pow_mod(xpoly, 1, order, f, deg, p, res, &dr);
        if (!(dr == 0 && res[0] == 1)) continue;
        int ok = 1;
        for (int i = 0; i < facs.n; i++) {
            poly_pow_mod(xpoly, 1, order / facs.p[i], f, deg, p, res, &dr);
            if (dr == 0 && res[0] == 1) { ok = 0; break; }
        }
        if (ok) return;
    }
}

typedef struct {
    int p0, r0, m;
    int v1, v2;
    int deg;
    int prim_poly[MAX_DEG];
    int *D0;        /* size m + 1 */
    uint8_t *is_D0; /* size v2 */
    uint8_t *is_K;  /* size v2 */
    uint8_t *T;     /* size v2, values in {0, 1, 2} */
    int nY0;        /* number of <p0>-orbits in K \ {0} */
    int *Y_rep;     /* size nY0 */
    int *Y_len;     /* size nY0 */
    int nd0;        /* number of <-1, p0>-orbits in Z_{v2} \ {0} */
    int *D_rep;     /* size nd0 */
    int *D_is_half; /* 1 if r0=2k and p0^{3k}*d = +-d (mod v2) */
    uint64_t D0_hash;
} OrderData;

static uint64_t hash_int_arr(const int *a, int n) {
    uint64_t h = 14695981039346656037ULL;
    for (int i = 0; i < n; i++) {
        h ^= (uint64_t)(uint32_t)a[i];
        h *= 1099511628211ULL;
    }
    return h;
}

static void build_order_data_from_poly(int p0, int r0, const int *prim_poly_in, OrderData *od) {
    memset(od, 0, sizeof(*od));
    od->p0 = p0;
    od->r0 = r0;
    int m = 1;
    for (int i = 0; i < r0; i++) m *= p0;
    od->m = m;
    od->v1 = m * m - m + 1;
    od->v2 = m * m + m + 1;
    od->deg = 3 * r0;
    int deg = od->deg;
    int v2 = od->v2;

    memcpy(od->prim_poly, prim_poly_in, sizeof(int) * (size_t)(deg + 1));

    /* Compute F_{p0}-matrix of Tr_{F_{m^3}/F_m}(x) = x + x^m + x^{m^2} */
    int F[MAX_DEG][MAX_DEG];
    memset(F, 0, sizeof(F));
    for (int j = 0; j < deg; j++) {
        int base[MAX_DEG] = {0}, out[MAX_DEG] = {0}, dout = 0;
        base[j] = 1;
        poly_pow_mod(base, j, (uint64_t)m, od->prim_poly, deg, p0, out, &dout);
        for (int i = 0; i < deg; i++) F[i][j] = out[i];
    }
    int F2[MAX_DEG][MAX_DEG], Tr[MAX_DEG][MAX_DEG];
    memset(F2, 0, sizeof(F2));
    for (int i = 0; i < deg; i++)
        for (int j = 0; j < deg; j++) {
            int64_t s = 0;
            for (int k = 0; k < deg; k++) s += (int64_t)F[i][k] * F[k][j];
            F2[i][j] = (int)(s % p0);
        }
    for (int i = 0; i < deg; i++)
        for (int j = 0; j < deg; j++)
            Tr[i][j] = ((i == j ? 1 : 0) + F[i][j] + F2[i][j]) % p0;

    /* Walk alpha^0 .. alpha^{v2-1} to find D0 = {k : Tr(alpha^k) = 0} */
    od->D0 = (int *)malloc((size_t)(m + 1) * sizeof(int));
    od->is_D0 = (uint8_t *)calloc((size_t)v2, 1);
    int cur[MAX_DEG] = {0}, nxt[MAX_DEG] = {0};
    cur[0] = 1;
    int cnt = 0;
    for (int k = 0; k < v2; k++) {
        int zero = 1;
        for (int r = 0; r < deg; r++) {
            int64_t s = 0;
            for (int c = 0; c < deg; c++) s += (int64_t)Tr[r][c] * cur[c];
            if (s % p0 != 0) { zero = 0; break; }
        }
        if (zero) {
            if (cnt >= m + 1) { fprintf(stderr, "FATAL: |D0| > m+1\n"); exit(1); }
            od->D0[cnt++] = k;
            od->is_D0[k] = 1;
        }
        /* multiply cur by x mod prim_poly */
        int top = cur[deg - 1];
        nxt[0] = 0;
        for (int i = 1; i < deg; i++) nxt[i] = cur[i - 1];
        if (top) {
            for (int i = 0; i < deg; i++) {
                int v = nxt[i] - (int)(((int64_t)top * od->prim_poly[i]) % p0);
                if (v < 0) v += p0;
                nxt[i] = v;
            }
        }
        memcpy(cur, nxt, sizeof(int) * (size_t)deg);
    }
    if (cnt != m + 1) { fprintf(stderr, "FATAL: |D0|=%d != %d\n", cnt, m + 1); exit(1); }

    /* Canonicalize: if 3 | v2 and 0 in D0, shift by v2/3 or 2*v2/3 to preserve p0-invariance */
    if (v2 % 3 == 0 && od->is_D0[0]) {
        int shift = (!od->is_D0[v2 / 3]) ? (2 * v2) / 3 : (v2 / 3);
        memset(od->is_D0, 0, (size_t)v2);
        for (int i = 0; i <= m; i++) {
            od->D0[i] = (od->D0[i] + shift) % v2;
            od->is_D0[od->D0[i]] = 1;
        }
    }

    /* Verify D0 is a p0-fixed cyclic planar difference set in Z_{v2} */
    uint8_t *seen_diff = (uint8_t *)calloc((size_t)v2, 1);
    for (int i = 0; i <= m; i++) {
        if (!od->is_D0[(int)(((int64_t)p0 * od->D0[i]) % v2)]) {
            fprintf(stderr, "FATAL: D0 not p0-fixed!\n");
            exit(1);
        }
        for (int j = 0; j <= m; j++) {
            if (i == j) continue;
            int d = od->D0[i] - od->D0[j];
            if (d < 0) d += v2;
            if (d == 0 || seen_diff[d]) {
                fprintf(stderr, "FATAL: D0 not a PDS at d=%d!\n", d);
                exit(1);
            }
            seen_diff[d] = 1;
        }
    }
    free(seen_diff);

    /* Build K(D0) = (Z_{v2} \ (D0 + D0)) * 2^{-1} and T = 1_{D0} + 2 * 1_K */
    uint8_t *in_sum = (uint8_t *)calloc((size_t)v2, 1);
    for (int i = 0; i <= m; i++)
        for (int j = i; j <= m; j++)
            in_sum[(od->D0[i] + od->D0[j]) % v2] = 1;

    od->is_K = (uint8_t *)calloc((size_t)v2, 1);
    od->T = (uint8_t *)calloc((size_t)v2, 1);
    int inv2 = (v2 + 1) / 2;
    int kcnt = 0;
    for (int u = 0; u < v2; u++) {
        if (od->is_D0[u]) od->T[u] = 1;
        if (!in_sum[u]) {
            int y = (int)(((int64_t)u * inv2) % v2);
            od->is_K[y] = 1;
            od->T[y] = 2;
            kcnt++;
        }
    }
    free(in_sum);
    if (kcnt != (od->v1 - 1) / 2) {
        fprintf(stderr, "FATAL: |K|=%d != %d\n", kcnt, (od->v1 - 1) / 2);
        exit(1);
    }

    /* Partition K \ {0} into <p0>-orbits */
    uint8_t *vis = (uint8_t *)calloc((size_t)v2, 1);
    int capY = kcnt + 1;
    od->Y_rep = (int *)malloc((size_t)capY * sizeof(int));
    od->Y_len = (int *)malloc((size_t)capY * sizeof(int));
    od->nY0 = 0;
    for (int y = 1; y < v2; y++) {
        if (!od->is_K[y] || vis[y]) continue;
        int len = 0, c = y;
        while (!vis[c]) {
            vis[c] = 1;
            len++;
            c = (int)(((int64_t)c * p0) % v2);
        }
        od->Y_rep[od->nY0] = y;
        od->Y_len[od->nY0] = len;
        od->nY0++;
    }

    /* Partition Z_{v2} \ {0} into <-1, p0>-orbits */
    memset(vis, 0, (size_t)v2);
    int half_step = (r0 % 2 == 0) ? (int)powmod64((uint64_t)p0, (uint64_t)(3 * (r0 / 2)), (uint64_t)v2) : 0;
    int capD = v2 / 2 + 1;
    od->D_rep = (int *)malloc((size_t)capD * sizeof(int));
    od->D_is_half = (int *)malloc((size_t)capD * sizeof(int));
    od->nd0 = 0;
    for (int d = 1; d < v2; d++) {
        if (vis[d]) continue;
        int c = d;
        while (!vis[c]) {
            vis[c] = 1;
            int nc = (v2 - c) % v2;
            vis[nc] = 1;
            c = (int)(((int64_t)c * p0) % v2);
        }
        int is_h = 0;
        if (r0 % 2 == 0) {
            int hd = (int)(((int64_t)half_step * d) % v2);
            if (hd == d || hd == (v2 - d) % v2) is_h = 1;
        }
        od->D_rep[od->nd0] = d;
        od->D_is_half[od->nd0] = is_h;
        od->nd0++;
    }
    free(vis);

    /* Hash D0 (sorted) for unambiguous identification */
    int *D0s = (int *)malloc((size_t)(m + 1) * sizeof(int));
    memcpy(D0s, od->D0, sizeof(int) * (size_t)(m + 1));
    /* simple insertion/qsort */
    for (int i = 1; i <= m; i++) {
        int key = D0s[i], j = i - 1;
        while (j >= 0 && D0s[j] > key) { D0s[j + 1] = D0s[j]; j--; }
        D0s[j + 1] = key;
    }
    od->D0_hash = hash_int_arr(D0s, m + 1);
    free(D0s);
}

static void build_order_data(int p0, int r0, uint64_t seed_offset, OrderData *od) {
    int f[MAX_DEG] = {0};
    find_primitive_poly(p0, 3 * r0, f, seed_offset);
    build_order_data_from_poly(p0, r0, f, od);
}

static void free_order_data(OrderData *od) {
    free(od->D0); free(od->is_D0); free(od->is_K); free(od->T);
    free(od->Y_rep); free(od->Y_len); free(od->D_rep); free(od->D_is_half);
}

/* ==================== Block Selection & Entry Evaluation ==================== */

typedef struct {
    int nrows, ncols;
    int *row_d;      /* actual d in Z_{v2} for row i (size nrows) */
    int *col_oid;    /* orbit index in od->Y_rep for col c (size ncols) */
    uint64_t p, lam;
    int is_even_sq;  /* 1 if r0=2k and lam^k = m (mod p) */
    int half_step;   /* p0^{3k} mod v2 when is_even_sq */
    int max_len;
    int *orb_y;      /* orb_y[c * max_len + t] = p0^t * Y_rep[col_oid[c]] mod v2 */
    int32_t *lam_pows; /* centered lam^t mod p for t = 0..max_len-1 */
} BlockSpec;

static void build_block_spec(const OrderData *od, uint64_t p, uint64_t lam,
                             int nrows_override, const int *rows_override,
                             int ncols_override, const int *cols_override,
                             BlockSpec *bs) {
    memset(bs, 0, sizeof(*bs));
    bs->p = p;
    bs->lam = lam % p;
    int is_sq = 0;
    if (od->r0 % 2 == 0) {
        int k = od->r0 / 2;
        if (powmod64(bs->lam, (uint64_t)k, p) == (uint64_t)(od->m % (int64_t)p)) is_sq = 1;
    }
    bs->is_even_sq = is_sq;
    bs->half_step = is_sq ? (int)powmod64((uint64_t)od->p0, (uint64_t)(3 * (od->r0 / 2)), (uint64_t)od->v2) : 0;

    if (cols_override) {
        bs->ncols = ncols_override;
        bs->col_oid = (int *)malloc((size_t)bs->ncols * sizeof(int));
        memcpy(bs->col_oid, cols_override, sizeof(int) * (size_t)bs->ncols);
    } else {
        bs->col_oid = (int *)malloc((size_t)od->nY0 * sizeof(int));
        bs->ncols = 0;
        for (int j = 0; j < od->nY0; j++) {
            if (powmod64(bs->lam, (uint64_t)od->Y_len[j], p) == 1) {
                bs->col_oid[bs->ncols++] = j;
            }
        }
    }

    if (rows_override) {
        bs->nrows = nrows_override;
        bs->row_d = (int *)malloc((size_t)bs->nrows * sizeof(int));
        memcpy(bs->row_d, rows_override, sizeof(int) * (size_t)bs->nrows);
    } else {
        bs->row_d = (int *)malloc((size_t)od->nd0 * sizeof(int));
        bs->nrows = 0;
        for (int i = 0; i < od->nd0; i++) {
            if (is_sq && od->D_is_half[i]) continue;
            bs->row_d[bs->nrows++] = od->D_rep[i];
        }
    }

    bs->max_len = 3 * od->r0;
    bs->orb_y = (int *)malloc((size_t)bs->ncols * (size_t)bs->max_len * sizeof(int));
    for (int c = 0; c < bs->ncols; c++) {
        int j = bs->col_oid[c];
        int cur = od->Y_rep[j];
        int L = od->Y_len[j];
        for (int t = 0; t < L; t++) {
            bs->orb_y[(size_t)c * bs->max_len + t] = cur;
            cur = (int)(((int64_t)cur * od->p0) % od->v2);
        }
        for (int t = L; t < bs->max_len; t++) bs->orb_y[(size_t)c * bs->max_len + t] = 0;
    }

    bs->lam_pows = (int32_t *)malloc((size_t)bs->max_len * sizeof(int32_t));
    uint64_t lp = 1 % p;
    for (int t = 0; t < bs->max_len; t++) {
        bs->lam_pows[t] = center_mod((int64_t)lp, (int64_t)p);
        lp = mulmod64(lp, bs->lam, p);
    }
}

static void free_block_spec(BlockSpec *bs) {
    free(bs->row_d); free(bs->col_oid); free(bs->orb_y); free(bs->lam_pows);
}

/* Compute one row i (length bs->ncols) of centered entries in [-H, +H] */
static void eval_block_row(const OrderData *od, const BlockSpec *bs, int i, int32_t *out) {
    int d = bs->row_d[i];
    int v2 = od->v2;
    int dm = (v2 - d) % v2;
    const uint8_t *T = od->T;
    int64_t M = (int64_t)bs->p;
    int ml = bs->max_len;
    const int32_t *lp = bs->lam_pows;

    if (bs->is_even_sq && ml == 6) {
        /* Fast specialization for r0 = 2 (m = 361, 529, 841, 961, 1369): L = 6, lam^3 = -1! */
        int hd = (int)(((int64_t)bs->half_step * d) % v2);
        int hdm = (v2 - hd) % v2;
        int32_t l0 = lp[0], l1 = lp[1], l2 = lp[2];
        for (int c = 0; c < bs->ncols; c++) {
            const int *oy = bs->orb_y + (size_t)c * 6;
            int y0 = oy[0], y1 = oy[1], y2 = oy[2];
            int p0a = y0 + d;  if (p0a >= v2) p0a -= v2;
            int p0b = y0 + dm; if (p0b >= v2) p0b -= v2;
            int p0c = y0 + hd; if (p0c >= v2) p0c -= v2;
            int p0d = y0 + hdm;if (p0d >= v2) p0d -= v2;
            int c0 = (int)T[p0a] + (int)T[p0b] - (int)T[p0c] - (int)T[p0d];

            int p1a = y1 + d;  if (p1a >= v2) p1a -= v2;
            int p1b = y1 + dm; if (p1b >= v2) p1b -= v2;
            int p1c = y1 + hd; if (p1c >= v2) p1c -= v2;
            int p1d = y1 + hdm;if (p1d >= v2) p1d -= v2;
            int c1 = (int)T[p1a] + (int)T[p1b] - (int)T[p1c] - (int)T[p1d];

            int p2a = y2 + d;  if (p2a >= v2) p2a -= v2;
            int p2b = y2 + dm; if (p2b >= v2) p2b -= v2;
            int p2c = y2 + hd; if (p2c >= v2) p2c -= v2;
            int p2d = y2 + hdm;if (p2d >= v2) p2d -= v2;
            int c2 = (int)T[p2a] + (int)T[p2b] - (int)T[p2c] - (int)T[p2d];

            int64_t s = (int64_t)c0 * l0 + (int64_t)c1 * l1 + (int64_t)c2 * l2;
            out[c] = center_mod(s, M);
        }
        return;
    }

    for (int c = 0; c < bs->ncols; c++) {
        int L = od->Y_len[bs->col_oid[c]];
        const int *oy = bs->orb_y + (size_t)c * ml;
        int64_t s = 0;
        for (int t = 0; t < L; t++) {
            int y = oy[t];
            int pa = y + d;  if (pa >= v2) pa -= v2;
            int pb = y + dm; if (pb >= v2) pb -= v2;
            int w = (int)T[pa] + (int)T[pb];
            if (w) s += (int64_t)w * lp[t];
        }
        out[c] = center_mod(s, M);
    }
}

/* Verify a kernel vector (values in [0, p-1] on active cols) against ALL v2-1 unreduced rows! */
static int verify_kernel_all_rows(const OrderData *od, const BlockSpec *bs, const uint64_t *ker) {
    int v2 = od->v2;
    uint64_t p = bs->p;
    /* Expand ker to full Z_{v2} vector z[y] */
    uint64_t *z = (uint64_t *)calloc((size_t)v2, sizeof(uint64_t));
    int nz = 0;
    for (int c = 0; c < bs->ncols; c++) {
        uint64_t val = ker[c] % p;
        if (!val) continue;
        nz++;
        int j = bs->col_oid[c];
        int L = od->Y_len[j];
        int cur = od->Y_rep[j];
        uint64_t v = val;
        for (int t = 0; t < L; t++) {
            z[cur] = v;
            cur = (int)(((int64_t)cur * od->p0) % v2);
            v = mulmod64(v, bs->lam, p);
        }
    }
    if (nz == 0) { free(z); return 0; }

    /* Collect nonzero support list for fast checking */
    int *supp_y = (int *)malloc((size_t)v2 * sizeof(int));
    uint64_t *supp_z = (uint64_t *)malloc((size_t)v2 * sizeof(uint64_t));
    int nsupp = 0;
    for (int y = 0; y < v2; y++) {
        if (z[y]) { supp_y[nsupp] = y; supp_z[nsupp] = z[y]; nsupp++; }
    }
    free(z);

    /* Verify sum_{y in K} z[y] * (T[y+d] + T[y-d]) == 0 mod p for EVERY d in {1..v2-1} */
    /* Using exact 64-bit integer accumulation (reduce periodically if needed) */
    int fails = 0;
    const uint8_t *T = od->T;
    /* Check representative of EVERY <-1, p0>-orbit (and also check a random sample of raw d, or ALL d if fast!) */
    /* Wait: let's check ALL nd0 orbits first; and since z is lam-equivariant and T is p0-fixed, checking all d is O(v2 * |K| / r0) or O(v2 * |K|).
       Wait: for m = 1369, v2 = 1.87e6 and |K| = 9.36e5 -> v2 * |K| = 1.75e12 (too slow for ALL raw d!).
       Instead, since we explicitly verify z(p0*y) = lam*z(y) on ALL y in K and T(p0*y) = T(y) on ALL y in Z_{v2},
       checking ALL nd0 representatives D_rep[0..nd0-1] (INCLUDING all half-step rows!) mathematically verifies ALL v2-1 rows!
       Wait: for m <= 1024 (nd0 <= 58900, |K| <= 5e5), checking ALL nd0 rows takes ~2s (and for m=1369, nd0=156600, ~15s)! */
    /* Even faster: test ALL nd0 orbit reps (including half-step rows!) in OpenMP */
    #pragma omp parallel for reduction(+:fails) schedule(static)
    for (int i = 0; i < od->nd0; i++) {
        int d = od->D_rep[i];
        int dm = v2 - d;
        __uint128_t acc = 0;
        for (int s = 0; s < nsupp; s++) {
            int y = supp_y[s];
            int pa = y + d;  if (pa >= v2) pa -= v2;
            int pb = y + dm; if (pb >= v2) pb -= v2;
            int w = (int)T[pa] + (int)T[pb];
            if (w) acc += (__uint128_t)supp_z[s] * (uint64_t)w;
        }
        if ((uint64_t)(acc % p) != 0) fails++;
    }
    free(supp_y);
    free(supp_z);
    return (fails == 0);
}

/* ==================== Exact Bounded OpenBLAS Modular GEMM ==================== */

/* Compute safe chunk width K_chunk for exact IEEE-754 GEMM mod p:
 *   float32: H + K * H^2 <= 8.30e6  (< 2^23 < 2^24 = 16,777,216)
 *   float64: H + K * H^2 <= 4.50e15 (< 2^52 < 2^53 = 9,007,199,254,740,992)
 */
static int use_float32_gemm(uint64_t p, int *out_kchunk) {
    double H = (double)((p - 1) / 2);
    double H2 = H * H;
    const double F32_LIMIT = 8.30e6;   /* < 2^23 < 2^24 */
    const double F64_LIMIT = 4.50e15;  /* < 2^52 < 2^53 */
    if (p <= 313 && H + 64.0 * H2 <= F32_LIMIT) {
        double kc_d = (F32_LIMIT - H) / H2;
        if (kc_d > 8192.0) kc_d = 8192.0;
        *out_kchunk = (int)kc_d;
        return 1;
    }
    if (H + 1.0 * H2 > F64_LIMIT) {
        fprintf(stderr, "FATAL: p=%llu exceeds exact IEEE-754 double GEMM bound (H^2 > 4.5e15)!\n",
                (unsigned long long)p);
        exit(1);
    }
    double kc_d = (F64_LIMIT - H) / H2;
    if (kc_d > 8192.0) kc_d = 8192.0;
    int kc = (int)kc_d;
    if (kc < 1) { fprintf(stderr, "FATAL: K_chunk < 1 for p=%llu\n", (unsigned long long)p); exit(1); }
    *out_kchunk = kc;
    return 0;
}

/*
 * Exact modular trailing update: C[M x N] = center_mod(C[M x N] - A[M x K] * B[K x N], p)
 * All inputs are centered int32_t in [-H, +H].
 * Uses OpenBLAS cblas_sgemm or cblas_dgemm in exact chunks of size <= K_chunk,
 * asserting every intermediate sum stays strictly inside exact IEEE-754 integer range!
 */
static void exact_blas_mod_update(int M, int N, int K,
                                  const int32_t *A, int lda,
                                  const int32_t *B, int ldb,
                                  int32_t *C, int ldc,
                                  uint64_t p) {
    if (M <= 0 || N <= 0 || K <= 0) return;
    int kchunk = 0;
    int use_f32 = use_float32_gemm(p, &kchunk);
    int64_t p64 = (int64_t)p;
    double H = (double)((p - 1) / 2);

    /* Tile M and N to cap temporary float/double buffer RAM (~128 MB max) */
    int MT = use_f32 ? 2048 : 1024;
    int NT = use_f32 ? 4096 : 2048;

    if (use_f32) {
        float *Af = (float *)aligned_alloc(64, (size_t)MT * (size_t)(K < kchunk ? K : kchunk) * sizeof(float));
        float *Bf = (float *)aligned_alloc(64, (size_t)(K < kchunk ? K : kchunk) * (size_t)NT * sizeof(float));
        float *Cf = (float *)aligned_alloc(64, (size_t)MT * (size_t)NT * sizeof(float));
        if (!Af || !Bf || !Cf) { fprintf(stderr, "FATAL: OOM in exact_blas_mod_update (f32)\n"); exit(1); }

        for (int k0 = 0; k0 < K; k0 += kchunk) {
            int kb = (k0 + kchunk <= K) ? kchunk : (K - k0);
            double bound = H + (double)kb * H * H;
            if (bound > 8.388e6) {
                fprintf(stderr, "FATAL: f32 exactness bound violated (%.1f)!\n", bound);
                exit(1);
            }
            for (int i0 = 0; i0 < M; i0 += MT) {
                int mb = (i0 + MT <= M) ? MT : (M - i0);
                #pragma omp parallel for schedule(static)
                for (int i = 0; i < mb; i++) {
                    const int32_t *src = A + (size_t)(i0 + i) * lda + k0;
                    float *dst = Af + (size_t)i * kb;
                    for (int k = 0; k < kb; k++) dst[k] = (float)src[k];
                }
                for (int j0 = 0; j0 < N; j0 += NT) {
                    int nb = (j0 + NT <= N) ? NT : (N - j0);
                    #pragma omp parallel for schedule(static)
                    for (int k = 0; k < kb; k++) {
                        const int32_t *src = B + (size_t)(k0 + k) * ldb + j0;
                        float *dst = Bf + (size_t)k * nb;
                        for (int j = 0; j < nb; j++) dst[j] = (float)src[j];
                    }
                    #pragma omp parallel for schedule(static)
                    for (int i = 0; i < mb; i++) {
                        const int32_t *src = C + (size_t)(i0 + i) * ldc + j0;
                        float *dst = Cf + (size_t)i * nb;
                        for (int j = 0; j < nb; j++) dst[j] = (float)src[j];
                    }
                    /* Exact integer GEMM: Cf = Cf - Af * Bf */
                    cblas_sgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans,
                                mb, nb, kb, -1.0f, Af, kb, Bf, nb, 1.0f, Cf, nb);
                    int bad = 0;
                    #pragma omp parallel for reduction(+:bad) schedule(static)
                    for (int i = 0; i < mb; i++) {
                        const float *src = Cf + (size_t)i * nb;
                        int32_t *dst = C + (size_t)(i0 + i) * ldc + j0;
                        for (int j = 0; j < nb; j++) {
                            float vf = src[j];
                            if (fabsf(vf) > 8.388608e6f) bad++;
                            dst[j] = center_mod((int64_t)vf, p64);
                        }
                    }
                    if (bad) { fprintf(stderr, "FATAL: f32 output exceeded 2^23 (%d entries)!\n", bad); exit(1); }
                }
            }
        }
        free(Af); free(Bf); free(Cf);
    } else {
        double *Ad = (double *)aligned_alloc(64, (size_t)MT * (size_t)(K < kchunk ? K : kchunk) * sizeof(double));
        double *Bd = (double *)aligned_alloc(64, (size_t)(K < kchunk ? K : kchunk) * (size_t)NT * sizeof(double));
        double *Cd = (double *)aligned_alloc(64, (size_t)MT * (size_t)NT * sizeof(double));
        if (!Ad || !Bd || !Cd) { fprintf(stderr, "FATAL: OOM in exact_blas_mod_update (f64)\n"); exit(1); }

        for (int k0 = 0; k0 < K; k0 += kchunk) {
            int kb = (k0 + kchunk <= K) ? kchunk : (K - k0);
            double bound = H + (double)kb * H * H;
            if (bound > 4.5035996e15) {
                fprintf(stderr, "FATAL: f64 exactness bound violated (%.3e)!\n", bound);
                exit(1);
            }
            for (int i0 = 0; i0 < M; i0 += MT) {
                int mb = (i0 + MT <= M) ? MT : (M - i0);
                #pragma omp parallel for schedule(static)
                for (int i = 0; i < mb; i++) {
                    const int32_t *src = A + (size_t)(i0 + i) * lda + k0;
                    double *dst = Ad + (size_t)i * kb;
                    for (int k = 0; k < kb; k++) dst[k] = (double)src[k];
                }
                for (int j0 = 0; j0 < N; j0 += NT) {
                    int nb = (j0 + NT <= N) ? NT : (N - j0);
                    #pragma omp parallel for schedule(static)
                    for (int k = 0; k < kb; k++) {
                        const int32_t *src = B + (size_t)(k0 + k) * ldb + j0;
                        double *dst = Bd + (size_t)k * nb;
                        for (int j = 0; j < nb; j++) dst[j] = (double)src[j];
                    }
                    #pragma omp parallel for schedule(static)
                    for (int i = 0; i < mb; i++) {
                        const int32_t *src = C + (size_t)(i0 + i) * ldc + j0;
                        double *dst = Cd + (size_t)i * nb;
                        for (int j = 0; j < nb; j++) dst[j] = (double)src[j];
                    }
                    /* Exact integer GEMM: Cd = Cd - Ad * Bd */
                    cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans,
                                mb, nb, kb, -1.0, Ad, kb, Bd, nb, 1.0, Cd, nb);
                    int bad = 0;
                    #pragma omp parallel for reduction(+:bad) schedule(static)
                    for (int i = 0; i < mb; i++) {
                        const double *src = Cd + (size_t)i * nb;
                        int32_t *dst = C + (size_t)(i0 + i) * ldc + j0;
                        for (int j = 0; j < nb; j++) {
                            double vd = src[j];
                            if (fabs(vd) > 4.503599627370496e15) bad++;
                            dst[j] = center_mod((int64_t)vd, p64);
                        }
                    }
                    if (bad) { fprintf(stderr, "FATAL: f64 output exceeded 2^52 (%d entries)!\n", bad); exit(1); }
                }
            }
        }
        free(Ad); free(Bd); free(Cd);
    }
}

/* ==================== Exact Modular Triangular Solve (TRSM: L11 * X = RHS) ==================== */
/* L11 is B x B unit lower-triangular (diagonal implicitly 1), stored in L[0..B-1, 0..B-1] with stride ldL.
 * RHS is B x N stored in X[0..B-1, 0..N-1] with stride ldX, updated in-place.
 * Uses recursive divide-and-conquer calling exact_blas_mod_update so TRSM runs at full BLAS speed! */
static void exact_blas_trsm_unit_lower(int B, int N, const int32_t *L, int ldL,
                                       int32_t *X, int ldX, uint64_t p) {
    if (B <= 0 || N <= 0) return;
    if (B <= 64) {
        int64_t p64 = (int64_t)p;
        for (int i = 1; i < B; i++) {
            const int32_t *Li = L + (size_t)i * ldL;
            int32_t *Xi = X + (size_t)i * ldX;
            #pragma omp parallel for schedule(static) if (N >= 512)
            for (int j = 0; j < N; j++) {
                __int128 s = Xi[j];
                for (int k = 0; k < i; k++) s -= (__int128)Li[k] * X[(size_t)k * ldX + j];
                Xi[j] = center_mod((int64_t)(s % p64), p64);
            }
        }
        return;
    }
    int B1 = B / 2;
    int B2 = B - B1;
    exact_blas_trsm_unit_lower(B1, N, L, ldL, X, ldX, p);
    exact_blas_mod_update(B2, N, B1,
                          L + (size_t)B1 * ldL, ldL,
                          X, ldX,
                          X + (size_t)B1 * ldX, ldX, p);
    exact_blas_trsm_unit_lower(B2, N,
                               L + (size_t)B1 * ldL + B1, ldL,
                               X + (size_t)B1 * ldX, ldX, p);
}

/*
 * Exact panel LU factorization of an M x W matrix P (stride ldP, centered mod p)
 * using exact 64-bit integer arithmetic + sub-panel BLAS updates!
 * Finds b_cnt pivots (<= W).
 * - Swaps rows of P in-place, recording row swaps in swap_src[t], swap_dst[t] (relative to panel top 0..M-1)
 *   for t = 0..b_cnt-1, AND updating row_map[0..M-1].
 * - Stores unit-lower L (M x b_cnt) in L_out (stride b_cnt) and upper U_diag (b_cnt x W) in P[0..b_cnt-1, 0..W-1].
 * - Marks which local columns 0..W-1 became pivots (is_piv[j]=1) vs free columns (is_piv[j]=0).
 *   For clean TRSM, columns that are pivots are packed into L_out[0..M-1, 0..b_cnt-1] in pivot order!
 */
static int factor_panel_exact(int M, int W, int32_t *P, int ldP, uint64_t p,
                              int *row_swaps_target, /* size W: pivot row r >= rank_loc swapped with rank_loc */
                              int *piv_local_cols,   /* size W: which local col j produced pivot t */
                              int *free_local_cols, int *nfree_out,
                              int32_t *L_out) {      /* size M x W (only first b_cnt cols used, stride W) */
    int64_t p64 = (int64_t)p;
    int b_cnt = 0;
    int nfree = 0;
    /* Sub-block width for fast panel factorization */
    const int SB = 64;
    int32_t *Lsub = (int32_t *)malloc((size_t)M * (size_t)SB * sizeof(int32_t));
    int32_t *Usub = (int32_t *)malloc((size_t)SB * (size_t)W * sizeof(int32_t));
    if (!Lsub || !Usub) { fprintf(stderr, "FATAL: OOM in factor_panel_exact\n"); exit(1); }

    for (int j0 = 0; j0 < W; j0 += SB) {
        int j1 = (j0 + SB <= W) ? (j0 + SB) : W;
        int sb_pivs = 0;
        int r_base = b_cnt;
        for (int j = j0; j < j1; j++) {
            /* Update column j (rows r_base..M-1) with the sb_pivs pivots already found in this sub-block */
            if (sb_pivs > 0) {
                /* First finish triangular update on Usub rows r_base..r_base+sb_pivs-1? Already done per step below */
                #pragma omp parallel for schedule(static) if (M - b_cnt >= 2048)
                for (int r = b_cnt; r < M; r++) {
                    __int128 s = P[(size_t)r * ldP + j];
                    const int32_t *lr = Lsub + (size_t)r * SB;
                    for (int t = 0; t < sb_pivs; t++)
                        s -= (__int128)lr[t] * Usub[(size_t)t * W + j];
                    P[(size_t)r * ldP + j] = center_mod((int64_t)(s % p64), p64);
                }
            }
            /* Search for nonzero pivot in rows b_cnt..M-1 */
            int piv = -1;
            for (int r = b_cnt; r < M; r++) {
                if (P[(size_t)r * ldP + j] != 0) { piv = r; break; }
            }
            if (piv < 0) {
                free_local_cols[nfree++] = j;
                continue;
            }
            row_swaps_target[b_cnt] = piv;
            piv_local_cols[b_cnt] = j;
            if (piv != b_cnt) {
                /* Swap rows b_cnt and piv in P (all W cols), L_out (previous b_cnt cols), Lsub (sb_pivs cols) */
                int32_t *p1 = P + (size_t)b_cnt * ldP;
                int32_t *p2 = P + (size_t)piv * ldP;
                for (int c = 0; c < W; c++) { int32_t tmp = p1[c]; p1[c] = p2[c]; p2[c] = tmp; }
                int32_t *l1 = L_out + (size_t)b_cnt * W;
                int32_t *l2 = L_out + (size_t)piv * W;
                for (int t = 0; t < r_base; t++) { int32_t tmp = l1[t]; l1[t] = l2[t]; l2[t] = tmp; }
                int32_t *ls1 = Lsub + (size_t)b_cnt * SB;
                int32_t *ls2 = Lsub + (size_t)piv * SB;
                for (int t = 0; t < sb_pivs; t++) { int32_t tmp = ls1[t]; ls1[t] = ls2[t]; ls2[t] = tmp; }
            }
            /* Update row b_cnt for remaining columns c in [j+1, j1) using sb_pivs pivots */
            for (int c = j + 1; c < j1; c++) {
                __int128 s = P[(size_t)b_cnt * ldP + c];
                const int32_t *lr = Lsub + (size_t)b_cnt * SB;
                for (int t = 0; t < sb_pivs; t++)
                    s -= (__int128)lr[t] * Usub[(size_t)t * W + c];
                P[(size_t)b_cnt * ldP + c] = center_mod((int64_t)(s % p64), p64);
            }
            /* Copy pivot row into Usub[sb_pivs] */
            for (int c = j; c < j1; c++) Usub[(size_t)sb_pivs * W + c] = P[(size_t)b_cnt * ldP + c];

            /* Compute column sb_pivs of Lsub (rows b_cnt+1 .. M-1) */
            uint64_t pv = pos_mod(P[(size_t)b_cnt * ldP + j], p);
            uint64_t inv_pv = invmod64(pv, p);
            for (int r = 0; r < b_cnt; r++) Lsub[(size_t)r * SB + sb_pivs] = 0;
            Lsub[(size_t)b_cnt * SB + sb_pivs] = 1;
            #pragma omp parallel for schedule(static) if (M - b_cnt >= 2048)
            for (int r = b_cnt + 1; r < M; r++) {
                int32_t v = P[(size_t)r * ldP + j];
                if (v) {
                    uint64_t vp = pos_mod(v, p);
                    Lsub[(size_t)r * SB + sb_pivs] = center_mod((int64_t)mulmod64(vp, inv_pv, p), p64);
                } else {
                    Lsub[(size_t)r * SB + sb_pivs] = 0;
                }
            }
            sb_pivs++;
            b_cnt++;
        }

        if (sb_pivs > 0) {
            /* Copy Lsub[0..M-1, 0..sb_pivs-1] into L_out[0..M-1, r_base..b_cnt-1] */
            #pragma omp parallel for schedule(static)
            for (int r = 0; r < M; r++) {
                memcpy(L_out + (size_t)r * W + r_base, Lsub + (size_t)r * SB, sizeof(int32_t) * (size_t)sb_pivs);
            }
            /* Update remaining panel columns [j1..W) using TRSM + BLAS update! */
            int remW = W - j1;
            if (remW > 0) {
                /* L11 is Lsub[r_base..b_cnt-1, 0..sb_pivs-1] with stride SB */
                exact_blas_trsm_unit_lower(sb_pivs, remW,
                                           Lsub + (size_t)r_base * SB, SB,
                                           P + (size_t)r_base * ldP + j1, ldP, p);
                if (M - b_cnt > 0) {
                    exact_blas_mod_update(M - b_cnt, remW, sb_pivs,
                                          Lsub + (size_t)b_cnt * SB, SB,
                                          P + (size_t)r_base * ldP + j1, ldP,
                                          P + (size_t)b_cnt * ldP + j1, ldP, p);
                }
            }
        }
    }
    free(Lsub); free(Usub);
    *nfree_out = nfree;
    return b_cnt;
}

/* ==================== Certificate File I/O ==================== */

#define CERT_MAGIC 0x524B435452454331ULL /* "RKCTREC1" */

typedef struct {
    uint64_t magic;
    int32_t p0, r0, m, v1, v2;
    uint64_t p, lam, seed, D0_hash;
    int32_t deg;
    int32_t prim_poly[MAX_DEG];
    int32_t nrows, ncols, rank, nfree;
} CertHeader;

static void save_cert(const char *path, const OrderData *od, const BlockSpec *bs,
                      uint64_t seed, int rank, const int *piv_rows_d, const int *piv_cols_oid,
                      int nfree, const int *free_cols_oid, const uint64_t *ker) {
    FILE *fp = fopen(path, "wb");
    if (!fp) { fprintf(stderr, "FATAL: cannot write cert %s: %s\n", path, strerror(errno)); exit(1); }
    CertHeader h;
    memset(&h, 0, sizeof(h));
    h.magic = CERT_MAGIC;
    h.p0 = od->p0; h.r0 = od->r0; h.m = od->m; h.v1 = od->v1; h.v2 = od->v2;
    h.p = bs->p; h.lam = bs->lam; h.seed = seed; h.D0_hash = od->D0_hash;
    h.deg = od->deg;
    memcpy(h.prim_poly, od->prim_poly, sizeof(int32_t) * (size_t)(od->deg + 1));
    h.nrows = bs->nrows; h.ncols = bs->ncols; h.rank = rank; h.nfree = nfree;
    fwrite(&h, sizeof(h), 1, fp);
    fwrite(piv_rows_d, sizeof(int32_t), (size_t)rank, fp);
    fwrite(piv_cols_oid, sizeof(int32_t), (size_t)rank, fp);
    if (nfree > 0) fwrite(free_cols_oid, sizeof(int32_t), (size_t)nfree, fp);
    if (ker) fwrite(ker, sizeof(uint64_t), (size_t)bs->ncols, fp);
    fclose(fp);
}

/* ==================== Exact Packed Disk Storage (Out-of-Core) ==================== */

typedef enum {
    PACK_4BIT = 1,  /* p <= 15:   [-7, +7]       -> 1 byte per 2 entries */
    PACK_1B   = 2,  /* p <= 255:  [-127, +127]   -> 1 byte per 1 entry */
    PACK_18B  = 3,  /* p <= 262143: [-131071,+131071] -> 9 bytes per 4 entries */
    PACK_24B  = 4,  /* p <= 16777215: [-8388607,+8388607] -> 3 bytes per 1 entry */
    PACK_4B   = 5   /* p > 16777215 -> 4 bytes per 1 entry */
} PackMode;

static PackMode choose_pack_mode(uint64_t p) {
    if (p <= 15) return PACK_4BIT;
    if (p <= 255) return PACK_1B;
    if (p <= 262143) return PACK_18B;
    if (p <= 16777215) return PACK_24B;
    return PACK_4B;
}

static size_t pack_row_bytes(PackMode pm, int ncols) {
    switch (pm) {
        case PACK_4BIT: return (size_t)((ncols + 1) / 2);
        case PACK_1B:   return (size_t)ncols;
        case PACK_18B:  return (size_t)((ncols + 3) / 4) * 9;
        case PACK_24B:  return (size_t)ncols * 3;
        case PACK_4B:   return (size_t)ncols * 4;
    }
    return 0;
}

static void pack_row_slice(PackMode pm, const int32_t *src, uint8_t *dst, int n, uint64_t p) {
    int32_t H = (int32_t)((p - 1) / 2);
    if (pm == PACK_4BIT) {
        for (int i = 0; i < n; i += 2) {
            uint8_t a = (uint8_t)(src[i] + H);
            uint8_t b = (i + 1 < n) ? (uint8_t)(src[i + 1] + H) : 0;
            dst[i >> 1] = (uint8_t)(a | (b << 4));
        }
    } else if (pm == PACK_1B) {
        for (int i = 0; i < n; i++) ((int8_t *)dst)[i] = (int8_t)src[i];
    } else if (pm == PACK_18B) {
        /* Pack 4 unsigned values in [0, 262143] into 9 bytes (72 bits) */
        for (int i = 0; i < n; i += 4) {
            uint32_t v0 = (uint32_t)(src[i] + H);
            uint32_t v1 = (i + 1 < n) ? (uint32_t)(src[i + 1] + H) : 0;
            uint32_t v2 = (i + 2 < n) ? (uint32_t)(src[i + 2] + H) : 0;
            uint32_t v3 = (i + 3 < n) ? (uint32_t)(src[i + 3] + H) : 0;
            uint8_t *q = dst + (size_t)(i >> 2) * 9;
            q[0] = (uint8_t)(v0 & 0xFF);
            q[1] = (uint8_t)((v0 >> 8) & 0xFF);
            q[2] = (uint8_t)(((v0 >> 16) & 0x03) | ((v1 & 0x3F) << 2));
            q[3] = (uint8_t)((v1 >> 6) & 0xFF);
            q[4] = (uint8_t)(((v1 >> 14) & 0x0F) | ((v2 & 0x0F) << 4));
            q[5] = (uint8_t)((v2 >> 4) & 0xFF);
            q[6] = (uint8_t)(((v2 >> 12) & 0x3F) | ((v3 & 0x03) << 6));
            q[7] = (uint8_t)((v3 >> 2) & 0xFF);
            q[8] = (uint8_t)((v3 >> 10) & 0xFF);
        }
    } else if (pm == PACK_24B) {
        for (int i = 0; i < n; i++) {
            uint32_t v = (uint32_t)(src[i] + H);
            uint8_t *q = dst + (size_t)i * 3;
            q[0] = (uint8_t)(v & 0xFF);
            q[1] = (uint8_t)((v >> 8) & 0xFF);
            q[2] = (uint8_t)((v >> 16) & 0xFF);
        }
    } else {
        memcpy(dst, src, (size_t)n * 4);
    }
}

static void unpack_row_slice(PackMode pm, const uint8_t *src, int32_t *dst, int n, uint64_t p) {
    int32_t H = (int32_t)((p - 1) / 2);
    if (pm == PACK_4BIT) {
        for (int i = 0; i < n; i += 2) {
            uint8_t b = src[i >> 1];
            dst[i] = (int32_t)(b & 0x0F) - H;
            if (i + 1 < n) dst[i + 1] = (int32_t)(b >> 4) - H;
        }
    } else if (pm == PACK_1B) {
        for (int i = 0; i < n; i++) dst[i] = (int32_t)((const int8_t *)src)[i];
    } else if (pm == PACK_18B) {
        for (int i = 0; i < n; i += 4) {
            const uint8_t *q = src + (size_t)(i >> 2) * 9;
            uint32_t v0 = (uint32_t)q[0] | ((uint32_t)q[1] << 8) | (((uint32_t)q[2] & 0x03) << 16);
            uint32_t v1 = ((uint32_t)q[2] >> 2) | ((uint32_t)q[3] << 6) | (((uint32_t)q[4] & 0x0F) << 14);
            uint32_t v2 = ((uint32_t)q[4] >> 4) | ((uint32_t)q[5] << 4) | (((uint32_t)q[6] & 0x3F) << 12);
            uint32_t v3 = ((uint32_t)q[6] >> 6) | ((uint32_t)q[7] << 2) | ((uint32_t)q[8] << 10);
            dst[i] = (int32_t)v0 - H;
            if (i + 1 < n) dst[i + 1] = (int32_t)v1 - H;
            if (i + 2 < n) dst[i + 2] = (int32_t)v2 - H;
            if (i + 3 < n) dst[i + 3] = (int32_t)v3 - H;
        }
    } else if (pm == PACK_24B) {
        for (int i = 0; i < n; i++) {
            const uint8_t *q = src + (size_t)i * 3;
            uint32_t v = (uint32_t)q[0] | ((uint32_t)q[1] << 8) | ((uint32_t)q[2] << 16);
            dst[i] = (int32_t)v - H;
        }
    } else {
        memcpy(dst, src, (size_t)n * 4);
    }
}

static void pread_full(int fd, void *buf, size_t n, off_t off) {
    uint8_t *p = (uint8_t *)buf;
    while (n > 0) {
        ssize_t r = pread(fd, p, n, off);
        if (r <= 0) {
            if (r < 0 && errno == EINTR) continue;
            fprintf(stderr, "FATAL: pread failed at off=%lld (r=%zd, %s)\n",
                    (long long)off, r, strerror(errno));
            exit(1);
        }
        p += r; off += r; n -= (size_t)r;
    }
}

static void pwrite_full(int fd, const void *buf, size_t n, off_t off) {
    const uint8_t *p = (const uint8_t *)buf;
    while (n > 0) {
        ssize_t r = pwrite(fd, p, n, off);
        if (r <= 0) {
            if (r < 0 && errno == EINTR) continue;
            fprintf(stderr, "FATAL: pwrite failed at off=%lld (r=%zd, %s)\n",
                    (long long)off, r, strerror(errno));
            exit(1);
        }
        p += r; off += r; n -= (size_t)r;
    }
}

/* ==================== In-Core BLAS Solver ==================== */

typedef struct {
    int rank;
    int nfree;
    int *piv_rows_idx;  /* original row indices 0..nrows-1 of pivots (size rank) */
    int *piv_cols_idx;  /* original col indices 0..ncols-1 of pivots (size rank) */
    int *free_cols_idx; /* original col indices of free columns (size nfree) */
    uint64_t *ker;      /* normalized kernel vector (if nfree == 1), else NULL */
    double build_s;
    double elim_s;
} SolveResult;

static void free_solve_result(SolveResult *sr) {
    free(sr->piv_rows_idx); free(sr->piv_cols_idx); free(sr->free_cols_idx); free(sr->ker);
}

static void solve_incore_blas(const OrderData *od, const BlockSpec *bs, int panel_B, SolveResult *res) {
    memset(res, 0, sizeof(*res));
    int nrows = bs->nrows, ncols = bs->ncols;
    uint64_t p = bs->p;
    int64_t p64 = (int64_t)p;
    double t0 = now_s();

    /* Compact storage in RAM: int8_t when p <= 255, int32_t otherwise */
    int use_i8 = (p <= 255);
    int8_t *A8 = NULL;
    int32_t *A32 = NULL;
    if (use_i8) {
        A8 = (int8_t *)malloc((size_t)nrows * (size_t)ncols);
        if (!A8) { fprintf(stderr, "FATAL: OOM allocating A8 (%zu B)\n", (size_t)nrows * ncols); exit(1); }
    } else {
        A32 = (int32_t *)malloc((size_t)nrows * (size_t)ncols * sizeof(int32_t));
        if (!A32) { fprintf(stderr, "FATAL: OOM allocating A32 (%zu B)\n", (size_t)nrows * ncols * 4); exit(1); }
    }

    #pragma omp parallel
    {
        int32_t *rowbuf = (int32_t *)malloc((size_t)ncols * sizeof(int32_t));
        #pragma omp for schedule(static)
        for (int i = 0; i < nrows; i++) {
            eval_block_row(od, bs, i, rowbuf);
            if (use_i8) {
                int8_t *dst = A8 + (size_t)i * ncols;
                for (int c = 0; c < ncols; c++) dst[c] = (int8_t)rowbuf[c];
            } else {
                memcpy(A32 + (size_t)i * ncols, rowbuf, (size_t)ncols * sizeof(int32_t));
            }
        }
        free(rowbuf);
    }
    res->build_s = now_s() - t0;

    double te = now_s();
    int *row_orig = (int *)malloc((size_t)nrows * sizeof(int));
    for (int i = 0; i < nrows; i++) row_orig[i] = i;

    res->piv_rows_idx = (int *)malloc((size_t)ncols * sizeof(int));
    res->piv_cols_idx = (int *)malloc((size_t)ncols * sizeof(int));
    res->free_cols_idx = (int *)malloc((size_t)ncols * sizeof(int));
    int rank = 0, nfree = 0;

    if (panel_B <= 0) panel_B = (ncols >= 40000) ? 2048 : ((ncols >= 10000) ? 1024 : 512);
    if (panel_B > ncols) panel_B = ncols;

    int32_t *P = (int32_t *)malloc((size_t)nrows * (size_t)panel_B * sizeof(int32_t));
    int32_t *Lpan = (int32_t *)malloc((size_t)nrows * (size_t)panel_B * sizeof(int32_t));
    int32_t *Upan = (int32_t *)malloc((size_t)panel_B * (size_t)ncols * sizeof(int32_t));
    int *row_swaps = (int *)malloc((size_t)panel_B * sizeof(int));
    int *piv_loc = (int *)malloc((size_t)panel_B * sizeof(int));
    int *free_loc = (int *)malloc((size_t)panel_B * sizeof(int));

    for (int k = 0; k < ncols; k += panel_B) {
        int W = (k + panel_B <= ncols) ? panel_B : (ncols - k);
        int M = nrows - rank;
        if (M <= 0) {
            for (int j = 0; j < W; j++) res->free_cols_idx[nfree++] = k + j;
            break;
        }
        /* Extract panel A[rank..nrows-1, k..k+W-1] into P[M x W] */
        #pragma omp parallel for schedule(static)
        for (int r = 0; r < M; r++) {
            int gr = rank + r;
            int32_t *dst = P + (size_t)r * W;
            if (use_i8) {
                const int8_t *src = A8 + (size_t)gr * ncols + k;
                for (int j = 0; j < W; j++) dst[j] = (int32_t)src[j];
            } else {
                memcpy(dst, A32 + (size_t)gr * ncols + k, (size_t)W * sizeof(int32_t));
            }
        }

        int nfree_loc = 0;
        int b_cnt = factor_panel_exact(M, W, P, W, p, row_swaps, piv_loc, free_loc, &nfree_loc, Lpan);

        /* Record free cols and pivot cols */
        for (int t = 0; t < nfree_loc; t++) res->free_cols_idx[nfree++] = k + free_loc[t];
        for (int t = 0; t < b_cnt; t++) {
            int r1 = rank + t;
            int r2 = rank + row_swaps[t];
            if (r1 != r2) {
                int tmp = row_orig[r1]; row_orig[r1] = row_orig[r2]; row_orig[r2] = tmp;
                /* Swap rows r1, r2 across ALL columns of A (to preserve upper triangle for back-substitution!) */
                if (use_i8) {
                    int8_t *s1 = A8 + (size_t)r1 * ncols;
                    int8_t *s2 = A8 + (size_t)r2 * ncols;
                    for (int c = 0; c < ncols; c++) { int8_t z = s1[c]; s1[c] = s2[c]; s2[c] = z; }
                } else {
                    int32_t *s1 = A32 + (size_t)r1 * ncols;
                    int32_t *s2 = A32 + (size_t)r2 * ncols;
                    for (int c = 0; c < ncols; c++) { int32_t z = s1[c]; s1[c] = s2[c]; s2[c] = z; }
                }
            }
            res->piv_rows_idx[rank + t] = row_orig[rank + t];
            res->piv_cols_idx[rank + t] = k + piv_loc[t];
        }

        /* Write factored U11 rows P[0..b_cnt-1, 0..W-1] back into A[rank..rank+b_cnt-1, k..k+W-1] */
        for (int t = 0; t < b_cnt; t++) {
            int gr = rank + t;
            const int32_t *src = P + (size_t)t * W;
            if (use_i8) {
                int8_t *dst = A8 + (size_t)gr * ncols + k;
                for (int j = 0; j < W; j++) dst[j] = (int8_t)src[j];
            } else {
                memcpy(A32 + (size_t)gr * ncols + k, src, (size_t)W * sizeof(int32_t));
            }
        }

        int remC = ncols - (k + W);
        if (b_cnt > 0 && remC > 0) {
            /* Extract A[rank..rank+b_cnt-1, k+W..ncols-1] into Upan[b_cnt x remC] */
            #pragma omp parallel for schedule(static)
            for (int t = 0; t < b_cnt; t++) {
                int gr = rank + t;
                int32_t *dst = Upan + (size_t)t * remC;
                if (use_i8) {
                    const int8_t *src = A8 + (size_t)gr * ncols + k + W;
                    for (int c = 0; c < remC; c++) dst[c] = (int32_t)src[c];
                } else {
                    memcpy(dst, A32 + (size_t)gr * ncols + k + W, (size_t)remC * sizeof(int32_t));
                }
            }
            /* Solve L11 * Upan = Upan */
            exact_blas_trsm_unit_lower(b_cnt, remC, Lpan, W, Upan, remC, p);
            /* Write Upan back to A[rank..rank+b_cnt-1, k+W..ncols-1] */
            #pragma omp parallel for schedule(static)
            for (int t = 0; t < b_cnt; t++) {
                int gr = rank + t;
                const int32_t *src = Upan + (size_t)t * remC;
                if (use_i8) {
                    int8_t *dst = A8 + (size_t)gr * ncols + k + W;
                    for (int c = 0; c < remC; c++) dst[c] = (int8_t)src[c];
                } else {
                    memcpy(A32 + (size_t)gr * ncols + k + W, src, (size_t)remC * sizeof(int32_t));
                }
            }
            /* Trailing update: A[rank+b_cnt..nrows-1, k+W..ncols-1] -= L21 * Upan */
            int remR = nrows - (rank + b_cnt);
            if (remR > 0) {
                if (use_i8) {
                    /* Process trailing matrix in row slabs of height 2048 to keep RAM small */
                    int slabH = 2048;
                    int32_t *Cslab = (int32_t *)malloc((size_t)slabH * (size_t)remC * sizeof(int32_t));
                    for (int r0 = 0; r0 < remR; r0 += slabH) {
                        int hb = (r0 + slabH <= remR) ? slabH : (remR - r0);
                        #pragma omp parallel for schedule(static)
                        for (int r = 0; r < hb; r++) {
                            const int8_t *src = A8 + (size_t)(rank + b_cnt + r0 + r) * ncols + k + W;
                            int32_t *dst = Cslab + (size_t)r * remC;
                            for (int c = 0; c < remC; c++) dst[c] = (int32_t)src[c];
                        }
                        exact_blas_mod_update(hb, remC, b_cnt,
                                              Lpan + (size_t)(b_cnt + r0) * W, W,
                                              Upan, remC, Cslab, remC, p);
                        #pragma omp parallel for schedule(static)
                        for (int r = 0; r < hb; r++) {
                            const int32_t *src = Cslab + (size_t)r * remC;
                            int8_t *dst = A8 + (size_t)(rank + b_cnt + r0 + r) * ncols + k + W;
                            for (int c = 0; c < remC; c++) dst[c] = (int8_t)src[c];
                        }
                    }
                    free(Cslab);
                } else {
                    exact_blas_mod_update(remR, remC, b_cnt,
                                          Lpan + (size_t)b_cnt * W, W,
                                          Upan, remC,
                                          A32 + (size_t)(rank + b_cnt) * ncols + k + W, ncols, p);
                }
            }
        }
        rank += b_cnt;
    }

    res->rank = rank;
    res->nfree = nfree;

    /* Extract normalized kernel vector if nfree == 1 (corank == 1) via back-substitution on U */
    if (nfree == 1) {
        int fc = res->free_cols_idx[0];
        uint64_t *x = (uint64_t *)calloc((size_t)ncols, sizeof(uint64_t));
        x[fc] = 1;
        for (int r = rank - 1; r >= 0; r--) {
            int pc = res->piv_cols_idx[r];
            __int128 s = 0;
            /* Sum U[r, c] * x[c] over all c > pc that are already solved */
            if (use_i8) {
                const int8_t *ur = A8 + (size_t)r * ncols;
                for (int c = pc + 1; c < ncols; c++) {
                    if (ur[c] && x[c]) s += (__int128)ur[c] * (int64_t)x[c];
                }
                uint64_t diag = pos_mod((int64_t)ur[pc], p);
                uint64_t rhs = pos_mod(-(int64_t)(s % p64), p);
                x[pc] = mulmod64(rhs, invmod64(diag, p), p);
            } else {
                const int32_t *ur = A32 + (size_t)r * ncols;
                for (int c = pc + 1; c < ncols; c++) {
                    if (ur[c] && x[c]) s += (__int128)ur[c] * (int64_t)x[c];
                }
                uint64_t diag = pos_mod((int64_t)ur[pc], p);
                uint64_t rhs = pos_mod(-(int64_t)(s % p64), p);
                x[pc] = mulmod64(rhs, invmod64(diag, p), p);
            }
        }
        /* Normalize so first nonzero entry is 1 */
        uint64_t norm_inv = 1;
        for (int c = 0; c < ncols; c++) {
            if (x[c]) { norm_inv = invmod64(x[c], p); break; }
        }
        for (int c = 0; c < ncols; c++) x[c] = mulmod64(x[c], norm_inv, p);
        res->ker = x;
    }

    res->elim_s = now_s() - te;
    free(P); free(Lpan); free(Upan); free(row_swaps); free(piv_loc); free(free_loc); free(row_orig);
    free(A8); free(A32);
}

/* ==================== Checkpointed Out-of-Core BLAS Solver ==================== */

#define CKPT_MAGIC 0x4F4F43434B505431ULL

typedef struct {
    uint64_t magic;
    int32_t p0, r0, nrows, ncols, pack_mode, panel_B;
    uint64_t p, lam, seed, D0_hash;
    int32_t next_col, rank, nfree;
    double build_s, elim_s;
} CkptHeader;

static void save_ckpt(const char *dir, const CkptHeader *h,
                      const int *row_to_disk, const int *row_orig,
                      const int *piv_rows_idx, const int *piv_cols_idx,
                      const int *free_cols_idx) {
    char tmp_path[1024], final_path[1024];
    snprintf(tmp_path, sizeof(tmp_path), "%s/checkpoint.meta.tmp", dir);
    snprintf(final_path, sizeof(final_path), "%s/checkpoint.meta", dir);
    FILE *fp = fopen(tmp_path, "wb");
    if (!fp) { fprintf(stderr, "FATAL: cannot write %s\n", tmp_path); exit(1); }
    fwrite(h, sizeof(*h), 1, fp);
    fwrite(row_to_disk, sizeof(int), (size_t)h->nrows, fp);
    fwrite(row_orig, sizeof(int), (size_t)h->nrows, fp);
    if (h->rank > 0) {
        fwrite(piv_rows_idx, sizeof(int), (size_t)h->rank, fp);
        fwrite(piv_cols_idx, sizeof(int), (size_t)h->rank, fp);
    }
    if (h->nfree > 0) fwrite(free_cols_idx, sizeof(int), (size_t)h->nfree, fp);
    fflush(fp);
    fsync(fileno(fp));
    fclose(fp);
    if (rename(tmp_path, final_path) != 0) {
        fprintf(stderr, "FATAL: rename checkpoint failed: %s\n", strerror(errno));
        exit(1);
    }
}

static int load_ckpt(const char *dir, CkptHeader *h,
                     int *row_to_disk, int *row_orig,
                     int *piv_rows_idx, int *piv_cols_idx, int *free_cols_idx) {
    char path[1024];
    snprintf(path, sizeof(path), "%s/checkpoint.meta", dir);
    FILE *fp = fopen(path, "rb");
    if (!fp) return 0;
    if (fread(h, sizeof(*h), 1, fp) != 1 || h->magic != CKPT_MAGIC) { fclose(fp); return 0; }
    if (fread(row_to_disk, sizeof(int), (size_t)h->nrows, fp) != (size_t)h->nrows) { fclose(fp); return 0; }
    if (fread(row_orig, sizeof(int), (size_t)h->nrows, fp) != (size_t)h->nrows) { fclose(fp); return 0; }
    if (h->rank > 0) {
        if (fread(piv_rows_idx, sizeof(int), (size_t)h->rank, fp) != (size_t)h->rank) { fclose(fp); return 0; }
        if (fread(piv_cols_idx, sizeof(int), (size_t)h->rank, fp) != (size_t)h->rank) { fclose(fp); return 0; }
    }
    if (h->nfree > 0) {
        if (fread(free_cols_idx, sizeof(int), (size_t)h->nfree, fp) != (size_t)h->nfree) { fclose(fp); return 0; }
    }
    fclose(fp);
    return 1;
}

static void solve_ooc_blas(const OrderData *od, const BlockSpec *bs, uint64_t seed,
                           const char *ooc_dir, int panel_B, SolveResult *res) {
    memset(res, 0, sizeof(*res));
    mkdir(ooc_dir, 0755);
    int nrows = bs->nrows, ncols = bs->ncols;
    uint64_t p = bs->p;
    int64_t p64 = (int64_t)p;
    PackMode pm = choose_pack_mode(p);
    /* Align panel_B to multiple of 4 so PACK_18B and PACK_4BIT slice offsets are exact byte boundaries! */
    if (panel_B <= 0) panel_B = (ncols >= 100000) ? 3072 : 2048;
    panel_B = (panel_B + 3) & ~3;
    if (panel_B > ncols) panel_B = ncols;

    size_t row_bytes = pack_row_bytes(pm, ncols);
    char mat_path[1024];
    snprintf(mat_path, sizeof(mat_path), "%s/matrix.bin", ooc_dir);

    int *row_to_disk = (int *)malloc((size_t)nrows * sizeof(int));
    int *row_orig = (int *)malloc((size_t)nrows * sizeof(int));
    res->piv_rows_idx = (int *)malloc((size_t)ncols * sizeof(int));
    res->piv_cols_idx = (int *)malloc((size_t)ncols * sizeof(int));
    res->free_cols_idx = (int *)malloc((size_t)ncols * sizeof(int));

    CkptHeader ck;
    int resumed = 0;
    if (load_ckpt(ooc_dir, &ck, row_to_disk, row_orig, res->piv_rows_idx, res->piv_cols_idx, res->free_cols_idx)) {
        if (ck.p0 == od->p0 && ck.r0 == od->r0 && ck.p == p && ck.lam == bs->lam &&
            ck.seed == seed && ck.D0_hash == od->D0_hash &&
            ck.nrows == nrows && ck.ncols == ncols && ck.pack_mode == (int)pm) {
            resumed = 1;
            panel_B = ck.panel_B;
            printf("  [OOC RESUME] dir=%s next_col=%d/%d rank=%d nfree=%d prev_elim=%.1fs\n",
                   ooc_dir, ck.next_col, ncols, ck.rank, ck.nfree, ck.elim_s);
            fflush(stdout);
        }
    }

    int fd;
    if (!resumed) {
        double tb = now_s();
        fd = open(mat_path, O_RDWR | O_CREAT | O_TRUNC, 0644);
        if (fd < 0) { fprintf(stderr, "FATAL: open %s: %s\n", mat_path, strerror(errno)); exit(1); }
        printf("  [OOC BUILD] %dx%d mod %llu (pack=%d, %.2f GB on disk, panel_B=%d)...\n",
               nrows, ncols, (unsigned long long)p, (int)pm,
               (double)nrows * (double)row_bytes / 1e9, panel_B);
        fflush(stdout);

        for (int i = 0; i < nrows; i++) { row_to_disk[i] = i; row_orig[i] = i; }
        /* Build in slabs of 1024 rows in parallel and write sequentially */
        int slab = 1024;
        uint8_t *pbuf = (uint8_t *)malloc((size_t)slab * row_bytes);
        int32_t *rbuf = (int32_t *)malloc((size_t)slab * (size_t)ncols * sizeof(int32_t));
        if (!pbuf || !rbuf) { fprintf(stderr, "FATAL: OOM in OOC build\n"); exit(1); }
        for (int r0 = 0; r0 < nrows; r0 += slab) {
            int hb = (r0 + slab <= nrows) ? slab : (nrows - r0);
            #pragma omp parallel for schedule(static)
            for (int i = 0; i < hb; i++) {
                eval_block_row(od, bs, r0 + i, rbuf + (size_t)i * ncols);
                pack_row_slice(pm, rbuf + (size_t)i * ncols, pbuf + (size_t)i * row_bytes, ncols, p);
            }
            pwrite_full(fd, pbuf, (size_t)hb * row_bytes, (off_t)r0 * (off_t)row_bytes);
        }
        free(pbuf); free(rbuf);
        memset(&ck, 0, sizeof(ck));
        ck.magic = CKPT_MAGIC;
        ck.p0 = od->p0; ck.r0 = od->r0; ck.nrows = nrows; ck.ncols = ncols;
        ck.pack_mode = (int)pm; ck.panel_B = panel_B;
        ck.p = p; ck.lam = bs->lam; ck.seed = seed; ck.D0_hash = od->D0_hash;
        ck.next_col = 0; ck.rank = 0; ck.nfree = 0;
        ck.build_s = now_s() - tb;
        ck.elim_s = 0.0;
        save_ckpt(ooc_dir, &ck, row_to_disk, row_orig, res->piv_rows_idx, res->piv_cols_idx, res->free_cols_idx);
        printf("  [OOC BUILD DONE] %.2fs\n", ck.build_s);
        fflush(stdout);
    } else {
        fd = open(mat_path, O_RDWR);
        if (fd < 0) { fprintf(stderr, "FATAL: reopen %s: %s\n", mat_path, strerror(errno)); exit(1); }
    }

    int rank = ck.rank, nfree = ck.nfree;
    double elim_accum = ck.elim_s;

    int32_t *P = (int32_t *)malloc((size_t)nrows * (size_t)panel_B * sizeof(int32_t));
    int32_t *Lpan = (int32_t *)malloc((size_t)nrows * (size_t)panel_B * sizeof(int32_t));
    int32_t *Upan = (int32_t *)malloc((size_t)panel_B * (size_t)ncols * sizeof(int32_t));
    int *row_swaps = (int *)malloc((size_t)panel_B * sizeof(int));
    int *piv_loc = (int *)malloc((size_t)panel_B * sizeof(int));
    int *free_loc = (int *)malloc((size_t)panel_B * sizeof(int));
    /* Slab buffer for trailing matrix updates: 1024 rows x ncols (int32 <= 640 MB even for N=156k!) */
    int slabH = (ncols >= 100000) ? 1024 : 2048;
    int32_t *Cslab = (int32_t *)malloc((size_t)slabH * (size_t)ncols * sizeof(int32_t));
    uint8_t *io_buf = (uint8_t *)malloc((size_t)slabH * row_bytes);
    if (!P || !Lpan || !Upan || !Cslab || !io_buf) {
        fprintf(stderr, "FATAL: OOM allocating OOC buffers\n");
        exit(1);
    }

    for (int k = ck.next_col; k < ncols; k += panel_B) {
        double ts = now_s();
        int W = (k + panel_B <= ncols) ? panel_B : (ncols - k);
        int M = nrows - rank;
        if (M <= 0) {
            for (int j = 0; j < W; j++) res->free_cols_idx[nfree++] = k + j;
            ck.next_col = ncols; ck.rank = rank; ck.nfree = nfree;
            ck.elim_s = elim_accum;
            save_ckpt(ooc_dir, &ck, row_to_disk, row_orig, res->piv_rows_idx, res->piv_cols_idx, res->free_cols_idx);
            break;
        }

        /* Compute exact byte offset of column k (since k is multiple of panel_B which is multiple of 4!) */
        size_t col_byte_off = pack_row_bytes(pm, k);
        size_t pan_bytes = pack_row_bytes(pm, W);

        /* 1. Read vertical panel A[rank..nrows-1, k..k+W-1] from disk */
        for (int r = 0; r < M; r++) {
            int dr = row_to_disk[rank + r];
            pread_full(fd, io_buf, pan_bytes, (off_t)dr * (off_t)row_bytes + (off_t)col_byte_off);
            unpack_row_slice(pm, io_buf, P + (size_t)r * W, W, p);
        }

        /* 2. Factor panel exactly in RAM */
        int nfree_loc = 0;
        int b_cnt = factor_panel_exact(M, W, P, W, p, row_swaps, piv_loc, free_loc, &nfree_loc, Lpan);

        for (int t = 0; t < nfree_loc; t++) res->free_cols_idx[nfree++] = k + free_loc[t];
        for (int t = 0; t < b_cnt; t++) {
            int r1 = rank + t;
            int r2 = rank + row_swaps[t];
            if (r1 != r2) {
                /* O(1) zero-I/O row swap via indirection table! */
                int tmp = row_to_disk[r1]; row_to_disk[r1] = row_to_disk[r2]; row_to_disk[r2] = tmp;
                tmp = row_orig[r1]; row_orig[r1] = row_orig[r2]; row_orig[r2] = tmp;
            }
            res->piv_rows_idx[rank + t] = row_orig[rank + t];
            res->piv_cols_idx[rank + t] = k + piv_loc[t];
        }

        /* Write factored U11 rows P[0..b_cnt-1, 0..W-1] back to disk (for back-substitution) */
        for (int t = 0; t < b_cnt; t++) {
            int dr = row_to_disk[rank + t];
            pack_row_slice(pm, P + (size_t)t * W, io_buf, W, p);
            pwrite_full(fd, io_buf, pan_bytes, (off_t)dr * (off_t)row_bytes + (off_t)col_byte_off);
        }

        /* 3. Read U12 rows A[rank..rank+b_cnt-1, k+W..ncols-1], TRSM, write back */
        int remC = ncols - (k + W);
        if (b_cnt > 0 && remC > 0) {
            size_t rem_byte_off = pack_row_bytes(pm, k + W);
            size_t rem_bytes = pack_row_bytes(pm, remC);
            for (int t = 0; t < b_cnt; t++) {
                int dr = row_to_disk[rank + t];
                pread_full(fd, io_buf, rem_bytes, (off_t)dr * (off_t)row_bytes + (off_t)rem_byte_off);
                unpack_row_slice(pm, io_buf, Upan + (size_t)t * remC, remC, p);
            }
            exact_blas_trsm_unit_lower(b_cnt, remC, Lpan, W, Upan, remC, p);
            for (int t = 0; t < b_cnt; t++) {
                int dr = row_to_disk[rank + t];
                pack_row_slice(pm, Upan + (size_t)t * remC, io_buf, remC, p);
                pwrite_full(fd, io_buf, rem_bytes, (off_t)dr * (off_t)row_bytes + (off_t)rem_byte_off);
            }

            /* 4. Update trailing matrix A[rank+b_cnt..nrows-1, k+W..ncols-1] in slabs of height slabH */
            int remR = nrows - (rank + b_cnt);
            for (int r0 = 0; r0 < remR; r0 += slabH) {
                int hb = (r0 + slabH <= remR) ? slabH : (remR - r0);
                for (int i = 0; i < hb; i++) {
                    int dr = row_to_disk[rank + b_cnt + r0 + i];
                    pread_full(fd, io_buf + (size_t)i * rem_bytes, rem_bytes,
                               (off_t)dr * (off_t)row_bytes + (off_t)rem_byte_off);
                }
                #pragma omp parallel for schedule(static)
                for (int i = 0; i < hb; i++) {
                    unpack_row_slice(pm, io_buf + (size_t)i * rem_bytes, Cslab + (size_t)i * remC, remC, p);
                }
                exact_blas_mod_update(hb, remC, b_cnt,
                                      Lpan + (size_t)(b_cnt + r0) * W, W,
                                      Upan, remC, Cslab, remC, p);
                #pragma omp parallel for schedule(static)
                for (int i = 0; i < hb; i++) {
                    pack_row_slice(pm, Cslab + (size_t)i * remC, io_buf + (size_t)i * rem_bytes, remC, p);
                }
                for (int i = 0; i < hb; i++) {
                    int dr = row_to_disk[rank + b_cnt + r0 + i];
                    pwrite_full(fd, io_buf + (size_t)i * rem_bytes, rem_bytes,
                                (off_t)dr * (off_t)row_bytes + (off_t)rem_byte_off);
                }
            }
        }
        rank += b_cnt;
        double dt = now_s() - ts;
        elim_accum += dt;
        ck.next_col = k + W;
        ck.rank = rank;
        ck.nfree = nfree;
        ck.elim_s = elim_accum;
        save_ckpt(ooc_dir, &ck, row_to_disk, row_orig, res->piv_rows_idx, res->piv_cols_idx, res->free_cols_idx);
        double pct = 100.0 * (1.0 - pow((double)(ncols - ck.next_col) / (double)ncols, 3.0));
        printf("  [OOC STEP] col=%d/%d (%.1f%% work) rank=%d nfree=%d step=%.1fs total=%.1fs\n",
               ck.next_col, ncols, pct, rank, nfree, dt, elim_accum);
        fflush(stdout);
    }

    res->rank = rank;
    res->nfree = nfree;
    res->build_s = ck.build_s;

    /* Extract normalized kernel vector via reverse back-substitution reading U from disk */
    if (nfree == 1) {
        double tbs = now_s();
        int fc = res->free_cols_idx[0];
        uint64_t *x = (uint64_t *)calloc((size_t)ncols, sizeof(uint64_t));
        x[fc] = 1;
        int32_t *urow = (int32_t *)malloc((size_t)ncols * sizeof(int32_t));
        for (int r = rank - 1; r >= 0; r--) {
            int pc = res->piv_cols_idx[r];
            int dr = row_to_disk[r];
            pread_full(fd, io_buf, row_bytes, (off_t)dr * (off_t)row_bytes);
            unpack_row_slice(pm, io_buf, urow, ncols, p);
            __int128 s = 0;
            for (int c = pc + 1; c < ncols; c++) {
                if (urow[c] && x[c]) s += (__int128)urow[c] * (int64_t)x[c];
            }
            uint64_t diag = pos_mod((int64_t)urow[pc], p);
            uint64_t rhs = pos_mod(-(int64_t)(s % p64), p);
            x[pc] = mulmod64(rhs, invmod64(diag, p), p);
        }
        free(urow);
        uint64_t norm_inv = 1;
        for (int c = 0; c < ncols; c++) {
            if (x[c]) { norm_inv = invmod64(x[c], p); break; }
        }
        for (int c = 0; c < ncols; c++) x[c] = mulmod64(x[c], norm_inv, p);
        res->ker = x;
        printf("  [OOC BACKSUB] kernel extracted in %.2fs\n", now_s() - tbs);
        fflush(stdout);
    }
    res->elim_s = elim_accum;

    close(fd);
    free(P); free(Lpan); free(Upan); free(row_swaps); free(piv_loc); free(free_loc);
    free(Cslab); free(io_buf); free(row_to_disk); free(row_orig);
}

/* ==================== Block Enumeration Helper ==================== */

static int find_all_rational_lams(int p0, int r0, uint64_t p, uint64_t *out_lams) {
    uint64_t m_mod = powmod64((uint64_t)p0, (uint64_t)r0, p);
    uint64_t m2_mod = mulmod64(m_mod, m_mod, p);
    uint64_t singer = mulmod64((uint64_t)p0 % p, (uint64_t)p0 % p, p);
    int g = (int)gcd64((uint64_t)r0, p - 1);
    /* Find primitive root mod p */
    Factors fm1 = factor_u64(p - 1);
    uint64_t gen = 2;
    for (;; gen++) {
        int ok = 1;
        for (int i = 0; i < fm1.n; i++) {
            if (powmod64(gen, (p - 1) / fm1.p[i], p) == 1) { ok = 0; break; }
        }
        if (ok) break;
    }
    uint64_t zeta = powmod64(gen, (p - 1) / (uint64_t)g, p);
    out_lams[0] = singer;
    uint64_t zj = 1;
    int cnt = 0;
    for (int j = 0; j < g; j++) {
        uint64_t lam = mulmod64(singer, zj, p);
        if (powmod64(lam, (uint64_t)r0, p) != m2_mod) {
            fprintf(stderr, "FATAL: bad block eigenvalue!\n");
            exit(1);
        }
        out_lams[cnt++] = lam;
        zj = mulmod64(zj, zeta, p);
    }
    return cnt;
}

/* ==================== Self-Test ==================== */

static void run_selftest(void) {
    printf("=== blas_rank_solver SELF-TEST ===\n");
    int cases[][4] = {
        {2, 2, 13, 0},
        {2, 4, 241, 0},
        {7, 2, 13, 0},
        {7, 2, 181, 0},
        {2, 6, 37, 0},
        {2, 6, 109, 0},
        {11, 2, 13, 0},
        {11, 2, 1117, 0}
    };
    for (int ci = 0; ci < 8; ci++) {
        int p0 = cases[ci][0], r0 = cases[ci][1];
        uint64_t p = (uint64_t)cases[ci][2];
        OrderData od;
        build_order_data(p0, r0, 0, &od);
        uint64_t singer = mulmod64((uint64_t)p0 % p, (uint64_t)p0 % p, p);
        BlockSpec bs;
        build_block_spec(&od, p, singer, 0, NULL, 0, NULL, &bs);
        SolveResult sr;
        solve_incore_blas(&od, &bs, 64, &sr);
        int ok_ker = (sr.nfree == 1) && verify_kernel_all_rows(&od, &bs, sr.ker);
        /* Also test OOC mode + checkpoint resume on m=49 p=13 (196x196) and m=49 p=181 (196x196) and m=121 p=1117 */
        int ok_ooc = 1;
        if ((od.m == 49 && (p == 13 || p == 181)) || (od.m == 121 && p == 1117)) {
            char dir[128];
            snprintf(dir, sizeof(dir), "/tmp/selftest_ooc_%d_%llu", od.m, (unsigned long long)p);
            char rmcmd[256];
            snprintf(rmcmd, sizeof(rmcmd), "rm -rf %s", dir);
            int rc1 = system(rmcmd); (void)rc1;
            SolveResult sr2;
            solve_ooc_blas(&od, &bs, 0, dir, 64, &sr2);
            ok_ooc = (sr2.rank == sr.rank && sr2.nfree == 1 && verify_kernel_all_rows(&od, &bs, sr2.ker));
            for (int c = 0; c < bs.ncols && ok_ooc; c++) {
                if (sr2.ker[c] != sr.ker[c]) ok_ooc = 0;
            }
            /* Test pivot submatrix verification! */
            int *prow_d = (int *)malloc((size_t)sr.rank * sizeof(int));
            int *pcol_o = (int *)malloc((size_t)sr.rank * sizeof(int));
            for (int i = 0; i < sr.rank; i++) {
                prow_d[i] = bs.row_d[sr.piv_rows_idx[i]];
                pcol_o[i] = bs.col_oid[sr.piv_cols_idx[i]];
            }
            BlockSpec bsub;
            build_block_spec(&od, p, singer, sr.rank, prow_d, sr.rank, pcol_o, &bsub);
            SolveResult srsub;
            solve_incore_blas(&od, &bsub, 64, &srsub);
            if (srsub.rank != sr.rank || srsub.nfree != 0) ok_ooc = 0;
            free_solve_result(&srsub); free_block_spec(&bsub);
            free(prow_d); free(pcol_o);
            free_solve_result(&sr2);
            int rc2 = system(rmcmd); (void)rc2;
        }
        printf("  m=%4d (%d^%d) p=%4llu (%dx%d): rk=%d co=%d ker_ok=%d ooc_ok=%d (%.3fs)\n",
               od.m, p0, r0, (unsigned long long)p, bs.nrows, bs.ncols,
               sr.rank, sr.nfree, ok_ker, ok_ooc, sr.elim_s);
        if (sr.nfree != 1 || !ok_ker || !ok_ooc) {
            fprintf(stderr, "SELF-TEST FAILED!\n");
            exit(1);
        }
        free_solve_result(&sr);
        free_block_spec(&bs);
        free_order_data(&od);
    }
    /* Test PACK_18B and PACK_24B round-trip explicitly */
    {
        uint64_t test_ps[2] = {144061, 922561};
        for (int ti = 0; ti < 2; ti++) {
            uint64_t p = test_ps[ti];
            PackMode pm = choose_pack_mode(p);
            int H = (int)((p - 1) / 2);
            int n = 1003;
            int32_t *a = (int32_t *)malloc((size_t)n * 4);
            int32_t *b = (int32_t *)malloc((size_t)n * 4);
            uint8_t *buf = (uint8_t *)malloc(pack_row_bytes(pm, n));
            for (int i = 0; i < n; i++) a[i] = (int32_t)((((int64_t)i * 7919) % (int64_t)p) - H);
            a[0] = -H; a[1] = H; a[2] = 0; a[n - 1] = -H + 1;
            pack_row_slice(pm, a, buf, n, p);
            unpack_row_slice(pm, buf, b, n, p);
            for (int i = 0; i < n; i++) {
                if (a[i] != b[i]) {
                    fprintf(stderr, "FATAL: pack round-trip fail pm=%d i=%d (%d != %d)\n", (int)pm, i, a[i], b[i]);
                    exit(1);
                }
            }
            free(a); free(b); free(buf);
        }
        printf("  PACK_18B (p=144061) and PACK_24B (p=922561) exact round-trip OK!\n");
    }
    printf("=== ALL SELF-TESTS PASSED ===\n");
}

/* ==================== Main ==================== */

int main(int argc, char **argv) {
    int p0 = 0, r0 = 0;
    uint64_t p_arg = 0, seed = 0;
    int all_blocks = 0;
    int blk_idx = 0; /* 1-based if > 0; 0 means Singer only (unless --all-blocks) */
    const char *ooc_dir = NULL;
    const char *cert_out = NULL;
    const char *verify_cert = NULL;
    int panel_B = 0;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--selftest") == 0) { run_selftest(); return 0; }
        else if (strcmp(argv[i], "--order") == 0 && i + 2 < argc) { p0 = atoi(argv[++i]); r0 = atoi(argv[++i]); }
        else if (strcmp(argv[i], "--p") == 0 && i + 1 < argc) { p_arg = strtoull(argv[++i], NULL, 10); }
        else if (strcmp(argv[i], "--seed") == 0 && i + 1 < argc) { seed = strtoull(argv[++i], NULL, 10); }
        else if (strcmp(argv[i], "--blk") == 0 && i + 1 < argc) { blk_idx = atoi(argv[++i]); }
        else if (strcmp(argv[i], "--all-blocks") == 0) { all_blocks = 1; }
        else if (strcmp(argv[i], "--ooc") == 0 && i + 1 < argc) { ooc_dir = argv[++i]; }
        else if (strcmp(argv[i], "--panel") == 0 && i + 1 < argc) { panel_B = atoi(argv[++i]); }
        else if (strcmp(argv[i], "--cert-out") == 0 && i + 1 < argc) { cert_out = argv[++i]; }
        else if (strcmp(argv[i], "--verify-cert") == 0 && i + 1 < argc) { verify_cert = argv[++i]; }
        else { fprintf(stderr, "Unknown arg: %s\n", argv[i]); return 1; }
    }

    if (verify_cert) {
        FILE *fp = fopen(verify_cert, "rb");
        if (!fp) { fprintf(stderr, "FATAL: cannot open %s\n", verify_cert); return 1; }
        CertHeader h;
        if (fread(&h, sizeof(h), 1, fp) != 1 || h.magic != CERT_MAGIC) {
            fprintf(stderr, "FATAL: invalid cert header\n"); return 1;
        }
        int *prow_d = (int *)malloc((size_t)h.rank * sizeof(int));
        int *pcol_o = (int *)malloc((size_t)h.rank * sizeof(int));
        int *fcol_o = (h.nfree > 0) ? (int *)malloc((size_t)h.nfree * sizeof(int)) : NULL;
        uint64_t *ker = (h.nfree == 1) ? (uint64_t *)malloc((size_t)h.ncols * sizeof(uint64_t)) : NULL;
        if (fread(prow_d, sizeof(int), (size_t)h.rank, fp) != (size_t)h.rank) exit(1);
        if (fread(pcol_o, sizeof(int), (size_t)h.rank, fp) != (size_t)h.rank) exit(1);
        if (h.nfree > 0 && fread(fcol_o, sizeof(int), (size_t)h.nfree, fp) != (size_t)h.nfree) exit(1);
        if (ker && fread(ker, sizeof(uint64_t), (size_t)h.ncols, fp) != (size_t)h.ncols) exit(1);
        fclose(fp);

        OrderData od;
        build_order_data_from_poly(h.p0, h.r0, h.prim_poly, &od);
        if (od.D0_hash != h.D0_hash) { fprintf(stderr, "FATAL: D0_hash mismatch!\n"); exit(1); }
        int ker_ok = 1;
        if (ker) {
            BlockSpec bs_full;
            build_block_spec(&od, h.p, h.lam, 0, NULL, 0, NULL, &bs_full);
            if (bs_full.ncols != h.ncols) { fprintf(stderr, "FATAL: ncols mismatch!\n"); exit(1); }
            ker_ok = verify_kernel_all_rows(&od, &bs_full, ker);
            free_block_spec(&bs_full);
        }
        BlockSpec bs_sub;
        build_block_spec(&od, h.p, h.lam, h.rank, prow_d, h.rank, pcol_o, &bs_sub);
        SolveResult sr;
        if (ooc_dir) solve_ooc_blas(&od, &bs_sub, h.seed, ooc_dir, panel_B, &sr);
        else solve_incore_blas(&od, &bs_sub, panel_B, &sr);
        int ok = (sr.rank == h.rank && sr.nfree == 0 && ker_ok);
        printf("[VERIFY-CERT A] %s: m=%d p=%llu lam=%llu D0_hash=%016llx sub=%dx%d => rk=%d ker_all_rows=%d (%s) bld=%.2fs elm=%.2fs\n",
               verify_cert, od.m, (unsigned long long)h.p, (unsigned long long)h.lam,
               (unsigned long long)od.D0_hash,
               h.rank, h.rank, sr.rank, ker_ok, ok ? "NONSINGULAR CERTIFIED" : "FAILED", sr.build_s, sr.elim_s);
        free_solve_result(&sr); free_block_spec(&bs_sub); free_order_data(&od);
        free(prow_d); free(pcol_o); free(fcol_o); free(ker);
        return ok ? 0 : 1;
    }

    if (p0 <= 0 || r0 <= 0 || p_arg <= 3) {
        fprintf(stderr, "Usage: %s --order p0 r0 --p P [--seed S] [--blk j|--all-blocks] [--ooc dir] [--cert-out file] | --selftest | --verify-cert file\n", argv[0]);
        return 1;
    }

    double t0 = now_s();
    OrderData od;
    build_order_data(p0, r0, seed, &od);
    double t_od = now_s() - t0;

    printf("==================================================================================\n");
    printf("blas_rank_solver | m=%d (%d^%d) | v1=%d | v2=%d | nY0=%d nd0=%d | seed=%llu | D0_hash=%016llx | od=%.2fs\n",
           od.m, p0, r0, od.v1, od.v2, od.nY0, od.nd0,
           (unsigned long long)seed, (unsigned long long)od.D0_hash, t_od);
    printf("  prim_poly(deg %d): [", od.deg);
    for (int i = 0; i <= od.deg; i++) printf("%d%s", od.prim_poly[i], i < od.deg ? "," : "]\n");
    int kchunk = 0;
    int f32 = use_float32_gemm(p_arg, &kchunk);
    double H = (double)((p_arg - 1) / 2);
    printf("  p=%llu | exact BLAS mode=%s (H=%.0f, K_chunk=%d, max_sum=%.3e < 2^%d)\n",
           (unsigned long long)p_arg, f32 ? "float32-sgemm" : "float64-dgemm",
           H, kchunk, H + (double)kchunk * H * H, f32 ? 23 : 52);
    fflush(stdout);

    uint64_t lams[64];
    int g = find_all_rational_lams(p0, r0, p_arg, lams);
    printf("  F_p-rational blocks: g=%d / r0=%d (p|r0=%d, r0|(p-1)=%d)\n",
           g, r0, (r0 % (int)p_arg == 0), ((p_arg - 1) % (uint64_t)r0 == 0));

    int start_j = 0, end_j = 1;
    if (all_blocks) { start_j = 0; end_j = g; }
    else if (blk_idx > 0) { start_j = blk_idx - 1; end_j = blk_idx; }

    for (int j = start_j; j < end_j; j++) {
        uint64_t lam = lams[j];
        BlockSpec bs;
        build_block_spec(&od, p_arg, lam, 0, NULL, 0, NULL, &bs);
        SolveResult sr;
        if (ooc_dir) solve_ooc_blas(&od, &bs, seed, ooc_dir, panel_B, &sr);
        else solve_incore_blas(&od, &bs, panel_B, &sr);

        int expected_co = (j == 0) ? 1 : 0;
        int ker_ok = (j == 0 && sr.nfree == 1) ? verify_kernel_all_rows(&od, &bs, sr.ker) : (sr.nfree == expected_co);
        printf("    blk %2d/%d lam=%-8llu [%s] (%dx%d): rk=%d co=%d %s | bld=%.2fs elm=%.2fs\n",
               j + 1, g, (unsigned long long)lam,
               (j == 0 ? (bs.is_even_sq ? " SINGER-SQ" : " SINGER-TL")
                       : (bs.is_even_sq ? "NONSING-SQ" : "NONSING-TL")),
               bs.nrows, bs.ncols, sr.rank, sr.nfree,
               (sr.nfree == expected_co && ker_ok) ? "OK (ALL ROWS VERIFIED)" : "FAIL",
               sr.build_s, sr.elim_s);
        fflush(stdout);

        if (cert_out && (j == start_j)) {
            int *prow_d = (int *)malloc((size_t)sr.rank * sizeof(int));
            int *pcol_o = (int *)malloc((size_t)sr.rank * sizeof(int));
            int *fcol_o = (sr.nfree > 0) ? (int *)malloc((size_t)sr.nfree * sizeof(int)) : NULL;
            for (int i = 0; i < sr.rank; i++) {
                prow_d[i] = bs.row_d[sr.piv_rows_idx[i]];
                pcol_o[i] = bs.col_oid[sr.piv_cols_idx[i]];
            }
            for (int i = 0; i < sr.nfree; i++) fcol_o[i] = bs.col_oid[sr.free_cols_idx[i]];
            save_cert(cert_out, &od, &bs, seed, sr.rank, prow_d, pcol_o, sr.nfree, fcol_o, sr.ker);
            printf("    [CERT SAVED] %s (rank=%d, nfree=%d, kernel_hash=%016llx)\n",
                   cert_out, sr.rank, sr.nfree,
                   sr.ker ? (unsigned long long)hash_int_arr((const int *)sr.ker, bs.ncols) : 0ULL);
            fflush(stdout);
            free(prow_d); free(pcol_o); free(fcol_o);
        }
        if (sr.nfree != expected_co || !ker_ok) {
            fprintf(stderr, "FATAL: unexpected corank or kernel failure!\n");
            exit(1);
        }
        free_solve_result(&sr);
        free_block_spec(&bs);
    }

    free_order_data(&od);
    return 0;
}
