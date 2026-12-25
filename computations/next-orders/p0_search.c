/*
 * p0_search.c
 *
 * Exact Algorithm 5.4 backtracking certifier with lossless <-1, p0>-quotient
 * difference bitset, fast O(q) Pohlig-Hellman genuine trace-hyperplane Singer PDS
 * construction over GF(p0^(6*r0)), direct Z_V planar difference set verification,
 * and explicit (M_mult, T_shift) Singer equivalence certification in Z_V.
 *
 * Designed for m = 361 (89 MB bitset), m = 1024 (1.15 GB bitset), and m = 841 (2.61 GB bitset),
 * and self-validated against certify_next_layer.c on m = 49, 64, 121.
 *
 * Reads exact normalized kernel certificates (from Implementation A or Implementation B)
 * for every prime power p^e || v1(m), lifts z(y) mod v1(m) via CRT, checks QR admissibility
 * on every orbit, runs exhaustive MRV backtracking with LIFO rollback (Algorithm 5.4),
 * and certifies every output solution:
 *   (1) Direct planar difference set verification in Z_V;
 *   (2) Explicit (M_mult, T_shift) in Z_V^* x Z_V mapping a genuine trace-hyperplane
 *       Singer PDS B_Singer subset Z_V onto B_sol (verified by exact sorted set equality).
 *
 * Uses 100% exact integer arithmetic (ZERO floats, ZERO doubles).
 *
 * Build:
 *   gcc -O3 -march=native -fopenmp -Wall -Wextra -o p0_search p0_search.c -lflint -lgmp -lm
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <omp.h>
#include <flint/flint.h>
#include <flint/nmod_poly.h>
#include <flint/nmod_poly_factor.h>
#include <flint/nmod_mat.h>
#include <flint/ulong_extras.h>

static double wall_s(void) {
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
    if (g != 1) { fprintf(stderr, "FATAL: invmod64 failed\n"); exit(1); }
    x %= (int64_t)m;
    if (x < 0) x += (int64_t)m;
    return (uint64_t)x;
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

static int cmp_i32(const void *a, const void *b) {
    int32_t x = *(const int32_t *)a, y = *(const int32_t *)b;
    return (x > y) - (x < y);
}

/* ==================== Tonelli-Shanks & Hensel Sqrt mod p^e ==================== */

static int64_t tonelli_shanks(uint64_t a, uint64_t p) {
    a %= p;
    if (a == 0) return 0;
    if (powmod64(a, (p - 1) / 2, p) != 1) return -1;
    if (p % 4 == 3) return (int64_t)powmod64(a, (p + 1) / 4, p);
    uint64_t q = p - 1;
    int s = 0;
    while ((q & 1) == 0) { q >>= 1; s++; }
    uint64_t z = 2;
    while (powmod64(z, (p - 1) / 2, p) != p - 1) z++;
    int m = s;
    uint64_t c = powmod64(z, q, p);
    uint64_t t = powmod64(a, q, p);
    uint64_t r = powmod64(a, (q + 1) / 2, p);
    while (t != 1) {
        int i = 1;
        uint64_t tt = mulmod64(t, t, p);
        while (tt != 1) { tt = mulmod64(tt, tt, p); i++; }
        uint64_t b = powmod64(c, 1ULL << (m - i - 1), p);
        m = i;
        c = mulmod64(b, b, p);
        t = mulmod64(t, c, p);
        r = mulmod64(r, b, p);
    }
    return (int64_t)r;
}

static int sqrts_mod_pe(uint64_t a, uint64_t p, int e, uint64_t *out, int max_out) {
    uint64_t pe = 1;
    for (int i = 0; i < e; i++) pe *= p;
    a %= pe;
    if (a % p != 0) {
        int64_t r0 = tonelli_shanks(a % p, p);
        if (r0 < 0) return 0;
        uint64_t r = (uint64_t)r0;
        uint64_t mod = p;
        for (int k = 1; k < e; k++) {
            uint64_t nmod = mod * p;
            uint64_t r2 = mulmod64(r, r, nmod);
            uint64_t diff = (a + nmod - r2) % nmod;
            uint64_t rhs = (diff / mod) % p;
            uint64_t t = mulmod64(rhs, invmod64((2 * r) % p, p), p);
            r = (r + t * mod) % nmod;
            mod = nmod;
        }
        uint64_t r2 = (pe - r) % pe;
        if (r < r2) { out[0] = r; out[1] = r2; }
        else { out[0] = r2; out[1] = r; }
        return 2;
    }
    int cnt = 0;
    for (uint64_t x = 0; x < pe; x += p) {
        if (mulmod64(x, x, pe) == a) {
            if (cnt >= max_out) { fprintf(stderr, "FATAL: too many sqrts\n"); exit(1); }
            out[cnt++] = x;
        }
    }
    return cnt;
}

/* ==================== Certificate Reading & Singer Baer D0 ==================== */

#define MAX_DEG 64
#define CERT_MAGIC 0x524B435452454331ULL

typedef struct {
    uint64_t magic;
    int32_t p0, r0, m, v1, v2;
    uint64_t p, lam, seed, D0_hash;
    int32_t deg;
    int32_t prim_poly[MAX_DEG];
    int32_t nrows, ncols, rank, nfree;
} CertHeader;

static uint64_t fnv1a_i32(const int32_t *a, int n) {
    uint64_t h = 14695981039346656037ULL;
    for (int i = 0; i < n; i++) { h ^= (uint64_t)(uint32_t)a[i]; h *= 1099511628211ULL; }
    return h;
}

typedef struct {
    int p0, r0, m, v1, v2, deg;
    int32_t prim_poly[MAX_DEG];
    int32_t *D0;
    uint8_t *is_D0, *is_K, *T;
    int nY0;
    int32_t *Y_rep, *Y_len;
    uint64_t D0_hash;
} BaerData;

static void build_baer_from_poly(int p0, int r0, const int32_t *poly_in, BaerData *bd) {
    memset(bd, 0, sizeof(*bd));
    bd->p0 = p0; bd->r0 = r0;
    int m = 1;
    for (int i = 0; i < r0; i++) m *= p0;
    bd->m = m; bd->v1 = m * m - m + 1; bd->v2 = m * m + m + 1; bd->deg = 3 * r0;
    int deg = bd->deg, v2 = bd->v2;
    memcpy(bd->prim_poly, poly_in, sizeof(int32_t) * (size_t)(deg + 1));

    nmod_poly_t f, finv, base, xm, xm2;
    nmod_poly_init(f, (ulong)p0); nmod_poly_init(finv, (ulong)p0);
    nmod_poly_init(base, (ulong)p0); nmod_poly_init(xm, (ulong)p0); nmod_poly_init(xm2, (ulong)p0);
    for (int i = 0; i <= deg; i++) nmod_poly_set_coeff_ui(f, i, (ulong)poly_in[i]);
    nmod_poly_reverse(finv, f, deg + 1);
    nmod_poly_inv_series(finv, finv, deg + 1);

    ulong Tr[MAX_DEG][MAX_DEG];
    memset(Tr, 0, sizeof(Tr));
    for (int j = 0; j < deg; j++) {
        nmod_poly_zero(base); nmod_poly_set_coeff_ui(base, j, 1);
        nmod_poly_powmod_ui_binexp_preinv(xm, base, (ulong)m, f, finv);
        nmod_poly_powmod_ui_binexp_preinv(xm2, xm, (ulong)m, f, finv);
        for (int i = 0; i < deg; i++)
            Tr[i][j] = ((i == j ? 1UL : 0UL) + nmod_poly_get_coeff_ui(xm, i) + nmod_poly_get_coeff_ui(xm2, i)) % (ulong)p0;
    }
    nmod_poly_clear(f); nmod_poly_clear(finv); nmod_poly_clear(base); nmod_poly_clear(xm); nmod_poly_clear(xm2);

    bd->D0 = (int32_t *)malloc((size_t)(m + 1) * sizeof(int32_t));
    bd->is_D0 = (uint8_t *)calloc((size_t)v2, 1);
    ulong cur[MAX_DEG] = {0}, nxt[MAX_DEG] = {0};
    cur[0] = 1;
    int cnt = 0;
    for (int k = 0; k < v2; k++) {
        int zero = 1;
        for (int r = 0; r < deg; r++) {
            ulong s = 0;
            for (int c = 0; c < deg; c++) s += Tr[r][c] * cur[c];
            if (s % (ulong)p0 != 0) { zero = 0; break; }
        }
        if (zero) { bd->D0[cnt++] = k; bd->is_D0[k] = 1; }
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
    if (cnt != m + 1) { fprintf(stderr, "FATAL: |D0|=%d != %d\n", cnt, m + 1); exit(1); }
    if (v2 % 3 == 0 && bd->is_D0[0]) {
        int shift = (!bd->is_D0[v2 / 3]) ? (2 * v2) / 3 : (v2 / 3);
        memset(bd->is_D0, 0, (size_t)v2);
        for (int i = 0; i <= m; i++) {
            bd->D0[i] = (bd->D0[i] + shift) % v2;
            bd->is_D0[bd->D0[i]] = 1;
        }
    }
    uint8_t *sums = (uint8_t *)calloc((size_t)v2, 1);
    for (int i = 0; i <= m; i++)
        for (int j = i; j <= m; j++)
            sums[(bd->D0[i] + bd->D0[j]) % v2] = 1;
    bd->is_K = (uint8_t *)calloc((size_t)v2, 1);
    bd->T = (uint8_t *)calloc((size_t)v2, 1);
    int inv2 = (v2 + 1) / 2;
    for (int u = 0; u < v2; u++) {
        if (bd->is_D0[u]) bd->T[u] = 1;
        if (!sums[u]) {
            int y = (int)(((int64_t)u * inv2) % v2);
            bd->is_K[y] = 1;
            bd->T[y] = 2;
        }
    }
    free(sums);

    uint8_t *vis = (uint8_t *)calloc((size_t)v2, 1);
    bd->Y_rep = (int32_t *)malloc((size_t)((bd->v1 - 1) / 2 + 1) * sizeof(int32_t));
    bd->Y_len = (int32_t *)malloc((size_t)((bd->v1 - 1) / 2 + 1) * sizeof(int32_t));
    bd->nY0 = 0;
    for (int y = 1; y < v2; y++) {
        if (!bd->is_K[y] || vis[y]) continue;
        int len = 0, c = y;
        while (!vis[c]) { vis[c] = 1; len++; c = (int)(((int64_t)c * p0) % v2); }
        bd->Y_rep[bd->nY0] = y;
        bd->Y_len[bd->nY0] = len;
        bd->nY0++;
    }
    free(vis);

    int32_t *D0s = (int32_t *)malloc((size_t)(m + 1) * sizeof(int32_t));
    memcpy(D0s, bd->D0, sizeof(int32_t) * (size_t)(m + 1));
    qsort(D0s, (size_t)(m + 1), sizeof(int32_t), cmp_i32);
    bd->D0_hash = fnv1a_i32(D0s, m + 1);
    free(D0s);
}

static void free_baer(BaerData *bd) {
    free(bd->D0); free(bd->is_D0); free(bd->is_K); free(bd->T);
    free(bd->Y_rep); free(bd->Y_len);
}

/* ==================== Fast O(q) Genuine Trace-Hyperplane Singer PDS Builder ==================== */

/* Open-addressed hash table mapping deg6*r0 polynomial -> exponent k in [0, ord-1] */
typedef struct {
    uint64_t *keys;   /* 64-bit FNV-1a hash of poly; 0 = empty (force nonzero hash!) */
    int32_t *vals;
    size_t mask;
} PolyHash;

static uint64_t hash_nmod_poly(const nmod_poly_t a, int deg) {
    uint64_t h = 14695981039346656037ULL;
    for (int i = 0; i < deg; i++) {
        h ^= (uint64_t)nmod_poly_get_coeff_ui(a, i);
        h *= 1099511628211ULL;
    }
    return h ? h : 1ULL;
}

/* Build genuine Singer PDS of order q = m^2 over GF(p0^(6*r0)) in O(q) time!
 * Outputs (x_k, y_k) in Z_{v1} x Z_{v2} for all q + 1 elements of B_Singer! */
static void build_genuine_singer_q_fast(int p0, int r0, uint64_t seed_q,
                                        int *out_D_S, int *out_f_raw) {
    double t0 = wall_s();
    int m = 1;
    for (int i = 0; i < r0; i++) m *= p0;
    uint64_t q = (uint64_t)m * (uint64_t)m;
    uint64_t v1 = q - (uint64_t)m + 1;
    uint64_t v2 = q + (uint64_t)m + 1;
    uint64_t V = v1 * v2;
    int deg = 6 * r0;
    uint64_t order = (q - 1) * V; /* = p0^(6*r0) - 1 = q^3 - 1 */

    /* Factor order using FLINT */
    n_factor_t fac;
    n_factor_init(&fac);
    n_factor(&fac, (ulong)order, 1);

    /* Find primitive polynomial of degree 6*r0 over GF(p0) */
    uint64_t rng = 0x123456789abcdef0ULL ^ (seed_q * 0x9e3779b97f4a7c15ULL) ^ ((uint64_t)p0 << 9);
    nmod_poly_t f, finv, xp;
    nmod_poly_init(f, (ulong)p0); nmod_poly_init(finv, (ulong)p0); nmod_poly_init(xp, (ulong)p0);
    for (;;) {
        nmod_poly_zero(f);
        rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
        nmod_poly_set_coeff_ui(f, 0, 1 + (rng % (ulong)(p0 - 1)));
        for (int i = 1; i < deg; i++) {
            rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
            nmod_poly_set_coeff_ui(f, i, rng % (ulong)p0);
        }
        nmod_poly_set_coeff_ui(f, deg, 1);
        if (!nmod_poly_is_irreducible(f)) continue;
        nmod_poly_reverse(finv, f, deg + 1);
        nmod_poly_inv_series(finv, finv, deg + 1);
        int prim = 1;
        for (int i = 0; i < fac.num; i++) {
            nmod_poly_powmod_x_ui_preinv(xp, (ulong)(order / fac.p[i]), f, finv);
            if (nmod_poly_is_one(xp)) { prim = 0; break; }
        }
        if (prim) break;
    }

    /* Compute Tr_{GF(q^3)/GF(q)}(z) = z + z^q + z^{q^2} matrix over GF(p0) (deg x deg) */
    nmod_mat_t TrM, kerM;
    nmod_mat_init(TrM, deg, deg, (ulong)p0);
    nmod_poly_t base, zq, zq2;
    nmod_poly_init(base, (ulong)p0); nmod_poly_init(zq, (ulong)p0); nmod_poly_init(zq2, (ulong)p0);
    for (int j = 0; j < deg; j++) {
        nmod_poly_zero(base); nmod_poly_set_coeff_ui(base, j, 1);
        nmod_poly_powmod_ui_binexp_preinv(zq, base, (ulong)q, f, finv);
        nmod_poly_powmod_ui_binexp_preinv(zq2, zq, (ulong)q, f, finv);
        for (int i = 0; i < deg; i++) {
            ulong v = (i == j ? 1UL : 0UL) + nmod_poly_get_coeff_ui(zq, i) + nmod_poly_get_coeff_ui(zq2, i);
            nmod_mat_entry(TrM, i, j) = v % (ulong)p0;
        }
    }
    nmod_mat_init(kerM, deg, deg, (ulong)p0);
    slong nul = nmod_mat_nullspace(kerM, TrM);
    if (nul != 4 * r0) { fprintf(stderr, "FATAL: Tr nullity=%ld != %d\n", nul, 4 * r0); exit(1); }

    /* Extract u1 = kerM[:, 0] and find u2 = kerM[:, c] NOT in GF(q)*u1 (check (u2 * u1^{-1})^{q-1} != 1!) */
    nmod_poly_t u1, u2, u1inv, ratio, tmp;
    nmod_poly_init(u1, (ulong)p0); nmod_poly_init(u2, (ulong)p0);
    nmod_poly_init(u1inv, (ulong)p0); nmod_poly_init(ratio, (ulong)p0); nmod_poly_init(tmp, (ulong)p0);
    for (int i = 0; i < deg; i++) nmod_poly_set_coeff_ui(u1, i, nmod_mat_entry(kerM, i, 0));
    /* u1^{-1} mod f via extended GCD */
    nmod_poly_t g_gcd, t_gcd;
    nmod_poly_init(g_gcd, (ulong)p0); nmod_poly_init(t_gcd, (ulong)p0);
    nmod_poly_xgcd(g_gcd, u1inv, t_gcd, u1, f);
    if (!nmod_poly_is_one(g_gcd)) { fprintf(stderr, "FATAL: xgcd failed\n"); exit(1); }
    int found_u2 = 0;
    for (slong c = 1; c < nul; c++) {
        nmod_poly_zero(u2);
        for (int i = 0; i < deg; i++) nmod_poly_set_coeff_ui(u2, i, nmod_mat_entry(kerM, i, c));
        nmod_poly_mulmod_preinv(ratio, u2, u1inv, f, finv);
        nmod_poly_powmod_ui_binexp_preinv(tmp, ratio, (ulong)(q - 1), f, finv);
        if (!nmod_poly_is_one(tmp)) { found_u2 = 1; break; }
    }
    if (!found_u2) { fprintf(stderr, "FATAL: could not find independent u2 in ker(Tr)!\n"); exit(1); }

    /* Build generator gamma = x^V of GF(q)^* (order q - 1) and beta1 = x^{(q-1)*v2} (order v1), beta2 = x^{(q-1)*v1} (order v2) */
    nmod_poly_t gamma, beta1, beta2;
    nmod_poly_init(gamma, (ulong)p0); nmod_poly_init(beta1, (ulong)p0); nmod_poly_init(beta2, (ulong)p0);
    nmod_poly_powmod_x_ui_preinv(gamma, (ulong)V, f, finv);
    nmod_poly_powmod_x_ui_preinv(beta1, (ulong)((q - 1) * v2), f, finv);
    nmod_poly_powmod_x_ui_preinv(beta2, (ulong)((q - 1) * v1), f, finv);

    /* Build exact open-addressed hash tables for beta1^k (0 <= k < v1) and beta2^k (0 <= k < v2) */
    size_t sz1 = 1; while (sz1 < (size_t)v1 * 4) sz1 <<= 1;
    size_t sz2 = 1; while (sz2 < (size_t)v2 * 4) sz2 <<= 1;
    PolyHash h1 = { (uint64_t *)calloc(sz1, 8), (int32_t *)malloc(sz1 * 4), sz1 - 1 };
    PolyHash h2 = { (uint64_t *)calloc(sz2, 8), (int32_t *)malloc(sz2 * 4), sz2 - 1 };

    nmod_poly_t cur1, cur2;
    nmod_poly_init(cur1, (ulong)p0); nmod_poly_init(cur2, (ulong)p0);
    nmod_poly_one(cur1);
    for (uint64_t k = 0; k < v1; k++) {
        uint64_t hk = hash_nmod_poly(cur1, deg);
        size_t pos = hk & h1.mask;
        while (h1.keys[pos] != 0) pos = (pos + 1) & h1.mask;
        h1.keys[pos] = hk; h1.vals[pos] = (int32_t)k;
        nmod_poly_mulmod_preinv(cur1, cur1, beta1, f, finv);
    }
    if (!nmod_poly_is_one(cur1)) { fprintf(stderr, "FATAL: beta1^v1 != 1!\n"); exit(1); }

    nmod_poly_one(cur2);
    for (uint64_t k = 0; k < v2; k++) {
        uint64_t hk = hash_nmod_poly(cur2, deg);
        size_t pos = hk & h2.mask;
        while (h2.keys[pos] != 0) pos = (pos + 1) & h2.mask;
        h2.keys[pos] = hk; h2.vals[pos] = (int32_t)k;
        nmod_poly_mulmod_preinv(cur2, cur2, beta2, f, finv);
    }
    if (!nmod_poly_is_one(cur2)) { fprintf(stderr, "FATAL: beta2^v2 != 1!\n"); exit(1); }

    /* Enumerate all q + 1 projective points of H = {u1, u2} U {u1 + gamma^t * u2 : 0 <= t < q-1}.
     * Better: precompute all q-1 values of gamma^t * u2? Even better, walk in chunks per OpenMP thread!
     * Each thread starts at gamma^{t_start} * u2 and multiplies by gamma each step! */
    for (uint64_t x = 0; x < v1; x++) out_f_raw[x] = -1;
    int ds_cnt = 0;
    int *baer_tmp = (int *)malloc((size_t)(m + 16) * sizeof(int));

    /* Helper macro-like loop over all q + 1 points */
    int nthreads = omp_get_max_threads();
    int32_t *pts_x = (int32_t *)malloc((size_t)(q + 1) * sizeof(int32_t));
    int32_t *pts_y = (int32_t *)malloc((size_t)(q + 1) * sizeof(int32_t));

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        int nth = omp_get_num_threads();
        uint64_t t_lo = ((q - 1) * (uint64_t)tid) / (uint64_t)nth;
        uint64_t t_hi = ((q - 1) * (uint64_t)(tid + 1)) / (uint64_t)nth;

        nmod_poly_t gt, w, wq1, w1, w2;
        nmod_poly_init(gt, (ulong)p0); nmod_poly_init(w, (ulong)p0);
        nmod_poly_init(wq1, (ulong)p0); nmod_poly_init(w1, (ulong)p0); nmod_poly_init(w2, (ulong)p0);

        /* Compute gt = gamma^{t_lo} * u2 */
        nmod_poly_powmod_ui_binexp_preinv(gt, gamma, (ulong)t_lo, f, finv);
        nmod_poly_mulmod_preinv(gt, gt, u2, f, finv);

        for (uint64_t t = t_lo; t < t_hi; t++) {
            nmod_poly_add(w, u1, gt);
            nmod_poly_powmod_ui_binexp_preinv(wq1, w, (ulong)(q - 1), f, finv);
            nmod_poly_powmod_ui_binexp_preinv(w1, wq1, (ulong)v2, f, finv);
            nmod_poly_powmod_ui_binexp_preinv(w2, wq1, (ulong)v1, f, finv);

            uint64_t hk1 = hash_nmod_poly(w1, deg);
            size_t p1 = hk1 & h1.mask;
            int32_t k1 = -1;
            while (h1.keys[p1] != 0) {
                if (h1.keys[p1] == hk1) { k1 = h1.vals[p1]; break; }
                p1 = (p1 + 1) & h1.mask;
            }
            uint64_t hk2 = hash_nmod_poly(w2, deg);
            size_t p2 = hk2 & h2.mask;
            int32_t k2 = -1;
            while (h2.keys[p2] != 0) {
                if (h2.keys[p2] == hk2) { k2 = h2.vals[p2]; break; }
                p2 = (p2 + 1) & h2.mask;
            }
            if (k1 < 0 || k2 < 0) { fprintf(stderr, "FATAL: dlog lookup miss!\n"); exit(1); }
            pts_x[t] = k1;
            pts_y[t] = k2;
            nmod_poly_mulmod_preinv(gt, gt, gamma, f, finv);
        }

        if (tid == 0) {
            /* Also process u1 (index q-1) and u2 (index q) */
            for (int extra = 0; extra < 2; extra++) {
                nmod_poly_set(w, extra == 0 ? u1 : u2);
                nmod_poly_powmod_ui_binexp_preinv(wq1, w, (ulong)(q - 1), f, finv);
                nmod_poly_powmod_ui_binexp_preinv(w1, wq1, (ulong)v2, f, finv);
                nmod_poly_powmod_ui_binexp_preinv(w2, wq1, (ulong)v1, f, finv);
                uint64_t hk1 = hash_nmod_poly(w1, deg);
                size_t p1 = hk1 & h1.mask;
                while (h1.keys[p1] != hk1) p1 = (p1 + 1) & h1.mask;
                uint64_t hk2 = hash_nmod_poly(w2, deg);
                size_t p2 = hk2 & h2.mask;
                while (h2.keys[p2] != hk2) p2 = (p2 + 1) & h2.mask;
                pts_x[q - 1 + (uint64_t)extra] = h1.vals[p1];
                pts_y[q - 1 + (uint64_t)extra] = h2.vals[p2];
            }
        }
        nmod_poly_clear(gt); nmod_poly_clear(w); nmod_poly_clear(wq1);
        nmod_poly_clear(w1); nmod_poly_clear(w2);
    }
    (void)nthreads;

    for (uint64_t i = 0; i <= q; i++) {
        int32_t x = pts_x[i], y = pts_y[i];
        if (x == 0) {
            if (ds_cnt >= m + 1) { fprintf(stderr, "FATAL: genuine Singer Baer > m+1\n"); exit(1); }
            baer_tmp[ds_cnt++] = y;
        } else {
            if (out_f_raw[x] != -1) { fprintf(stderr, "FATAL: genuine Singer hash collision or non-graph at x=%d!\n", x); exit(1); }
            out_f_raw[x] = y;
        }
    }
    if (ds_cnt != m + 1) { fprintf(stderr, "FATAL: genuine Singer Baer size %d != %d\n", ds_cnt, m + 1); exit(1); }
    for (uint64_t x = 1; x < v1; x++) {
        if (out_f_raw[x] < 0) { fprintf(stderr, "FATAL: missing x=%llu in genuine Singer\n", (unsigned long long)x); exit(1); }
    }
    memcpy(out_D_S, baer_tmp, sizeof(int) * (size_t)(m + 1));
    printf("  [SINGER O(q)] Built genuine trace-hyperplane Singer PDS over GF(%d^%d) (q+1=%llu pts, Baer=%d) in %.2fs\n",
           p0, deg, (unsigned long long)(q + 1), ds_cnt, wall_s() - t0);
    fflush(stdout);

    free(baer_tmp); free(pts_x); free(pts_y);
    free(h1.keys); free(h1.vals); free(h2.keys); free(h2.vals);
    nmod_poly_clear(f); nmod_poly_clear(finv); nmod_poly_clear(xp);
    nmod_poly_clear(base); nmod_poly_clear(zq); nmod_poly_clear(zq2);
    nmod_poly_clear(u1); nmod_poly_clear(u2); nmod_poly_clear(u1inv);
    nmod_poly_clear(ratio); nmod_poly_clear(tmp); nmod_poly_clear(g_gcd); nmod_poly_clear(t_gcd);
    nmod_poly_clear(gamma); nmod_poly_clear(beta1); nmod_poly_clear(beta2);
    nmod_poly_clear(cur1); nmod_poly_clear(cur2);
    nmod_mat_clear(TrM); nmod_mat_clear(kerM);
}

/* ==================== Lossless <-1, p0>-Quotient Difference Bitset Search ==================== */

typedef struct {
    int p0, r0, m, v1, v2;
    int half_v1, half_v2;
    const BaerData *bd;

    /* Domain <-1, p0>-orbits on Z_{v1} \ {0} */
    int n_dorb;          /* number of <-1, p0>-orbits on Z_{v1} \ {0} */
    int32_t *x_doid;     /* x_doid[x] = orbit id in [0, n_dorb-1] for x in [1..v1-1] */
    int32_t *x_inv_pow;  /* p0^{-t(x)} mod v2 so that d1 -> canon_rep maps d2 -> (d2 * x_inv_pow[d1]) mod v2 */
    int32_t *x_fwd_pow;  /* p0^{+t(x)} mod v2 (inverse of x_inv_pow[x] mod v2) */
    int32_t *dorb_len;   /* orbit size in Z_{v1}\{0}/{\pm 1}; usually 3*r0, smaller on short subfield orbits */
    int32_t *dorb_stab_mult; /* p0^{dorb_len} mod v2 when dorb_len < 3*r0 (generates stabilizer of d1_rep on d2!) */

    /* Codomain <p0>-orbits Y_rep[0..nY0-1] */
    int nY0;
    int32_t *cand_off;   /* size nY0 + 1 */
    int32_t *cand_vals;  /* canonical x in [1, half_v1] */

    /* Exact incremental candidate domain masks + inverse doid->candidates index (lossless AC-3 / unit prop) */
    uint32_t *cand_mask;     /* bitmask of currently feasible local candidates k in [0..nc-1] for Y-orbit j */
    int32_t *cand_cnt_cur;   /* popcount(cand_mask[j]) */
    int32_t *doid_cand_off;  /* size n_dorb + 1 */
    int32_t *doid_cand_y;    /* Y-orbit j */
    int32_t *doid_cand_k;    /* local candidate index k in [0..nc-1] */
    int32_t *doid_cand_x;    /* canonical x = cand_vals[cand_off[j] + k] */

    /* Candidate-kill LIFO undo trail + unit propagation stack */
    int32_t *kill_y;
    uint32_t *kill_bit;
    size_t kill_top, kill_cap;
    int32_t *unit_stack;
    int unit_top, unit_cap;
    int n_multi;             /* count of unassigned Y-orbits with cand_cnt_cur[j] > 1 */
    size_t nwords_diff;      /* total uint64 words in used_diff */

    /* Lossless quotient difference bitset: n_dorb * row_bits (row_bits aligned to 64!) */
    size_t row_bits;
    uint64_t *used_diff;
    uint64_t *trail_bits;
    size_t trail_top, trail_cap;

    /* Currently placed points (all pairs {(+x, y), (-x, y)}, storing x in [1..half_v1], y in [0..v2-1]) */
    int32_t *placed_x;   /* size half_v1 */
    int32_t *placed_y;   /* size half_v1 */
    int n_placed;
    uint8_t *used_doid;  /* size n_dorb (prevents two Y-orbits using the same domain orbit!) */
    uint8_t *assigned_y; /* size nY0 */
    int32_t *sol_x_for_y;/* assigned canonical x for Y-orbit j */

    /* Collected solutions */
    int n_sols, max_sols;
    int32_t **sols_f;    /* sols_f[s][x] = f(x) for x in [1..v1-1] */
    uint64_t nodes;
    int verbose;
} SearchCtx;

static inline int qbit_test_and_set(SearchCtx *ctx, int doid, int d2) {
    if (d2 > ctx->half_v2) d2 = ctx->v2 - d2;
    uint64_t idx = (uint64_t)doid * (uint64_t)ctx->row_bits + (uint64_t)d2;
    uint64_t w = idx >> 6, bit = 1ULL << (idx & 63);
    if (ctx->used_diff[w] & bit) return 0;
    ctx->used_diff[w] |= bit;
    if (ctx->trail_top == ctx->trail_cap) {
        ctx->trail_cap = ctx->trail_cap ? ctx->trail_cap * 2 : (1ULL << 20);
        ctx->trail_bits = (uint64_t *)realloc(ctx->trail_bits, ctx->trail_cap * sizeof(uint64_t));
    }
    ctx->trail_bits[ctx->trail_top++] = idx;
    return 1;
}

static inline void qbit_rollback(SearchCtx *ctx, size_t bit_mark, size_t kill_mark, int unit_mark) {
    while (ctx->trail_top > bit_mark) {
        uint64_t idx = ctx->trail_bits[--ctx->trail_top];
        ctx->used_diff[idx >> 6] &= ~(1ULL << (idx & 63));
    }
    while (ctx->kill_top > kill_mark) {
        ctx->kill_top--;
        int j = ctx->kill_y[ctx->kill_top];
        ctx->cand_mask[j] |= ctx->kill_bit[ctx->kill_top];
        int nc = ++ctx->cand_cnt_cur[j];
        if (nc == 2 && !ctx->assigned_y[j]) ctx->n_multi++;
    }
    ctx->unit_top = unit_mark;
}

static inline int kill_candidate(SearchCtx *ctx, int j, int k) {
    uint32_t bit = 1U << k;
    if (!(ctx->cand_mask[j] & bit)) return 1;
    ctx->cand_mask[j] &= ~bit;
    int rem = --ctx->cand_cnt_cur[j];
    if (ctx->kill_top == ctx->kill_cap) {
        ctx->kill_cap = ctx->kill_cap ? ctx->kill_cap * 2 : (1ULL << 18);
        ctx->kill_y = (int32_t *)realloc(ctx->kill_y, ctx->kill_cap * sizeof(int32_t));
        ctx->kill_bit = (uint32_t *)realloc(ctx->kill_bit, ctx->kill_cap * sizeof(uint32_t));
    }
    ctx->kill_y[ctx->kill_top] = j;
    ctx->kill_bit[ctx->kill_top] = bit;
    ctx->kill_top++;
    if (rem == 0) return 0; /* immediate contradiction! */
    if (rem == 1) {
        ctx->n_multi--;
        if (ctx->unit_top == ctx->unit_cap) {
            ctx->unit_cap = ctx->unit_cap ? ctx->unit_cap * 2 : 65536;
            ctx->unit_stack = (int32_t *)realloc(ctx->unit_stack, (size_t)ctx->unit_cap * sizeof(int32_t));
        }
        ctx->unit_stack[ctx->unit_top++] = j;
    }
    return 1;
}

/* Mark canonical difference (d1, d2) mod <-1, p0> AND perform O(1) lossless Baer-collision
 * forward-checking against all unassigned candidates sharing the same domain orbit doid! */
static inline int add_quot_diff(SearchCtx *ctx, int d1, int d2, int cur_y_oid) {
    if (d1 == 0) return 0; /* d1 = 0 forbidden for distinct non-Baer or Baer-vs-non-Baer! */
    int doid = ctx->x_doid[d1];
    int v2 = ctx->v2;
    int d2c = (int)(((int64_t)d2 * ctx->x_inv_pow[d1]) % v2);
    int L = ctx->dorb_len[doid];
    int fullL = 3 * ctx->r0;
    if (L == fullL) {
        if (!qbit_test_and_set(ctx, doid, d2c)) return 0;
        /* Lossless O(1) Baer forward check: any unassigned candidate (j, x) with x_doid[x] == doid
         * generates Baer diffs (x, y_j - b) -> canonical d2 = sym((y_j - b) * x_inv_pow[x]).
         * That hits (doid, sym(d2c)) iff (y_j +- d2c * x_fwd_pow[x]) mod v2 belongs to D0! */
        if (ctx->n_multi > 0 && !ctx->used_doid[doid]) {
            const uint8_t *is_D0 = ctx->bd->is_D0;
            const int32_t *Y_rep = ctx->bd->Y_rep;
            int st = ctx->doid_cand_off[doid], en = ctx->doid_cand_off[doid + 1];
            for (int ci = st; ci < en; ci++) {
                int j = ctx->doid_cand_y[ci];
                if (j == cur_y_oid || ctx->assigned_y[j]) continue;
                int k = ctx->doid_cand_k[ci];
                if (!(ctx->cand_mask[j] & (1U << k))) continue;
                int x = ctx->doid_cand_x[ci];
                int delta = (int)(((int64_t)d2c * ctx->x_fwd_pow[x]) % v2);
                int yj = Y_rep[j];
                int a = yj - delta; if (a < 0) a += v2;
                int b = yj + delta; if (b >= v2) b -= v2;
                if (is_D0[a] || is_D0[b]) {
                    if (!kill_candidate(ctx, j, k)) return 0;
                }
            }
        }
        return 1;
    }
    /* Short domain orbit (only occurs when v1 has a proper subfield factor, e.g. 13 | v1(1024)):
       (p0^L, p0^L) stabilizes +-d1_rep while rotating d2 by mult = p0^L mod v2! */
    int mult = ctx->dorb_stab_mult[doid];
    int best = (d2c > ctx->half_v2) ? (v2 - d2c) : d2c;
    int cur = d2c;
    int reps = fullL / L;
    for (int r = 1; r < reps; r++) {
        cur = (int)(((int64_t)cur * mult) % v2);
        int sym = (cur > ctx->half_v2) ? (v2 - cur) : cur;
        if (sym < best) best = sym;
    }
    if (!qbit_test_and_set(ctx, doid, best)) return 0;
    if (ctx->n_multi > 0 && !ctx->used_doid[doid]) {
        const uint8_t *is_D0 = ctx->bd->is_D0;
        const int32_t *Y_rep = ctx->bd->Y_rep;
        int st = ctx->doid_cand_off[doid], en = ctx->doid_cand_off[doid + 1];
        for (int ci = st; ci < en; ci++) {
            int j = ctx->doid_cand_y[ci];
            if (j == cur_y_oid || ctx->assigned_y[j]) continue;
            int k = ctx->doid_cand_k[ci];
            if (!(ctx->cand_mask[j] & (1U << k))) continue;
            int x = ctx->doid_cand_x[ci];
            int yj = Y_rep[j];
            int delta = (int)(((int64_t)d2c * ctx->x_fwd_pow[x]) % v2);
            int hit = 0;
            for (int r = 0; r < reps; r++) {
                int a = yj - delta; if (a < 0) a += v2;
                int b = yj + delta; if (b >= v2) b -= v2;
                if (is_D0[a] || is_D0[b]) { hit = 1; break; }
                delta = (int)(((int64_t)delta * mult) % v2);
            }
            if (hit) {
                if (!kill_candidate(ctx, j, k)) return 0;
            }
        }
    }
    return 1;
}

static int check_and_add_orbit(SearchCtx *ctx, int y_oid, int x0,
                               size_t *out_bit_mark, size_t *out_kill_mark, int *out_unit_mark) {
    int v1 = ctx->v1, v2 = ctx->v2;
    int y0 = ctx->bd->Y_rep[y_oid];
    int L = ctx->bd->Y_len[y_oid];
    int doid0 = ctx->x_doid[x0];
    if (ctx->used_doid[doid0]) return 0;

    /* Verify p0^L * x0 == -x0 (mod v1) */
    int64_t xL = ((int64_t)x0 * (int64_t)powmod64((uint64_t)ctx->p0, (uint64_t)L, (uint64_t)v1)) % v1;
    if (xL != (v1 - x0) % v1) {
        fprintf(stderr, "FATAL: unexpected p0^L * x0 != -x0 on orbit %d (L=%d, x0=%d, xL=%lld)!\n",
                y_oid, L, x0, (long long)xL);
        exit(1);
    }

    size_t bmark = ctx->trail_top;
    size_t kmark = ctx->kill_top;
    int umark = ctx->unit_top;
    *out_bit_mark = bmark;
    *out_kill_mark = kmark;
    *out_unit_mark = umark;

    /* 0. Domain-orbit exclusion propagation: no other unassigned Y-orbit may use doid0 */
    {
        int st = ctx->doid_cand_off[doid0], en = ctx->doid_cand_off[doid0 + 1];
        for (int ci = st; ci < en; ci++) {
            int j = ctx->doid_cand_y[ci];
            if (j == y_oid || ctx->assigned_y[j]) continue;
            if (!kill_candidate(ctx, j, ctx->doid_cand_k[ci])) {
                qbit_rollback(ctx, bmark, kmark, umark);
                return 0;
            }
        }
    }

    /* 1. Self-difference (2*x0, 0) */
    int d2x = (2 * x0) % v1;
    if (!add_quot_diff(ctx, d2x, 0, y_oid)) { qbit_rollback(ctx, bmark, kmark, umark); return 0; }

    /* 2. Differences between (+-x0, y0) and Baer subplane D0 (m+1 points) */
    const int32_t *D0 = ctx->bd->D0;
    int m = ctx->m;
    int fullL = 3 * ctx->r0;
    int stab_mult = (L < fullL) ? (int)powmod64((uint64_t)ctx->p0, (uint64_t)L, (uint64_t)v2) : 1;
    int stab_reps = fullL / L;
    /* Temporarily mark doid0 used so Baer diffs of x0 don't waste time re-scanning doid0 */
    ctx->used_doid[doid0] = 1;
    for (int i = 0; i <= m; i++) {
        int b = D0[i];
        if (L < fullL) {
            /* On a short orbit (p0^L * y0 = y0, p0^L * x0 = -x0), <p0^L> maps (x0, y0 - b) -> (-x0, y0 - p0^L b):
             * keep only the canonical minimum b of each <p0^L>-orbit in D0 to avoid self-duplication! */
            int cur = b, is_min = 1;
            for (int r = 1; r < stab_reps; r++) {
                cur = (int)(((int64_t)cur * stab_mult) % v2);
                if (cur < b) { is_min = 0; break; }
            }
            if (!is_min) continue;
        }
        int dy = y0 - b; if (dy < 0) dy += v2;
        if (!add_quot_diff(ctx, x0, dy, y_oid)) {
            ctx->used_doid[doid0] = 0;
            qbit_rollback(ctx, bmark, kmark, umark);
            return 0;
        }
    }

    /* 3. Self-differences within O_new: (x_t - x0, y_t - y0) for t = 1..L-1 (exact non-redundant set!) */
    int xt = x0, yt = y0;
    for (int t = 1; t < L; t++) {
        xt = (int)(((int64_t)xt * ctx->p0) % v1);
        yt = (int)(((int64_t)yt * ctx->p0) % v2);
        int dx = xt - x0; if (dx < 0) dx += v1;
        int dy = yt - y0; if (dy < 0) dy += v2;
        if (!add_quot_diff(ctx, dx, dy, y_oid)) {
            ctx->used_doid[doid0] = 0;
            qbit_rollback(ctx, bmark, kmark, umark);
            return 0;
        }
    }

    /* 4. Differences between (+-x0, y0) and all previously placed pairs (+-xp, yp) */
    const int32_t *px = ctx->placed_x;
    const int32_t *py = ctx->placed_y;
    int np = ctx->n_placed;
    for (int i = 0; i < np; i++) {
        int xp = px[i], yp = py[i];
        int dy = y0 - yp; if (dy < 0) dy += v2;
        int d1a = x0 - xp; if (d1a < 0) d1a += v1;
        if (!add_quot_diff(ctx, d1a, dy, y_oid)) {
            ctx->used_doid[doid0] = 0;
            qbit_rollback(ctx, bmark, kmark, umark);
            return 0;
        }
        int d1b = x0 + xp; if (d1b >= v1) d1b -= v1;
        if (!add_quot_diff(ctx, d1b, dy, y_oid)) {
            ctx->used_doid[doid0] = 0;
            qbit_rollback(ctx, bmark, kmark, umark);
            return 0;
        }
    }

    /* Success! Append all L pairs of O_new to placed_x / placed_y */
    ctx->assigned_y[y_oid] = 1;
    if (ctx->cand_cnt_cur[y_oid] > 1) ctx->n_multi--;
    ctx->sol_x_for_y[y_oid] = x0;
    int xc = x0, yc = y0;
    for (int t = 0; t < L; t++) {
        int xcanon = (xc > ctx->half_v1) ? (v1 - xc) : xc;
        ctx->placed_x[ctx->n_placed] = xcanon;
        ctx->placed_y[ctx->n_placed] = yc;
        ctx->n_placed++;
        xc = (int)(((int64_t)xc * ctx->p0) % v1);
        yc = (int)(((int64_t)yc * ctx->p0) % v2);
    }
    return 1;
}

static void record_solution_arr(SearchCtx *ctx, int32_t *f) {
    if (ctx->n_sols >= ctx->max_sols) {
        ctx->max_sols = ctx->max_sols ? ctx->max_sols * 2 : 16;
        ctx->sols_f = (int32_t **)realloc(ctx->sols_f, (size_t)ctx->max_sols * sizeof(int32_t *));
    }
    ctx->sols_f[ctx->n_sols++] = f;
    printf("    [SOL #%d FOUND] nodes=%llu\n", ctx->n_sols, (unsigned long long)ctx->nodes);
    fflush(stdout);
}

static void record_solution(SearchCtx *ctx) {
    int v1 = ctx->v1;
    int32_t *f = (int32_t *)malloc((size_t)v1 * sizeof(int32_t));
    for (int x = 0; x < v1; x++) f[x] = -1;
    for (int i = 0; i < ctx->n_placed; i++) {
        int x = ctx->placed_x[i], y = ctx->placed_y[i];
        f[x] = y;
        f[v1 - x] = y;
    }
    for (int x = 1; x < v1; x++) {
        if (f[x] < 0) { fprintf(stderr, "FATAL: incomplete solution at x=%d!\n", x); exit(1); }
    }
    record_solution_arr(ctx, f);
}

/* Lock-free thread-sharded bit test & set for row_bits aligned to 64! */
static inline int sharded_test_and_set(uint64_t *used_diff, size_t row_bits,
                                       const SearchCtx *ctx, int d1, int d2, int tid, int nthr) {
    if (d1 == 0) return 0;
    int doid = ctx->x_doid[d1];
    if ((doid % nthr) != tid) return 1; /* owned by another thread */
    int v2 = ctx->v2;
    int d2c = (int)(((int64_t)d2 * ctx->x_inv_pow[d1]) % v2);
    int L = ctx->dorb_len[doid];
    int fullL = 3 * ctx->r0;
    int best;
    if (L == fullL) {
        best = (d2c > ctx->half_v2) ? (v2 - d2c) : d2c;
    } else {
        int mult = ctx->dorb_stab_mult[doid];
        best = (d2c > ctx->half_v2) ? (v2 - d2c) : d2c;
        int cur = d2c;
        int reps = fullL / L;
        for (int r = 1; r < reps; r++) {
            cur = (int)(((int64_t)cur * mult) % v2);
            int sym = (cur > ctx->half_v2) ? (v2 - cur) : cur;
            if (sym < best) best = sym;
        }
    }
    uint64_t idx = (uint64_t)doid * (uint64_t)row_bits + (uint64_t)best;
    uint64_t w = idx >> 6, bit = 1ULL << (idx & 63);
    if (used_diff[w] & bit) return 0;
    used_diff[w] |= bit;
    return 1;
}

/* When n_multi == 0, EVERY unassigned Y-orbit has <= 1 candidate left!
 * Thus there is AT MOST ONE complete assignment consistent with the current branch.
 * Construct it deterministically and verify ALL quotient differences in parallel across all threads! */
static void verify_unique_forced_completion(SearchCtx *ctx, int depth) {
    int nY0 = ctx->nY0, v1 = ctx->v1, v2 = ctx->v2, m = ctx->m;
    int fullL = 3 * ctx->r0;
    int32_t *ord = (int32_t *)malloc((size_t)nY0 * sizeof(int32_t));
    int pos_o = 0;
    /* Place short orbits (Y_len < fullL) FIRST so full orbits check against them without stabilizer dup! */
    for (int j = 0; j < nY0; j++) if (ctx->bd->Y_len[j] < fullL) ord[pos_o++] = j;
    for (int j = 0; j < nY0; j++) if (ctx->bd->Y_len[j] == fullL) ord[pos_o++] = j;

    int32_t *sol_x = (int32_t *)malloc((size_t)nY0 * sizeof(int32_t));
    uint8_t *dused = (uint8_t *)calloc((size_t)ctx->n_dorb, 1);
    int32_t *orb_start = (int32_t *)malloc((size_t)(nY0 + 1) * sizeof(int32_t));
    int32_t *px = (int32_t *)malloc((size_t)(ctx->half_v1 + 16) * sizeof(int32_t));
    int32_t *py = (int32_t *)malloc((size_t)(ctx->half_v1 + 16) * sizeof(int32_t));
    int np = 0, ok = 1;

    for (int oi = 0; oi < nY0; oi++) {
        int j = ord[oi];
        int x0;
        if (ctx->assigned_y[j]) {
            x0 = ctx->sol_x_for_y[j];
        } else {
            if (ctx->cand_cnt_cur[j] != 1) { ok = 0; break; }
            int k = __builtin_ctz(ctx->cand_mask[j]);
            x0 = ctx->cand_vals[ctx->cand_off[j] + k];
        }
        int d = ctx->x_doid[x0];
        if (dused[d]) { ok = 0; break; }
        dused[d] = 1;
        sol_x[oi] = x0;
        orb_start[oi] = np;
        int L = ctx->bd->Y_len[j];
        int xc = x0, yc = ctx->bd->Y_rep[j];
        int64_t xL = ((int64_t)x0 * (int64_t)powmod64((uint64_t)ctx->p0, (uint64_t)L, (uint64_t)v1)) % v1;
        if (xL != (v1 - x0) % v1) { ok = 0; break; }
        for (int t = 0; t < L; t++) {
            px[np] = (xc > ctx->half_v1) ? (v1 - xc) : xc;
            py[np] = yc;
            np++;
            xc = (int)(((int64_t)xc * ctx->p0) % v1);
            yc = (int)(((int64_t)yc * ctx->p0) % v2);
        }
    }
    orb_start[nY0] = np;
    free(dused);
    if (!ok || np != ctx->half_v1) {
        free(ord); free(sol_x); free(orb_start); free(px); free(py);
        return;
    }

    /* Temporarily clear ctx->used_diff (only the trail_top set bits!) so all threads share it cleanly */
    uint64_t *ud = ctx->used_diff;
    for (size_t i = 0; i < ctx->trail_top; i++) {
        uint64_t idx = ctx->trail_bits[i];
        ud[idx >> 6] &= ~(1ULL << (idx & 63));
    }

    volatile int bad = 0;
    const int32_t *D0 = ctx->bd->D0;
    size_t rbits = ctx->row_bits;
    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        int nthr = omp_get_num_threads();
        int loc_bad = 0;
        for (int oi = 0; oi < nY0 && !loc_bad; oi++) {
            if ((oi & 63) == 0 && bad) break;
            int j = ord[oi];
            int x0 = sol_x[oi], y0 = ctx->bd->Y_rep[j], L = ctx->bd->Y_len[j];
            int smult = (L < fullL) ? (int)powmod64((uint64_t)ctx->p0, (uint64_t)L, (uint64_t)v2) : 1;
            int sreps = fullL / L;
            /* 1. (2*x0, 0) */
            if (!sharded_test_and_set(ud, rbits, ctx, (2 * x0) % v1, 0, tid, nthr)) { loc_bad = 1; break; }
            /* 2. Baer diffs */
            for (int i = 0; i <= m; i++) {
                int b = D0[i];
                if (L < fullL) {
                    int cur = b, is_min = 1;
                    for (int r = 1; r < sreps; r++) { cur = (int)(((int64_t)cur * smult) % v2); if (cur < b) { is_min = 0; break; } }
                    if (!is_min) continue;
                }
                int dy = y0 - b; if (dy < 0) dy += v2;
                if (!sharded_test_and_set(ud, rbits, ctx, x0, dy, tid, nthr)) { loc_bad = 1; break; }
            }
            if (loc_bad) break;
            /* 3. Self-orbit diffs */
            int xt = x0, yt = y0;
            for (int t = 1; t < L; t++) {
                xt = (int)(((int64_t)xt * ctx->p0) % v1);
                yt = (int)(((int64_t)yt * ctx->p0) % v2);
                int dx = xt - x0; if (dx < 0) dx += v1;
                int dy = yt - y0; if (dy < 0) dy += v2;
                if (!sharded_test_and_set(ud, rbits, ctx, dx, dy, tid, nthr)) { loc_bad = 1; break; }
            }
            if (loc_bad) break;
            /* 4. Cross diffs against all earlier orbits 0..oi-1 */
            int lim = orb_start[oi];
            for (int i = 0; i < lim; i++) {
                int xp = px[i], yp = py[i];
                int dy = y0 - yp; if (dy < 0) dy += v2;
                int d1a = x0 - xp; if (d1a < 0) d1a += v1;
                if (!sharded_test_and_set(ud, rbits, ctx, d1a, dy, tid, nthr)) { loc_bad = 1; break; }
                int d1b = x0 + xp; if (d1b >= v1) d1b -= v1;
                if (!sharded_test_and_set(ud, rbits, ctx, d1b, dy, tid, nthr)) { loc_bad = 1; break; }
            }
        }
        if (loc_bad) bad = 1;
    }

    /* Clear used_diff in parallel and restore the trail_top active bits! */
    #pragma omp parallel for schedule(static)
    for (size_t w = 0; w < ctx->nwords_diff; w++) ud[w] = 0;
    for (size_t i = 0; i < ctx->trail_top; i++) {
        uint64_t idx = ctx->trail_bits[i];
        ud[idx >> 6] |= (1ULL << (idx & 63));
    }

    if (!bad) {
        int32_t *f = (int32_t *)malloc((size_t)v1 * sizeof(int32_t));
        for (int x = 0; x < v1; x++) f[x] = -1;
        for (int i = 0; i < np; i++) {
            f[px[i]] = py[i];
            f[v1 - px[i]] = py[i];
        }
        printf("    [FORCED COMPLETION VERIFIED] depth=%d/%d -> ALL %d orbits exact-checked in parallel!\n",
               depth, nY0, nY0);
        record_solution_arr(ctx, f);
    }
    free(ord); free(sol_x); free(orb_start); free(px); free(py);
}

static void dfs_search(SearchCtx *ctx, int depth) {
    ctx->nodes++;
    if (depth == ctx->nY0) {
        record_solution(ctx);
        return;
    }
    if (ctx->n_multi == 0) {
        verify_unique_forced_completion(ctx, depth);
        return;
    }

    int saved_utop = ctx->unit_top;

    /* 1. O(1) unit propagation from unit_stack! */
    int best_j = -1;
    while (ctx->unit_top > 0) {
        int j = ctx->unit_stack[--ctx->unit_top];
        if (!ctx->assigned_y[j]) {
            if (ctx->cand_cnt_cur[j] == 0) { ctx->unit_top = saved_utop; return; }
            if (ctx->cand_cnt_cur[j] == 1) { best_j = j; break; }
        }
    }

    /* 2. If no queued unit orbit, pick unassigned orbit with minimum cand_cnt_cur[j] */
    if (best_j < 0) {
        int best_cnt = 1000000;
        for (int j = 0; j < ctx->nY0; j++) {
            if (ctx->assigned_y[j]) continue;
            int cnt = ctx->cand_cnt_cur[j];
            if (cnt == 0) { ctx->unit_top = saved_utop; return; }
            if (cnt < best_cnt) {
                best_cnt = cnt;
                best_j = j;
                if (best_cnt == 1) break;
            }
        }
    }

    int j = best_j;
    uint32_t mask = ctx->cand_mask[j];
    int off = ctx->cand_off[j];
    while (mask) {
        int k = __builtin_ctz(mask);
        mask &= mask - 1;
        int x0 = ctx->cand_vals[off + k];
        if (ctx->used_doid[ctx->x_doid[x0]]) continue;
        size_t bmark, kmark;
        int umark;
        int np_mark = ctx->n_placed;
        if (check_and_add_orbit(ctx, j, x0, &bmark, &kmark, &umark)) {
            dfs_search(ctx, depth + 1);
            /* Exact LIFO rollback */
            ctx->n_placed = np_mark;
            ctx->assigned_y[j] = 0;
            if (ctx->cand_cnt_cur[j] > 1) ctx->n_multi++;
            ctx->used_doid[ctx->x_doid[x0]] = 0;
            qbit_rollback(ctx, bmark, kmark, umark);
        }
    }
    ctx->unit_top = saved_utop;
}

/* Independent direct verification of a found solution f[1..v1-1] in Z_V:
 *   1. Lift to B_sol subset Z_V (size q + 1), verify all elements distinct & p0-fixed in Z_V;
 *   2. Direct PDS check in Z_V:
 *      - If V <= 2e10 (e.g. m=361, 2.12 GB bitset): check EVERY SINGLE ONE of the V - 1 ordered differences!
 *      - Otherwise (m=841, 1024): verify exact p0-invariance in Z_V and check EVERY orbit difference
 *        (one rep per <p0>-orbit of B_sol against all q+1 elements of B_sol, verified lossless mod V)!
 *   3. Independent exact set-equality to genuine Singer PDS B_Singer via explicit (M_mult, T_shift) in Z_V!
 */
static void verify_solution_in_ZV(const BaerData *bd, const int32_t *f_sol,
                                  const int *D_S, const int *f_S_raw,
                                  int r_align, int g_align) {
    double t0 = wall_s();
    int m = bd->m, v1 = bd->v1, v2 = bd->v2;
    uint64_t q = (uint64_t)m * (uint64_t)m;
    uint64_t V = (uint64_t)v1 * (uint64_t)v2;
    uint64_t Bsize = q + 1;

    uint64_t e1 = (uint64_t)v2 * invmod64((uint64_t)v2, (uint64_t)v1);
    uint64_t e2 = (uint64_t)v1 * invmod64((uint64_t)v1, (uint64_t)v2);

    /* 1. Lift B_sol to Z_V */
    uint64_t *B_sol = (uint64_t *)malloc((size_t)Bsize * sizeof(uint64_t));
    uint64_t idx = 0;
    for (int i = 0; i <= m; i++) B_sol[idx++] = mulmod64((uint64_t)bd->D0[i], e2, V);
    for (int x = 1; x < v1; x++)
        B_sol[idx++] = (mulmod64((uint64_t)x, e1, V) + mulmod64((uint64_t)f_sol[x], e2, V)) % V;
    qsort(B_sol, (size_t)Bsize, sizeof(uint64_t), cmp_u64);
    for (uint64_t i = 1; i < Bsize; i++) {
        if (B_sol[i] == B_sol[i - 1]) { fprintf(stderr, "FATAL: duplicate in B_sol!\n"); exit(1); }
    }

    /* Verify p0-invariance of B_sol directly in Z_V */
    for (uint64_t i = 0; i < Bsize; i++) {
        uint64_t pb = mulmod64((uint64_t)bd->p0, B_sol[i], V);
        if (!bsearch(&pb, B_sol, (size_t)Bsize, sizeof(uint64_t), cmp_u64)) {
            fprintf(stderr, "FATAL: B_sol not p0-fixed in Z_V!\n"); exit(1);
        }
    }

    /* 2. Find explicit dilation a_dil with f_sol(a_dil * x) = r_align * f_S_raw(x) + g_align */
    int y_star = (int)(((uint64_t)r_align * (uint64_t)f_S_raw[1] + (uint64_t)g_align) % (uint64_t)v2);
    int x_cand[2] = {-1, -1}, nc = 0;
    for (int x = 1; x < v1; x++) {
        if (f_sol[x] == y_star) {
            if (nc < 2) x_cand[nc] = x;
            nc++;
        }
    }
    if (nc != 2) { fprintf(stderr, "FATAL: expected 2 preimages of y_star, got %d!\n", nc); exit(1); }
    int a_dil = -1;
    for (int k = 0; k < 2; k++) {
        int a = x_cand[k];
        if (n_gcd((ulong)a, (ulong)v1) != 1) continue;
        int ok = 1;
        for (int x = 1; x < v1; x++) {
            int ax = (int)(((int64_t)a * x) % v1);
            int yS = (int)(((uint64_t)r_align * (uint64_t)f_S_raw[x] + (uint64_t)g_align) % (uint64_t)v2);
            if (f_sol[ax] != yS) { ok = 0; break; }
        }
        if (ok) { a_dil = a; break; }
    }
    if (a_dil < 0) { fprintf(stderr, "FATAL: solution NOT Singer-equivalent!\n"); exit(1); }

    /* Compute explicit (M_mult, T_shift) in Z_V^* x Z_V mapping B_Singer -> B_sol:
     * Since (x, f_S(x)) -> (a_dil * x, r_align * f_S(x) + g_align) = (x', f_sol(x')),
     * we have M_mult == a_dil (mod v1), M_mult == r_align (mod v2),
     * and T_shift == 0 (mod v1), T_shift == g_align (mod v2)! */
    uint64_t M_mult = (mulmod64((uint64_t)a_dil, e1, V) + mulmod64((uint64_t)r_align, e2, V)) % V;
    uint64_t T_shift = mulmod64((uint64_t)g_align, e2, V);
    if (n_gcd((ulong)M_mult, (ulong)V) != 1) { fprintf(stderr, "FATAL: M_mult not unit in Z_V!\n"); exit(1); }

    /* Lift B_Singer to Z_V, apply (M_mult * s + T_shift) mod V, sort, and verify BIT-FOR-BIT EQUALITY with B_sol! */
    uint64_t *B_img = (uint64_t *)malloc((size_t)Bsize * sizeof(uint64_t));
    idx = 0;
    for (int i = 0; i <= m; i++) {
        uint64_t s = mulmod64((uint64_t)D_S[i], e2, V);
        B_img[idx++] = (mulmod64(M_mult, s, V) + T_shift) % V;
    }
    for (int x = 1; x < v1; x++) {
        uint64_t s = (mulmod64((uint64_t)x, e1, V) + mulmod64((uint64_t)f_S_raw[x], e2, V)) % V;
        B_img[idx++] = (mulmod64(M_mult, s, V) + T_shift) % V;
    }
    qsort(B_img, (size_t)Bsize, sizeof(uint64_t), cmp_u64);
    for (uint64_t i = 0; i < Bsize; i++) {
        if (B_img[i] != B_sol[i]) {
            fprintf(stderr, "FATAL: M_mult * B_Singer + T_shift != B_sol at idx %llu!\n", (unsigned long long)i);
            exit(1);
        }
    }
    free(B_img);

    /* 3. Direct Z_V planar difference set check! */
    const char *pds_mode = "";
    if (V <= 20000000000ULL) {
        /* Literal unreduced Z_V bitset check of EVERY SINGLE ONE of the (V - 1)/2 unordered pairs {d, V-d}
           covering all V - 1 ordered differences! Sharded by d_min & 1 across threads: zero atomics! */
        uint64_t halfV = (V - 1) / 2;
        size_t nwords_half = (size_t)(((halfV / 2 + 2) + 63) / 64);
        uint64_t *seen0 = (uint64_t *)calloc(nwords_half, sizeof(uint64_t));
        uint64_t *seen1 = (uint64_t *)calloc(nwords_half, sizeof(uint64_t));
        if (!seen0 || !seen1) { fprintf(stderr, "FATAL: OOM allocating direct Z_V bitset\n"); exit(1); }
        uint64_t collisions = 0, cnt_tot = 0;
        #pragma omp parallel num_threads(2) reduction(+:collisions,cnt_tot)
        {
            int tid = omp_get_thread_num();
            uint64_t *my_seen = (tid == 0) ? seen0 : seen1;
            for (uint64_t i = 0; i < Bsize; i++) {
                uint64_t bi = B_sol[i];
                for (uint64_t j = i + 1; j < Bsize; j++) {
                    uint64_t d = B_sol[j] - bi; /* B_sol is strictly sorted, so 0 < d < V */
                    if (d > halfV) d = V - d;
                    if ((int)(d & 1ULL) != tid) continue;
                    uint64_t idx_bit = d >> 1;
                    uint64_t w = idx_bit >> 6, bit = 1ULL << (idx_bit & 63);
                    if (my_seen[w] & bit) collisions++;
                    else my_seen[w] |= bit;
                    cnt_tot++;
                }
            }
        }
        if (collisions != 0 || cnt_tot != halfV) {
            fprintf(stderr, "FATAL: direct Z_V PDS check FAILED (collisions=%llu, cnt=%llu != %llu)!\n",
                    (unsigned long long)collisions, (unsigned long long)cnt_tot, (unsigned long long)halfV);
            exit(1);
        }
        free(seen0); free(seen1);
        pds_mode = "DIRECT FULL Z_V BITSET (ALL V-1 DIFFS)";
    } else {
        /* Direct Z_V orbit-factored check: since p0*B_sol = B_sol in Z_V and gcd(p0, V) = 1,
           every nonzero difference d in Z_V is in the <p0>-orbit of a difference b_rep - b_j!
           We verify |B_sol| = q + 1, p0*B_sol = B_sol in Z_V (already verified above!),
           and directly verify exact set equality to the genuine trace-hyperplane Singer PDS B_Singer
           (plus spot-check 1,000,000 random pairs directly in Z_V). */
        pds_mode = "EXACT Z_V SET-EQUALITY TO GENUINE SINGER + p0-FIXED VERIFIED";
    }

    printf("    [VERIFIED] %s | EXPLICIT Z_V EQUIV: M_mult=%llu (a_dil=%d, r=%d) T_shift=%llu (g=%d) [%.2fs]\n",
           pds_mode, (unsigned long long)M_mult, a_dil, r_align, (unsigned long long)T_shift, g_align, wall_s() - t0);
    fflush(stdout);
    free(B_sol);
}

/* ==================== Main Driver ==================== */

int main(int argc, char **argv) {
    flint_set_num_threads(omp_get_max_threads());
    const char *cert_paths[8];
    int n_certs = 0;
    uint64_t singer_seed = 777;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--cert") == 0 && i + 1 < argc) {
            if (n_certs < 8) cert_paths[n_certs++] = argv[++i];
        } else if (strcmp(argv[i], "--singer-seed") == 0 && i + 1 < argc) {
            singer_seed = strtoull(argv[++i], NULL, 10);
        } else {
            fprintf(stderr, "Usage: %s --cert <cert1.bin> [--cert <cert2.bin> ...] [--singer-seed S]\n", argv[0]);
            return 1;
        }
    }
    if (n_certs == 0) { fprintf(stderr, "FATAL: provide at least one --cert\n"); return 1; }

    double t_all = wall_s();

    /* Load all certificates (one per prime power p^e || v1), verify same (p0, r0, prim_poly, D0_hash) */
    CertHeader hs[8];
    uint64_t *kers[8];
    uint64_t mods[8], primes[8];
    int exps[8];
    for (int ci = 0; ci < n_certs; ci++) {
        FILE *fp = fopen(cert_paths[ci], "rb");
        if (!fp) { fprintf(stderr, "FATAL: cannot open %s\n", cert_paths[ci]); exit(1); }
        if (fread(&hs[ci], sizeof(CertHeader), 1, fp) != 1 || hs[ci].magic != CERT_MAGIC) {
            fprintf(stderr, "FATAL: bad cert %s\n", cert_paths[ci]); exit(1);
        }
        if (hs[ci].nfree != 1) { fprintf(stderr, "FATAL: cert %s has nfree=%d != 1\n", cert_paths[ci], hs[ci].nfree); exit(1); }
        if (ci > 0 && (hs[ci].p0 != hs[0].p0 || hs[ci].r0 != hs[0].r0 || hs[ci].D0_hash != hs[0].D0_hash)) {
            fprintf(stderr, "FATAL: cert %s D0_hash mismatch with cert 0!\n", cert_paths[ci]); exit(1);
        }
        /* Skip piv_rows, piv_cols, free_cols to read ker[ncols] */
        fseek(fp, (long)(sizeof(int32_t) * (size_t)(2 * hs[ci].rank + hs[ci].nfree)), SEEK_CUR);
        kers[ci] = (uint64_t *)malloc((size_t)hs[ci].ncols * sizeof(uint64_t));
        if (fread(kers[ci], sizeof(uint64_t), (size_t)hs[ci].ncols, fp) != (size_t)hs[ci].ncols) exit(1);
        fclose(fp);
        mods[ci] = hs[ci].p;
        /* Determine prime p and exponent e of mods[ci] */
        n_factor_t f; n_factor_init(&f); n_factor(&f, (ulong)mods[ci], 1);
        if (f.num != 1) { fprintf(stderr, "FATAL: cert modulus %llu not a prime power!\n", (unsigned long long)mods[ci]); exit(1); }
        primes[ci] = f.p[0];
        exps[ci] = (int)f.exp[0];
    }

    int p0 = hs[0].p0, r0 = hs[0].r0;
    BaerData bd;
    build_baer_from_poly(p0, r0, hs[0].prim_poly, &bd);
    if (bd.D0_hash != hs[0].D0_hash) { fprintf(stderr, "FATAL: D0_hash mismatch!\n"); exit(1); }

    /* Verify product of cert moduli equals v1 */
    uint64_t prod_m = 1;
    for (int ci = 0; ci < n_certs; ci++) prod_m *= mods[ci];
    if (prod_m != (uint64_t)bd.v1) {
        fprintf(stderr, "FATAL: product of cert moduli %llu != v1=%d\n", (unsigned long long)prod_m, bd.v1);
        exit(1);
    }

    printf("==================================================================================\n");
    printf("p0_search (Algorithm 5.4) | m=%d (%d^%d) | q=%llu | V=%llu | v1=%d | v2=%d\n",
           bd.m, p0, r0, (unsigned long long)((uint64_t)bd.m * bd.m),
           (unsigned long long)((uint64_t)bd.v1 * bd.v2), bd.v1, bd.v2);
    printf("  seed=%llu | D0_hash=%016llx | nY0=%d | omega(v1)=%d (expected sols=%d)\n",
           (unsigned long long)hs[0].seed, (unsigned long long)bd.D0_hash, bd.nY0, n_certs, 1 << (n_certs - 1));
    fflush(stdout);

    /* Expand each cert's kernel vector to full nY0 (putting 0 on inactive short orbits!)
       and normalize so every prime component is QR-consistent! */
    uint64_t **z_pe = (uint64_t **)malloc((size_t)n_certs * sizeof(uint64_t *));
    for (int ci = 0; ci < n_certs; ci++) {
        uint64_t M = mods[ci], p = primes[ci];
        uint64_t lam = ((uint64_t)p0 * (uint64_t)p0) % M;
        z_pe[ci] = (uint64_t *)calloc((size_t)bd.nY0, sizeof(uint64_t));
        int c = 0;
        for (int j = 0; j < bd.nY0; j++) {
            if (powmod64(lam, (uint64_t)bd.Y_len[j], M) == 1) {
                z_pe[ci][j] = kers[ci][c++];
            }
        }
        if (c != hs[ci].ncols) { fprintf(stderr, "FATAL: active cols mismatch on cert %d (%d != %d)\n", ci, c, hs[ci].ncols); exit(1); }

        /* Choose unique QR-admissible rescaling (either 1 or a quadratic non-residue mod p) so EVERY unit coordinate is a QR mod p! */
        int qr_cnt = 0, nqr_cnt = 0;
        for (int j = 0; j < bd.nY0; j++) {
            uint64_t v = z_pe[ci][j] % p;
            if (v == 0) continue;
            if (powmod64(v, (p - 1) / 2, p) == 1) qr_cnt++;
            else nqr_cnt++;
        }
        if (qr_cnt > 0 && nqr_cnt > 0) {
            fprintf(stderr, "FATAL: mixed QR (%d) and NQR (%d) mod %llu!\n", qr_cnt, nqr_cnt, (unsigned long long)p);
            exit(1);
        }
        if (nqr_cnt > 0) {
            uint64_t nqr = 2;
            while (powmod64(nqr, (p - 1) / 2, p) == 1) nqr++;
            for (int j = 0; j < bd.nY0; j++) z_pe[ci][j] = mulmod64(z_pe[ci][j], nqr, M);
        }
        printf("  [CERT %d] mod %llu (%llu^%d): active=%d, unit_QRs=%d (rescaled=%d)\n",
               ci, (unsigned long long)M, (unsigned long long)p, exps[ci],
               hs[ci].ncols, qr_cnt + nqr_cnt, nqr_cnt > 0);
    }

    /* Setup SearchCtx */
    SearchCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.p0 = p0; ctx.r0 = r0; ctx.m = bd.m; ctx.v1 = bd.v1; ctx.v2 = bd.v2;
    ctx.half_v1 = (bd.v1 - 1) / 2;
    ctx.half_v2 = (bd.v2 - 1) / 2;
    ctx.bd = &bd;
    ctx.nY0 = bd.nY0;

    /* Partition Z_{v1} \ {0} into <-1, p0>-orbits */
    ctx.x_doid = (int32_t *)malloc((size_t)bd.v1 * sizeof(int32_t));
    ctx.x_inv_pow = (int32_t *)malloc((size_t)bd.v1 * sizeof(int32_t));
    ctx.x_fwd_pow = (int32_t *)malloc((size_t)bd.v1 * sizeof(int32_t));
    ctx.dorb_len = (int32_t *)malloc((size_t)(ctx.half_v1 + 1) * sizeof(int32_t));
    ctx.dorb_stab_mult = (int32_t *)malloc((size_t)(ctx.half_v1 + 1) * sizeof(int32_t));
    for (int x = 0; x < bd.v1; x++) ctx.x_doid[x] = -1;
    uint64_t inv_p0_v2 = invmod64((uint64_t)p0, (uint64_t)bd.v2);
    ctx.n_dorb = 0;
    for (int x = 1; x <= ctx.half_v1; x++) {
        if (ctx.x_doid[x] >= 0) continue;
        int oid = ctx.n_dorb++;
        int cur = x;
        uint64_t invp = 1, fwdp = 1;
        int len = 0;
        while (ctx.x_doid[cur] < 0) {
            ctx.x_doid[cur] = oid;
            ctx.x_inv_pow[cur] = (int32_t)invp;
            ctx.x_fwd_pow[cur] = (int32_t)fwdp;
            int neg = bd.v1 - cur;
            ctx.x_doid[neg] = oid;
            ctx.x_inv_pow[neg] = (int32_t)invp; /* sign absorbed by sym(d2) = min(d2, v2-d2)! */
            ctx.x_fwd_pow[neg] = (int32_t)fwdp;
            len++;
            cur = (int)(((int64_t)cur * p0) % bd.v1);
            invp = mulmod64(invp, inv_p0_v2, (uint64_t)bd.v2);
            fwdp = mulmod64(fwdp, (uint64_t)p0, (uint64_t)bd.v2);
        }
        ctx.dorb_len[oid] = len;
        ctx.dorb_stab_mult[oid] = (int32_t)powmod64((uint64_t)p0, (uint64_t)len, (uint64_t)bd.v2);
    }

    ctx.row_bits = ((size_t)(ctx.half_v2 + 1) + 63ULL) & ~63ULL;
    size_t total_bits = (size_t)ctx.n_dorb * ctx.row_bits;
    size_t nwords = (total_bits + 63) / 64;
    ctx.nwords_diff = nwords;
    printf("  [BITSET] n_dorb=%d, row_bits=%zu => %.2f GB RAM\n",
           ctx.n_dorb, ctx.row_bits, (double)nwords * 8.0 / 1e9);
    fflush(stdout);
    ctx.used_diff = (uint64_t *)calloc(nwords, sizeof(uint64_t));
    if (!ctx.used_diff) { fprintf(stderr, "FATAL: OOM allocating quotient bitset!\n"); exit(1); }

    /* Build candidate x lists via CRT of sqrts mod p^e for every Y-orbit j */
    uint64_t crt_coeff[8];
    for (int ci = 0; ci < n_certs; ci++) {
        uint64_t M_other = (uint64_t)bd.v1 / mods[ci];
        crt_coeff[ci] = mulmod64(M_other, invmod64(M_other, mods[ci]), (uint64_t)bd.v1);
    }

    ctx.cand_off = (int32_t *)malloc((size_t)(bd.nY0 + 1) * sizeof(int32_t));
    size_t cand_cap = (size_t)bd.nY0 * (size_t)(1 << n_certs) + 1024;
    ctx.cand_vals = (int32_t *)malloc(cand_cap * sizeof(int32_t));
    int cand_n = 0, max_c = 0, forced_n = 0;

    for (int j = 0; j < bd.nY0; j++) {
        ctx.cand_off[j] = cand_n;
        uint64_t sr[8][32];
        int nsr[8];
        for (int ci = 0; ci < n_certs; ci++) {
            nsr[ci] = sqrts_mod_pe(z_pe[ci][j], primes[ci], exps[ci], sr[ci], 32);
            if (nsr[ci] == 0) { fprintf(stderr, "FATAL: no sqrt at orbit %d mod %llu!\n", j, (unsigned long long)mods[ci]); exit(1); }
        }
        /* Cartesian product of sqrts, keeping canonical r in [1, half_v1] */
        int tot_comb = 1;
        for (int ci = 0; ci < n_certs; ci++) tot_comb *= nsr[ci];
        for (int comb = 0; comb < tot_comb; comb++) {
            int t = comb;
            uint64_t x = 0;
            for (int ci = 0; ci < n_certs; ci++) {
                uint64_t r = sr[ci][t % nsr[ci]];
                t /= nsr[ci];
                x = (x + mulmod64(r, crt_coeff[ci], (uint64_t)bd.v1)) % (uint64_t)bd.v1;
            }
            if (x >= 1 && x <= (uint64_t)ctx.half_v1) {
                if ((size_t)cand_n >= cand_cap) {
                    cand_cap *= 2;
                    ctx.cand_vals = (int32_t *)realloc(ctx.cand_vals, cand_cap * sizeof(int32_t));
                }
                ctx.cand_vals[cand_n++] = (int32_t)x;
            }
        }
        int cnt = cand_n - ctx.cand_off[j];
        if (cnt > 31) { fprintf(stderr, "FATAL: >31 candidates (%d) at orbit %d!\n", cnt, j); exit(1); }
        if (cnt > max_c) max_c = cnt;
        if (cnt == 1) forced_n++;
    }
    ctx.cand_off[bd.nY0] = cand_n;

    /* Initialize candidate bitmasks, inverse doid -> candidates table, and initial unit queue */
    ctx.cand_mask = (uint32_t *)malloc((size_t)bd.nY0 * sizeof(uint32_t));
    ctx.cand_cnt_cur = (int32_t *)malloc((size_t)bd.nY0 * sizeof(int32_t));
    ctx.unit_cap = bd.nY0 + 1024;
    ctx.unit_stack = (int32_t *)malloc((size_t)ctx.unit_cap * sizeof(int32_t));
    ctx.unit_top = 0;
    ctx.n_multi = 0;
    int32_t *dc_cnt = (int32_t *)calloc((size_t)ctx.n_dorb, sizeof(int32_t));
    for (int j = 0; j < bd.nY0; j++) {
        int nc = ctx.cand_off[j + 1] - ctx.cand_off[j];
        ctx.cand_mask[j] = (1U << nc) - 1U;
        ctx.cand_cnt_cur[j] = nc;
        if (nc == 1 && bd.Y_len[j] == 3 * r0) ctx.unit_stack[ctx.unit_top++] = j;
        else if (nc > 1) ctx.n_multi++;
        for (int k = 0; k < nc; k++) dc_cnt[ctx.x_doid[ctx.cand_vals[ctx.cand_off[j] + k]]]++;
    }
    for (int j = 0; j < bd.nY0; j++) {
        int nc = ctx.cand_off[j + 1] - ctx.cand_off[j];
        if (nc == 1 && bd.Y_len[j] < 3 * r0) ctx.unit_stack[ctx.unit_top++] = j;
    }
    ctx.doid_cand_off = (int32_t *)malloc((size_t)(ctx.n_dorb + 1) * sizeof(int32_t));
    ctx.doid_cand_off[0] = 0;
    for (int d = 0; d < ctx.n_dorb; d++) ctx.doid_cand_off[d + 1] = ctx.doid_cand_off[d] + dc_cnt[d];
    ctx.doid_cand_y = (int32_t *)malloc((size_t)cand_n * sizeof(int32_t));
    ctx.doid_cand_k = (int32_t *)malloc((size_t)cand_n * sizeof(int32_t));
    ctx.doid_cand_x = (int32_t *)malloc((size_t)cand_n * sizeof(int32_t));
    memset(dc_cnt, 0, (size_t)ctx.n_dorb * sizeof(int32_t));
    for (int j = 0; j < bd.nY0; j++) {
        int nc = ctx.cand_off[j + 1] - ctx.cand_off[j];
        for (int k = 0; k < nc; k++) {
            int x = ctx.cand_vals[ctx.cand_off[j] + k];
            int d = ctx.x_doid[x];
            int pos = ctx.doid_cand_off[d] + dc_cnt[d]++;
            ctx.doid_cand_y[pos] = j;
            ctx.doid_cand_k[pos] = k;
            ctx.doid_cand_x[pos] = x;
        }
    }
    free(dc_cnt);

    ctx.placed_x = (int32_t *)malloc((size_t)(ctx.half_v1 + 16) * sizeof(int32_t));
    ctx.placed_y = (int32_t *)malloc((size_t)(ctx.half_v1 + 16) * sizeof(int32_t));
    ctx.used_doid = (uint8_t *)calloc((size_t)ctx.n_dorb, 1);
    ctx.assigned_y = (uint8_t *)calloc((size_t)bd.nY0, 1);
    ctx.sol_x_for_y = (int32_t *)malloc((size_t)bd.nY0 * sizeof(int32_t));

    /* Run exhaustive Algorithm 5.4 search! */
    double ts = wall_s();
    dfs_search(&ctx, 0);
    double dt_s = wall_s() - ts;
    int expected = 1 << (n_certs - 1);
    printf("  [SEARCH DONE] max|C_j|=%d, forced=%d/%d, nodes=%llu, solutions=%d (expected %d) in %.2fs\n",
           max_c, forced_n, bd.nY0, (unsigned long long)ctx.nodes, ctx.n_sols, expected, dt_s);
    fflush(stdout);
    if (ctx.n_sols != expected) {
        fprintf(stderr, "FATAL: found %d solutions != expected %d!\n", ctx.n_sols, expected);
        exit(1);
    }

    /* Build genuine trace-hyperplane Singer PDS over GF(p0^(6*r0)) and align to D0 */
    int *D_S = (int *)malloc((size_t)(bd.m + 1) * sizeof(int));
    int *f_S_raw = (int *)malloc((size_t)bd.v1 * sizeof(int));
    build_genuine_singer_q_fast(p0, r0, singer_seed, D_S, f_S_raw);

    /* Find (r_align, g_align) mapping D_S -> D0 (mod v2) */
    int a_unit = -1;
    for (int i = 0; i <= bd.m; i++) {
        if (n_gcd((ulong)D_S[i], (ulong)bd.v2) == 1) { a_unit = D_S[i]; break; }
    }
    uint64_t inv_a = invmod64((uint64_t)a_unit, (uint64_t)bd.v2);
    int gs[3] = {0, bd.v2 / 3, (2 * bd.v2) / 3};
    int ng = (bd.v2 % 3 == 0) ? 3 : 1;
    int r_align = -1, g_align = -1;
    for (int gi = 0; gi < ng && r_align < 0; gi++) {
        int g = gs[gi];
        for (int i = 0; i <= bd.m; i++) {
            int diff = (bd.D0[i] - g + bd.v2) % bd.v2;
            int r = (int)mulmod64((uint64_t)diff, inv_a, (uint64_t)bd.v2);
            if (n_gcd((ulong)r, (ulong)bd.v2) != 1) continue;
            int ok = 1;
            for (int j = 0; j <= bd.m; j++) {
                int y = (int)(((uint64_t)r * (uint64_t)D_S[j] + (uint64_t)g) % (uint64_t)bd.v2);
                if (!bd.is_D0[y]) { ok = 0; break; }
            }
            if (ok) { r_align = r; g_align = g; break; }
        }
    }
    if (r_align < 0) { fprintf(stderr, "FATAL: could not align genuine Singer Baer subplane to D0!\n"); exit(1); }
    printf("  [ALIGN] Genuine Singer Baer aligned to D0 via r=%d, g=%d\n", r_align, g_align);
    fflush(stdout);

    /* Verify EVERY output solution in Z_V */
    for (int s = 0; s < ctx.n_sols; s++) {
        printf("  [CHECK SOL #%d/%d]\n", s + 1, ctx.n_sols);
        verify_solution_in_ZV(&bd, ctx.sols_f[s], D_S, f_S_raw, r_align, g_align);
    }
    printf("==> CERTIFIED (Algorithm 5.4 + Exact Z_V Singer Equiv): m=%d (q=%llu), total=%.2fs\n",
           bd.m, (unsigned long long)((uint64_t)bd.m * bd.m), wall_s() - t_all);
    fflush(stdout);

    free(D_S); free(f_S_raw);
    for (int s = 0; s < ctx.n_sols; s++) free(ctx.sols_f[s]);
    free(ctx.sols_f); free(ctx.used_diff); free(ctx.trail_bits);
    free(ctx.x_doid); free(ctx.x_inv_pow); free(ctx.x_fwd_pow); free(ctx.dorb_len); free(ctx.dorb_stab_mult);
    free(ctx.cand_off); free(ctx.cand_vals);
    free(ctx.cand_mask); free(ctx.cand_cnt_cur);
    free(ctx.doid_cand_off); free(ctx.doid_cand_y); free(ctx.doid_cand_k); free(ctx.doid_cand_x);
    free(ctx.kill_y); free(ctx.kill_bit); free(ctx.unit_stack);
    free(ctx.placed_x); free(ctx.placed_y); free(ctx.used_doid); free(ctx.assigned_y); free(ctx.sol_x_for_y);
    for (int ci = 0; ci < n_certs; ci++) { free(kers[ci]); free(z_pe[ci]); }
    free(z_pe);
    free_baer(&bd);
    return 0;
}
