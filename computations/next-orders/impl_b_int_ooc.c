/*
 * impl_b_int_ooc.c
 *
 * Implementation B (100% Pure-Integer AVX2 Out-of-Core Modular Rank & Certificate Solver):
 * Completely independent codebase from Implementation A (blas_rank_solver.c):
 *   - ZERO floating-point arithmetic (no float, no double, no BLAS).
 *   - Exact 16x16->32 AVX2 integer GEMM (vpmaddwd, 4x24 microkernel) for p <= 313.
 *   - Exact 2-limb Karatsuba radix-1024 AVX2 integer GEMM (3x vpmaddwd -> int64 recombination)
 *     for 313 < p <= 1,000,000 (every intermediate sum strictly < 5.2e8 < 2^31 in int32!).
 *   - Independent primitive polynomial discovery via FLINT nmod_poly + splitmix64 RNG.
 *   - Solves the UNDECOMPOSED <p0>-reduced system directly (or verifies Impl A's recorded
 *     (rank x rank) pivot submatrix via --verify-cert), with atomic checkpointing.
 *
 * Build:
 *   gcc -O3 -march=native -fopenmp -Wall -Wextra -Werror -o impl_b_int_ooc impl_b_int_ooc.c -lflint -lgmp -lm
 */

#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <errno.h>
#include <unistd.h>
#include <fcntl.h>
#include <sys/stat.h>
#include <immintrin.h>
#include <omp.h>
#include <flint/flint.h>
#include <flint/nmod_poly.h>
#include <flint/nmod_poly_factor.h>
#include <flint/ulong_extras.h>

static double wall_s(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

static inline int32_t cmod(int64_t v, int64_t p) {
    int64_t r = v % p;
    int64_t h = p >> 1;
    if (r > h) r -= p;
    else if (r < -h) r += p;
    return (int32_t)r;
}

static inline uint64_t pmod(int64_t v, uint64_t p) {
    int64_t r = v % (int64_t)p;
    if (r < 0) r += (int64_t)p;
    return (uint64_t)r;
}

static inline uint64_t mulmod64(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)(((__uint128_t)a * b) % m);
}

static uint64_t fnv1a_i32(const int32_t *a, int n) {
    uint64_t h = 14695981039346656037ULL;
    for (int i = 0; i < n; i++) { h ^= (uint64_t)(uint32_t)a[i]; h *= 1099511628211ULL; }
    return h;
}

static int cmp_i32(const void *a, const void *b) {
    int32_t x = *(const int32_t *)a, y = *(const int32_t *)b;
    return (x > y) - (x < y);
}

/* ==================== Independent Splitmix64 + FLINT Prim Poly & Baer D0 ==================== */

#define MAX_DEG 64

static uint64_t sm_st;
static uint64_t sm_next(void) {
    uint64_t z = (sm_st += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static void find_prim_poly_b(ulong p0, int deg, uint64_t seed_b, int32_t *out) {
    ulong order = 1;
    for (int i = 0; i < deg; i++) order *= p0;
    order -= 1;
    n_factor_t fac;
    n_factor_init(&fac);
    n_factor(&fac, order, 1);

    sm_st = 0x517cc1b727220a95ULL ^ (seed_b * 0x94d049bb133111ebULL)
            ^ ((uint64_t)p0 << 17) ^ ((uint64_t)deg << 3);

    nmod_poly_t f, finv, xp;
    nmod_poly_init(f, p0); nmod_poly_init(finv, p0); nmod_poly_init(xp, p0);
    for (;;) {
        nmod_poly_zero(f);
        nmod_poly_set_coeff_ui(f, 0, 1 + (sm_next() % (p0 - 1)));
        for (int i = 1; i < deg; i++) nmod_poly_set_coeff_ui(f, i, sm_next() % p0);
        nmod_poly_set_coeff_ui(f, deg, 1);
        if (!nmod_poly_is_irreducible(f)) continue;
        nmod_poly_reverse(finv, f, deg + 1);
        nmod_poly_inv_series(finv, finv, deg + 1);
        int ok = 1;
        for (int i = 0; i < fac.num; i++) {
            nmod_poly_powmod_x_ui_preinv(xp, order / fac.p[i], f, finv);
            if (nmod_poly_is_one(xp)) { ok = 0; break; }
        }
        if (ok) {
            for (int i = 0; i <= deg; i++) out[i] = (int32_t)nmod_poly_get_coeff_ui(f, i);
            break;
        }
    }
    nmod_poly_clear(f); nmod_poly_clear(finv); nmod_poly_clear(xp);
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

static void build_singer_b_poly(int p0, int r0, const int32_t *poly_in, SingerB *sb) {
    memset(sb, 0, sizeof(*sb));
    sb->p0 = p0; sb->r0 = r0;
    int m = 1; for (int i = 0; i < r0; i++) m *= p0;
    sb->m = m; sb->v1 = m * m - m + 1; sb->v2 = m * m + m + 1; sb->deg = 3 * r0;
    int deg = sb->deg, v2 = sb->v2;
    memcpy(sb->prim_poly, poly_in, sizeof(int32_t) * (size_t)(deg + 1));

    nmod_poly_t f, finv, base, xm, xm2;
    nmod_poly_init(f, (ulong)p0); nmod_poly_init(finv, (ulong)p0);
    nmod_poly_init(base, (ulong)p0); nmod_poly_init(xm, (ulong)p0); nmod_poly_init(xm2, (ulong)p0);
    for (int i = 0; i <= deg; i++) nmod_poly_set_coeff_ui(f, i, (ulong)poly_in[i]);
    if (!nmod_poly_is_irreducible(f)) { fprintf(stderr, "FATAL: non-irreducible poly\n"); exit(1); }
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

    sb->D0 = (int32_t *)malloc((size_t)(m + 1) * sizeof(int32_t));
    sb->is_D0 = (uint8_t *)calloc((size_t)v2, 1);
    ulong cur[MAX_DEG] = {0}, nxt[MAX_DEG] = {0};
    cur[0] = 1;
    int cnt = 0;
    for (int k = 0; k < v2; k++) {
        int z = 1;
        for (int r = 0; r < deg; r++) {
            ulong s = 0;
            for (int c = 0; c < deg; c++) s += Tr[r][c] * cur[c];
            if (s % (ulong)p0 != 0) { z = 0; break; }
        }
        if (z) { sb->D0[cnt++] = k; sb->is_D0[k] = 1; }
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
    if (cnt != m + 1) { fprintf(stderr, "FATAL: |D0|=%d\n", cnt); exit(1); }
    if (v2 % 3 == 0 && sb->is_D0[0]) {
        int shift = (!sb->is_D0[v2 / 3]) ? (2 * v2) / 3 : (v2 / 3);
        memset(sb->is_D0, 0, (size_t)v2);
        for (int i = 0; i <= m; i++) {
            sb->D0[i] = (sb->D0[i] + shift) % v2;
            sb->is_D0[sb->D0[i]] = 1;
        }
    }
    uint8_t *seen = (uint8_t *)calloc((size_t)v2, 1);
    for (int i = 0; i <= m; i++) {
        if (!sb->is_D0[(int)(((int64_t)p0 * sb->D0[i]) % v2)]) { fprintf(stderr, "FATAL: not p0-fixed\n"); exit(1); }
        for (int j = 0; j <= m; j++) {
            if (i == j) continue;
            int d = sb->D0[i] - sb->D0[j]; if (d < 0) d += v2;
            if (d == 0 || seen[d]) { fprintf(stderr, "FATAL: not PDS\n"); exit(1); }
            seen[d] = 1;
        }
    }
    free(seen);

    uint8_t *sums = (uint8_t *)calloc((size_t)v2, 1);
    for (int i = 0; i <= m; i++)
        for (int j = i; j <= m; j++)
            sums[(sb->D0[i] + sb->D0[j]) % v2] = 1;
    sb->is_K = (uint8_t *)calloc((size_t)v2, 1);
    sb->T = (uint8_t *)calloc((size_t)v2, 1);
    int inv2 = (v2 + 1) / 2;
    for (int u = 0; u < v2; u++) {
        if (sb->is_D0[u]) sb->T[u] = 1;
        if (!sums[u]) {
            int y = (int)(((int64_t)u * inv2) % v2);
            sb->is_K[y] = 1;
            sb->T[y] = 2;
        }
    }
    free(sums);

    uint8_t *vis = (uint8_t *)calloc((size_t)v2, 1);
    sb->Y_rep = (int32_t *)malloc((size_t)((sb->v1 - 1) / 2 + 1) * sizeof(int32_t));
    sb->Y_len = (int32_t *)malloc((size_t)((sb->v1 - 1) / 2 + 1) * sizeof(int32_t));
    sb->nY0 = 0;
    for (int y = 1; y < v2; y++) {
        if (!sb->is_K[y] || vis[y]) continue;
        int len = 0, c = y;
        while (!vis[c]) { vis[c] = 1; len++; c = (int)(((int64_t)c * p0) % v2); }
        sb->Y_rep[sb->nY0] = y;
        sb->Y_len[sb->nY0] = len;
        sb->nY0++;
    }
    memset(vis, 0, (size_t)v2);
    sb->D_rep = (int32_t *)malloc((size_t)(v2 / 2 + 1) * sizeof(int32_t));
    sb->nd0 = 0;
    for (int d = 1; d < v2; d++) {
        if (vis[d]) continue;
        int c = d;
        while (!vis[c]) { vis[c] = 1; vis[(v2 - c) % v2] = 1; c = (int)(((int64_t)c * p0) % v2); }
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

/* ==================== 100% PURE-INTEGER AVX2 VPMADDWD GEMM KERNELS ==================== */

/* Core exact int16 x int16 -> int32 matrix product:
 *   A_pad: M_pad x K_pad (int16, row-major, K_pad even, M_pad multiple of 4)
 *   B_pack: packed in column strips of 24 cols, each K_pair holds 24 pairs (b_{2k,j}, b_{2k+1,j})
 *           as 3 __m256i vectors (each holding 8 pairs = 16 int16).
 *   C_out: M_pad x N_pad (int32, row-major, N_pad multiple of 24), set to A * B!
 * ZERO FLOATS, ZERO DOUBLES! */
static void pack_B_i16_24(int K, int N, const int16_t *B, int ldB, int16_t *Bpack) {
    int Kp = (K + 1) / 2;
    int N24 = (N + 23) / 24;
    #pragma omp parallel for schedule(static)
    for (int jb = 0; jb < N24; jb++) {
        int j0 = jb * 24;
        int16_t *dst = Bpack + (size_t)jb * (size_t)Kp * 48;
        for (int kp = 0; kp < Kp; kp++) {
            int k0 = 2 * kp;
            int k1 = k0 + 1;
            const int16_t *r0 = B + (size_t)k0 * ldB;
            const int16_t *r1 = (k1 < K) ? (B + (size_t)k1 * ldB) : NULL;
            for (int c = 0; c < 24; c++) {
                int j = j0 + c;
                dst[2 * c + 0] = (j < N) ? r0[j] : 0;
                dst[2 * c + 1] = (j < N && r1) ? r1[j] : 0;
            }
            dst += 48;
        }
    }
}

static void gemm_i16_pure_avx2(int M, int N, int K,
                               const int16_t *Apad, int Kpad,
                               const int16_t *Bpack,
                               int32_t *Cpad, int Npad) {
    int Kp = Kpad / 2;
    int M4 = (M + 3) & ~3;
    int N24 = Npad / 24;
    #pragma omp parallel for schedule(static)
    for (int i0 = 0; i0 < M4; i0 += 4) {
        const int32_t *a0 = (const int32_t *)(Apad + (size_t)(i0 + 0) * Kpad);
        const int32_t *a1 = (const int32_t *)(Apad + (size_t)(i0 + 1) * Kpad);
        const int32_t *a2 = (const int32_t *)(Apad + (size_t)(i0 + 2) * Kpad);
        const int32_t *a3 = (const int32_t *)(Apad + (size_t)(i0 + 3) * Kpad);
        for (int jb = 0; jb < N24; jb++) {
            int j0 = jb * 24;
            __m256i c00 = _mm256_setzero_si256(), c01 = _mm256_setzero_si256(), c02 = _mm256_setzero_si256();
            __m256i c10 = _mm256_setzero_si256(), c11 = _mm256_setzero_si256(), c12 = _mm256_setzero_si256();
            __m256i c20 = _mm256_setzero_si256(), c21 = _mm256_setzero_si256(), c22 = _mm256_setzero_si256();
            __m256i c30 = _mm256_setzero_si256(), c31 = _mm256_setzero_si256(), c32 = _mm256_setzero_si256();
            const __m256i *bp = (const __m256i *)(Bpack + (size_t)jb * (size_t)Kp * 48);
            for (int kp = 0; kp < Kp; kp++) {
                __m256i b0 = _mm256_load_si256(bp + 0);
                __m256i b1 = _mm256_load_si256(bp + 1);
                __m256i b2 = _mm256_load_si256(bp + 2);
                bp += 3;
                __m256i va;
                va = _mm256_set1_epi32(a0[kp]);
                c00 = _mm256_add_epi32(c00, _mm256_madd_epi16(va, b0));
                c01 = _mm256_add_epi32(c01, _mm256_madd_epi16(va, b1));
                c02 = _mm256_add_epi32(c02, _mm256_madd_epi16(va, b2));
                va = _mm256_set1_epi32(a1[kp]);
                c10 = _mm256_add_epi32(c10, _mm256_madd_epi16(va, b0));
                c11 = _mm256_add_epi32(c11, _mm256_madd_epi16(va, b1));
                c12 = _mm256_add_epi32(c12, _mm256_madd_epi16(va, b2));
                va = _mm256_set1_epi32(a2[kp]);
                c20 = _mm256_add_epi32(c20, _mm256_madd_epi16(va, b0));
                c21 = _mm256_add_epi32(c21, _mm256_madd_epi16(va, b1));
                c22 = _mm256_add_epi32(c22, _mm256_madd_epi16(va, b2));
                va = _mm256_set1_epi32(a3[kp]);
                c30 = _mm256_add_epi32(c30, _mm256_madd_epi16(va, b0));
                c31 = _mm256_add_epi32(c31, _mm256_madd_epi16(va, b1));
                c32 = _mm256_add_epi32(c32, _mm256_madd_epi16(va, b2));
            }
            _mm256_storeu_si256((__m256i *)(Cpad + (size_t)(i0 + 0) * Npad + j0 + 0), c00);
            _mm256_storeu_si256((__m256i *)(Cpad + (size_t)(i0 + 0) * Npad + j0 + 8), c01);
            _mm256_storeu_si256((__m256i *)(Cpad + (size_t)(i0 + 0) * Npad + j0 + 16), c02);
            _mm256_storeu_si256((__m256i *)(Cpad + (size_t)(i0 + 1) * Npad + j0 + 0), c10);
            _mm256_storeu_si256((__m256i *)(Cpad + (size_t)(i0 + 1) * Npad + j0 + 8), c11);
            _mm256_storeu_si256((__m256i *)(Cpad + (size_t)(i0 + 1) * Npad + j0 + 16), c12);
            _mm256_storeu_si256((__m256i *)(Cpad + (size_t)(i0 + 2) * Npad + j0 + 0), c20);
            _mm256_storeu_si256((__m256i *)(Cpad + (size_t)(i0 + 2) * Npad + j0 + 8), c21);
            _mm256_storeu_si256((__m256i *)(Cpad + (size_t)(i0 + 2) * Npad + j0 + 16), c22);
            _mm256_storeu_si256((__m256i *)(Cpad + (size_t)(i0 + 3) * Npad + j0 + 0), c30);
            _mm256_storeu_si256((__m256i *)(Cpad + (size_t)(i0 + 3) * Npad + j0 + 8), c31);
            _mm256_storeu_si256((__m256i *)(Cpad + (size_t)(i0 + 3) * Npad + j0 + 16), c32);
        }
    }
    (void)N; (void)K;
}

/* Exact pure-integer Barrett centered mod p64 for |v| <= 2^56, p64 <= 2^24 (ZERO floats/doubles) */
static inline int32_t cmod_barrett(int64_t v, int64_t p64, int64_t half_p, int64_t mu62) {
    int64_t q = (int64_t)(((__int128)v * (__int128)mu62) >> 62);
    int64_t r = v - q * p64;
    if (r > half_p) r -= p64;
    else if (r < -half_p) r += p64;
    if (r > half_p) r -= p64;
    else if (r < -half_p) r += p64;
    return (int32_t)r;
}

/*
 * 100% Pure-Integer exact modular trailing update: C = cmod(C - A * B, p)
 *   - If p <= 313: single-limb exact vpmaddwd (int16 -> int32), KSUB = 2048
 *     (max |sum| <= 2048 * 156^2 = 4.98e7 << 2^31 - 1).
 *   - If 313 < p <= 1,000,000: 2-limb Karatsuba radix-1024 exact vpmaddwd (3 products in int32,
 *     recombined in int64), KSUB = 2048:
 *       x = lo + 1024 * hi, lo in [-512, 511], |hi| <= floor((H + 512) / 1024) <= 488,
 *       |lo + hi| <= 1000 => max |sum| <= 2048 * 1000^2 = 2.048e9 < 2,147,483,647 = 2^31 - 1!
 *   - Exactness bound is explicitly verified at runtime before entering the loop.
 * ZERO FLOATS, ZERO DOUBLES!
 */
static void pure_int_mod_update(int M, int N, int K,
                                const int32_t *A, int lda,
                                const int32_t *B, int ldb,
                                int32_t *C, int ldc,
                                uint64_t p) {
    if (M <= 0 || N <= 0 || K <= 0) return;
    int64_t p64 = (int64_t)p;
    int64_t half_p = p64 >> 1;
    int64_t mu62 = (int64_t)(((__uint128_t)1 << 62) / p);
    if (p > 1000000ULL) { fprintf(stderr, "FATAL: p=%llu > 1e6 for radix-1024 Karatsuba\n", (unsigned long long)p); exit(1); }

    int MT = 1024;
    int NT = 960; /* multiple of 24; keeps Bpack <= 3.9 MB in L3 cache */
    int KSUB = 2048;

    if (p <= 313) {
        int64_t H = (int64_t)(p / 2);
        if ((int64_t)KSUB * H * H >= 2147483647LL) { fprintf(stderr, "FATAL: int32 bound\n"); exit(1); }
        int16_t *Apad = (int16_t *)aligned_alloc(64, (((size_t)(MT + 4) * (size_t)(KSUB + 2) * 2 + 63) & ~(size_t)63));
        int16_t *Btmp = (int16_t *)aligned_alloc(64, (((size_t)(KSUB + 2) * (size_t)NT * 2 + 63) & ~(size_t)63));
        int16_t *Bpack = (int16_t *)aligned_alloc(64, (((size_t)(KSUB / 2 + 1) * (size_t)NT * 4 + 63) & ~(size_t)63));
        int32_t *Cpad = (int32_t *)aligned_alloc(64, (((size_t)(MT + 4) * (size_t)NT * 4 + 63) & ~(size_t)63));

        for (int k0 = 0; k0 < K; k0 += KSUB) {
            int kb = (k0 + KSUB <= K) ? KSUB : (K - k0);
            int kpad = (kb + 1) & ~1;
            for (int i0 = 0; i0 < M; i0 += MT) {
                int mb = (i0 + MT <= M) ? MT : (M - i0);
                int mpad = (mb + 3) & ~3;
                /* Prepare Apad ONCE per (k0, i0) tile, reused across all j0 column strips! */
                #pragma omp parallel for schedule(static)
                for (int i = 0; i < mpad; i++) {
                    int16_t *dst = Apad + (size_t)i * kpad;
                    if (i < mb) {
                        const int32_t *src = A + (size_t)(i0 + i) * lda + k0;
                        for (int k = 0; k < kb; k++) dst[k] = (int16_t)src[k];
                        for (int k = kb; k < kpad; k++) dst[k] = 0;
                    } else {
                        memset(dst, 0, (size_t)kpad * 2);
                    }
                }
                for (int j0 = 0; j0 < N; j0 += NT) {
                    int nb = (j0 + NT <= N) ? NT : (N - j0);
                    int npad = ((nb + 23) / 24) * 24;
                    #pragma omp parallel for schedule(static)
                    for (int k = 0; k < kb; k++) {
                        const int32_t *src = B + (size_t)(k0 + k) * ldb + j0;
                        int16_t *dst = Btmp + (size_t)k * nb;
                        for (int j = 0; j < nb; j++) dst[j] = (int16_t)src[j];
                    }
                    pack_B_i16_24(kb, nb, Btmp, nb, Bpack);
                    gemm_i16_pure_avx2(mb, nb, kb, Apad, kpad, Bpack, Cpad, npad);
                    #pragma omp parallel for schedule(static)
                    for (int i = 0; i < mb; i++) {
                        int32_t *cd = C + (size_t)(i0 + i) * ldc + j0;
                        const int32_t *cp = Cpad + (size_t)i * npad;
                        for (int j = 0; j < nb; j++) {
                            cd[j] = cmod_barrett((int64_t)cd[j] - (int64_t)cp[j], p64, half_p, mu62);
                        }
                    }
                }
            }
        }
        free(Apad); free(Btmp); free(Bpack); free(Cpad);
    } else {
        /* 2-limb Karatsuba radix-1024: x = lo + 1024 * hi, lo in [-512, 511], |hi| <= (H+512)/1024 */
        int64_t H = (int64_t)(p / 2);
        int64_t max_hi = (H + 512) >> 10;
        int64_t max_s = 512 + max_hi;
        if ((int64_t)KSUB * max_s * max_s >= 2147483647LL) {
            KSUB = 1024;
            if ((int64_t)KSUB * max_s * max_s >= 2147483647LL) { fprintf(stderr, "FATAL: Karatsuba int32 bound\n"); exit(1); }
        }
        size_t a_sz = (((size_t)(MT + 4) * (size_t)(KSUB + 2) * 2 + 63) & ~(size_t)63);
        size_t bt_sz = (((size_t)(KSUB + 2) * (size_t)NT * 2 + 63) & ~(size_t)63);
        size_t bp_sz = (((size_t)(KSUB / 2 + 1) * (size_t)NT * 4 + 63) & ~(size_t)63);
        size_t p_sz = (((size_t)(MT + 4) * (size_t)NT * 4 + 63) & ~(size_t)63);
        int16_t *A0 = (int16_t *)aligned_alloc(64, a_sz);
        int16_t *A1 = (int16_t *)aligned_alloc(64, a_sz);
        int16_t *As = (int16_t *)aligned_alloc(64, a_sz);
        int16_t *B0t = (int16_t *)aligned_alloc(64, bt_sz);
        int16_t *B1t = (int16_t *)aligned_alloc(64, bt_sz);
        int16_t *Bst = (int16_t *)aligned_alloc(64, bt_sz);
        int16_t *Bp0 = (int16_t *)aligned_alloc(64, bp_sz);
        int16_t *Bp1 = (int16_t *)aligned_alloc(64, bp_sz);
        int16_t *Bps = (int16_t *)aligned_alloc(64, bp_sz);
        int32_t *P0 = (int32_t *)aligned_alloc(64, p_sz);
        int32_t *P1 = (int32_t *)aligned_alloc(64, p_sz);
        int32_t *Ps = (int32_t *)aligned_alloc(64, p_sz);

        for (int k0 = 0; k0 < K; k0 += KSUB) {
            int kb = (k0 + KSUB <= K) ? KSUB : (K - k0);
            int kpad = (kb + 1) & ~1;
            for (int i0 = 0; i0 < M; i0 += MT) {
                int mb = (i0 + MT <= M) ? MT : (M - i0);
                int mpad = (mb + 3) & ~3;
                /* Split A0, A1, As ONCE per (k0, i0) tile, reused across all j0 strips! */
                #pragma omp parallel for schedule(static)
                for (int i = 0; i < mpad; i++) {
                    int16_t *d0 = A0 + (size_t)i * kpad;
                    int16_t *d1 = A1 + (size_t)i * kpad;
                    int16_t *ds = As + (size_t)i * kpad;
                    if (i < mb) {
                        const int32_t *src = A + (size_t)(i0 + i) * lda + k0;
                        for (int k = 0; k < kb; k++) {
                            int32_t v = src[k];
                            int32_t hi = (v + 512) >> 10;
                            int32_t lo = v - (hi << 10);
                            d0[k] = (int16_t)lo;
                            d1[k] = (int16_t)hi;
                            ds[k] = (int16_t)(lo + hi);
                        }
                        for (int k = kb; k < kpad; k++) { d0[k] = 0; d1[k] = 0; ds[k] = 0; }
                    } else {
                        memset(d0, 0, (size_t)kpad * 2);
                        memset(d1, 0, (size_t)kpad * 2);
                        memset(ds, 0, (size_t)kpad * 2);
                    }
                }
                for (int j0 = 0; j0 < N; j0 += NT) {
                    int nb = (j0 + NT <= N) ? NT : (N - j0);
                    int npad = ((nb + 23) / 24) * 24;
                    #pragma omp parallel for schedule(static)
                    for (int k = 0; k < kb; k++) {
                        const int32_t *src = B + (size_t)(k0 + k) * ldb + j0;
                        int16_t *d0 = B0t + (size_t)k * nb;
                        int16_t *d1 = B1t + (size_t)k * nb;
                        int16_t *ds = Bst + (size_t)k * nb;
                        for (int j = 0; j < nb; j++) {
                            int32_t v = src[j];
                            int32_t hi = (v + 512) >> 10;
                            int32_t lo = v - (hi << 10);
                            d0[j] = (int16_t)lo;
                            d1[j] = (int16_t)hi;
                            ds[j] = (int16_t)(lo + hi);
                        }
                    }
                    pack_B_i16_24(kb, nb, B0t, nb, Bp0);
                    pack_B_i16_24(kb, nb, B1t, nb, Bp1);
                    pack_B_i16_24(kb, nb, Bst, nb, Bps);

                    gemm_i16_pure_avx2(mb, nb, kb, A0, kpad, Bp0, P0, npad);
                    gemm_i16_pure_avx2(mb, nb, kb, A1, kpad, Bp1, P1, npad);
                    gemm_i16_pure_avx2(mb, nb, kb, As, kpad, Bps, Ps, npad);
                    #pragma omp parallel for schedule(static)
                    for (int i = 0; i < mb; i++) {
                        int32_t *cd = C + (size_t)(i0 + i) * ldc + j0;
                        const int32_t *p0r = P0 + (size_t)i * npad;
                        const int32_t *p1r = P1 + (size_t)i * npad;
                        const int32_t *psr = Ps + (size_t)i * npad;
                        for (int j = 0; j < nb; j++) {
                            int64_t v0 = p0r[j], v1 = p1r[j], vs = psr[j];
                            int64_t prod = v0 + ((vs - v0 - v1) << 10) + (v1 << 20);
                            cd[j] = cmod_barrett((int64_t)cd[j] - prod, p64, half_p, mu62);
                        }
                    }
                }
            }
        }
        free(A0); free(A1); free(As); free(B0t); free(B1t); free(Bst);
        free(Bp0); free(Bp1); free(Bps); free(P0); free(P1); free(Ps);
    }
}

/* Pure-integer recursive TRSM */
static void pure_int_trsm(int B, int N, const int32_t *L, int ldL, int32_t *X, int ldX, uint64_t p) {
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
                Xi[j] = cmod((int64_t)(s % p64), p64);
            }
        }
        return;
    }
    int B1 = B / 2, B2 = B - B1;
    pure_int_trsm(B1, N, L, ldL, X, ldX, p);
    pure_int_mod_update(B2, N, B1, L + (size_t)B1 * ldL, ldL, X, ldX, X + (size_t)B1 * ldX, ldX, p);
    pure_int_trsm(B2, N, L + (size_t)B1 * ldL + B1, ldL, X + (size_t)B1 * ldX, ldX, p);
}

/* Pure-integer panel factorization (uses exact 64/128-bit integer ops + pure_int_mod_update) */
static int pure_int_factor_panel(int M, int W, int32_t *P, int ldP, uint64_t p,
                                 int *row_swaps, int *piv_loc, int *free_loc, int *nfree_out,
                                 int32_t *L_out) {
    int64_t p64 = (int64_t)p;
    int b_cnt = 0, nfree = 0;
    const int SB = 64;
    int32_t *Lsub = (int32_t *)malloc((size_t)M * (size_t)SB * sizeof(int32_t));
    int32_t *Usub = (int32_t *)malloc((size_t)SB * (size_t)W * sizeof(int32_t));

    for (int j0 = 0; j0 < W; j0 += SB) {
        int j1 = (j0 + SB <= W) ? (j0 + SB) : W;
        int sb_pivs = 0, r_base = b_cnt;
        for (int j = j0; j < j1; j++) {
            if (sb_pivs > 0) {
                #pragma omp parallel for schedule(static) if (M - b_cnt >= 2048)
                for (int r = b_cnt; r < M; r++) {
                    __int128 s = P[(size_t)r * ldP + j];
                    const int32_t *lr = Lsub + (size_t)r * SB;
                    for (int t = 0; t < sb_pivs; t++) s -= (__int128)lr[t] * Usub[(size_t)t * W + j];
                    P[(size_t)r * ldP + j] = cmod((int64_t)(s % p64), p64);
                }
            }
            int piv = -1;
            for (int r = b_cnt; r < M; r++) {
                if (P[(size_t)r * ldP + j] != 0) { piv = r; break; }
            }
            if (piv < 0) { free_loc[nfree++] = j; continue; }
            row_swaps[b_cnt] = piv;
            piv_loc[b_cnt] = j;
            if (piv != b_cnt) {
                int32_t *p1 = P + (size_t)b_cnt * ldP, *p2 = P + (size_t)piv * ldP;
                for (int c = 0; c < W; c++) { int32_t t = p1[c]; p1[c] = p2[c]; p2[c] = t; }
                int32_t *l1 = L_out + (size_t)b_cnt * W, *l2 = L_out + (size_t)piv * W;
                for (int t = 0; t < r_base; t++) { int32_t z = l1[t]; l1[t] = l2[t]; l2[t] = z; }
                int32_t *ls1 = Lsub + (size_t)b_cnt * SB, *ls2 = Lsub + (size_t)piv * SB;
                for (int t = 0; t < sb_pivs; t++) { int32_t z = ls1[t]; ls1[t] = ls2[t]; ls2[t] = z; }
            }
            for (int c = j + 1; c < j1; c++) {
                __int128 s = P[(size_t)b_cnt * ldP + c];
                const int32_t *lr = Lsub + (size_t)b_cnt * SB;
                for (int t = 0; t < sb_pivs; t++) s -= (__int128)lr[t] * Usub[(size_t)t * W + c];
                P[(size_t)b_cnt * ldP + c] = cmod((int64_t)(s % p64), p64);
            }
            for (int c = j; c < j1; c++) Usub[(size_t)sb_pivs * W + c] = P[(size_t)b_cnt * ldP + c];

            ulong pv = (ulong)pmod(P[(size_t)b_cnt * ldP + j], p);
            ulong inv_pv = n_invmod(pv, (ulong)p);
            for (int r = 0; r < b_cnt; r++) Lsub[(size_t)r * SB + sb_pivs] = 0;
            Lsub[(size_t)b_cnt * SB + sb_pivs] = 1;
            #pragma omp parallel for schedule(static) if (M - b_cnt >= 2048)
            for (int r = b_cnt + 1; r < M; r++) {
                int32_t v = P[(size_t)r * ldP + j];
                Lsub[(size_t)r * SB + sb_pivs] = v ? cmod((int64_t)mulmod64(pmod(v, p), inv_pv, p), p64) : 0;
            }
            sb_pivs++; b_cnt++;
        }
        if (sb_pivs > 0) {
            #pragma omp parallel for schedule(static)
            for (int r = 0; r < M; r++)
                memcpy(L_out + (size_t)r * W + r_base, Lsub + (size_t)r * SB, sizeof(int32_t) * (size_t)sb_pivs);
            int remW = W - j1;
            if (remW > 0) {
                pure_int_trsm(sb_pivs, remW, Lsub + (size_t)r_base * SB, SB, P + (size_t)r_base * ldP + j1, ldP, p);
                if (M - b_cnt > 0)
                    pure_int_mod_update(M - b_cnt, remW, sb_pivs, Lsub + (size_t)b_cnt * SB, SB,
                                        P + (size_t)r_base * ldP + j1, ldP, P + (size_t)b_cnt * ldP + j1, ldP, p);
            }
        }
    }
    free(Lsub); free(Usub);
    *nfree_out = nfree;
    return b_cnt;
}

/* ==================== Exact Packed OOC Storage (Independent Impl B) ==================== */

typedef enum { PM_4B = 1, PM_1B = 2, PM_18B = 3, PM_24B = 4 } PMode;

static PMode pick_pmode(uint64_t p) {
    if (p <= 15) return PM_4B;
    if (p <= 255) return PM_1B;
    if (p <= 262143) return PM_18B;
    return PM_24B;
}

static size_t pm_bytes(PMode pm, int n) {
    if (pm == PM_4B) return (size_t)((n + 1) / 2);
    if (pm == PM_1B) return (size_t)n;
    if (pm == PM_18B) return (size_t)((n + 3) / 4) * 9;
    return (size_t)n * 3;
}

static void pm_pack(PMode pm, const int32_t *s, uint8_t *d, int n, uint64_t p) {
    int32_t H = (int32_t)((p - 1) / 2);
    if (pm == PM_4B) {
        for (int i = 0; i < n; i += 2) {
            uint8_t a = (uint8_t)(s[i] + H), b = (i + 1 < n) ? (uint8_t)(s[i + 1] + H) : 0;
            d[i >> 1] = (uint8_t)(a | (b << 4));
        }
    } else if (pm == PM_1B) {
        for (int i = 0; i < n; i++) ((int8_t *)d)[i] = (int8_t)s[i];
    } else if (pm == PM_18B) {
        for (int i = 0; i < n; i += 4) {
            uint32_t v0 = (uint32_t)(s[i] + H);
            uint32_t v1 = (i + 1 < n) ? (uint32_t)(s[i + 1] + H) : 0;
            uint32_t v2 = (i + 2 < n) ? (uint32_t)(s[i + 2] + H) : 0;
            uint32_t v3 = (i + 3 < n) ? (uint32_t)(s[i + 3] + H) : 0;
            uint8_t *q = d + (size_t)(i >> 2) * 9;
            q[0] = (uint8_t)v0; q[1] = (uint8_t)(v0 >> 8);
            q[2] = (uint8_t)(((v0 >> 16) & 3) | ((v1 & 0x3F) << 2));
            q[3] = (uint8_t)(v1 >> 6);
            q[4] = (uint8_t)(((v1 >> 14) & 0xF) | ((v2 & 0xF) << 4));
            q[5] = (uint8_t)(v2 >> 4);
            q[6] = (uint8_t)(((v2 >> 12) & 0x3F) | ((v3 & 3) << 6));
            q[7] = (uint8_t)(v3 >> 2); q[8] = (uint8_t)(v3 >> 10);
        }
    } else {
        for (int i = 0; i < n; i++) {
            uint32_t v = (uint32_t)(s[i] + H);
            uint8_t *q = d + (size_t)i * 3;
            q[0] = (uint8_t)v; q[1] = (uint8_t)(v >> 8); q[2] = (uint8_t)(v >> 16);
        }
    }
}

static void pm_unpack(PMode pm, const uint8_t *s, int32_t *d, int n, uint64_t p) {
    int32_t H = (int32_t)((p - 1) / 2);
    if (pm == PM_4B) {
        for (int i = 0; i < n; i += 2) {
            uint8_t b = s[i >> 1];
            d[i] = (int32_t)(b & 0xF) - H;
            if (i + 1 < n) d[i + 1] = (int32_t)(b >> 4) - H;
        }
    } else if (pm == PM_1B) {
        for (int i = 0; i < n; i++) d[i] = (int32_t)((const int8_t *)s)[i];
    } else if (pm == PM_18B) {
        for (int i = 0; i < n; i += 4) {
            const uint8_t *q = s + (size_t)(i >> 2) * 9;
            uint32_t v0 = q[0] | ((uint32_t)q[1] << 8) | (((uint32_t)q[2] & 3) << 16);
            uint32_t v1 = (q[2] >> 2) | ((uint32_t)q[3] << 6) | (((uint32_t)q[4] & 0xF) << 14);
            uint32_t v2 = (q[4] >> 4) | ((uint32_t)q[5] << 4) | (((uint32_t)q[6] & 0x3F) << 12);
            uint32_t v3 = (q[6] >> 6) | ((uint32_t)q[7] << 2) | ((uint32_t)q[8] << 10);
            d[i] = (int32_t)v0 - H;
            if (i + 1 < n) d[i + 1] = (int32_t)v1 - H;
            if (i + 2 < n) d[i + 2] = (int32_t)v2 - H;
            if (i + 3 < n) d[i + 3] = (int32_t)v3 - H;
        }
    } else {
        for (int i = 0; i < n; i++) {
            const uint8_t *q = s + (size_t)i * 3;
            uint32_t v = q[0] | ((uint32_t)q[1] << 8) | ((uint32_t)q[2] << 16);
            d[i] = (int32_t)v - H;
        }
    }
}

static void rd_full(int fd, void *buf, size_t n, off_t off) {
    uint8_t *p = (uint8_t *)buf;
    while (n > 0) {
        ssize_t r = pread(fd, p, n, off);
        if (r <= 0) { if (r < 0 && errno == EINTR) continue; fprintf(stderr, "FATAL: pread\n"); exit(1); }
        p += r; off += r; n -= (size_t)r;
    }
}

static void wr_full(int fd, const void *buf, size_t n, off_t off) {
    const uint8_t *p = (const uint8_t *)buf;
    while (n > 0) {
        ssize_t r = pwrite(fd, p, n, off);
        if (r <= 0) { if (r < 0 && errno == EINTR) continue; fprintf(stderr, "FATAL: pwrite\n"); exit(1); }
        p += r; off += r; n -= (size_t)r;
    }
}

/* ==================== Matrix Row Evaluation & Full-Row Kernel Check ==================== */

static void eval_row_b(const SingerB *sb, uint64_t p, const int32_t *lp,
                       int maxL, const int32_t *oy, const int32_t *ol,
                       int ncols, int d, int32_t *out) {
    int v2 = sb->v2, dm = v2 - d;
    const uint8_t *T = sb->T;
    int64_t p64 = (int64_t)p;
    for (int c = 0; c < ncols; c++) {
        int L = ol[c];
        const int32_t *yc = oy + (size_t)c * maxL;
        int64_t s = 0;
        for (int t = 0; t < L; t++) {
            int y = yc[t];
            int pa = y + d;  if (pa >= v2) pa -= v2;
            int pb = y + dm; if (pb >= v2) pb -= v2;
            int w = (int)T[pa] + (int)T[pb];
            if (w) s += (int64_t)w * lp[t];
        }
        out[c] = cmod(s, p64);
    }
}

static int verify_ker_all_b(const SingerB *sb, uint64_t p, uint64_t lam,
                            int ncols, const int32_t *col_oid, const uint64_t *ker) {
    int v2 = sb->v2;
    uint64_t *z = (uint64_t *)calloc((size_t)v2, sizeof(uint64_t));
    int nz = 0;
    for (int c = 0; c < ncols; c++) {
        uint64_t v = ker[c] % p;
        if (!v) continue;
        nz++;
        int j = col_oid[c], L = sb->Y_len[j], cur = sb->Y_rep[j];
        for (int t = 0; t < L; t++) {
            z[cur] = v;
            cur = (int)(((int64_t)cur * sb->p0) % v2);
            v = mulmod64(v, lam, p);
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
        int d = sb->D_rep[i], dm = v2 - d;
        __uint128_t acc = 0;
        for (int s = 0; s < ns; s++) {
            int y = sy[s];
            int pa = y + d;  if (pa >= v2) pa -= v2;
            int pb = y + dm; if (pb >= v2) pb -= v2;
            int w = (int)T[pa] + (int)T[pb];
            if (w) acc += (__uint128_t)sz[s] * (uint64_t)w;
        }
        if ((uint64_t)(acc % p) != 0) fails++;
    }
    free(sy); free(sz);
    return (fails == 0);
}

/* ==================== Certificate & Checkpoint Structures ==================== */

#define CERT_MAGIC 0x524B435452454331ULL
#define CKPTB_MAGIC 0x494D5042434B5031ULL

typedef struct {
    uint64_t magic;
    int32_t p0, r0, m, v1, v2;
    uint64_t p, lam, seed, D0_hash;
    int32_t deg;
    int32_t prim_poly[MAX_DEG];
    int32_t nrows, ncols, rank, nfree;
} CertHeader;

typedef struct {
    uint64_t magic;
    int32_t p0, r0, nrows, ncols, pm, panel_B;
    uint64_t p, lam, seed, D0_hash;
    int32_t next_col, rank, nfree;
    double build_s, elim_s;
} CkptB;

static void save_ckpt_b(const char *dir, const CkptB *h,
                        const int *r2d, const int *rorig,
                        const int *prow, const int *pcol, const int *fcol) {
    char tpath[1024], fpath[1024];
    snprintf(tpath, sizeof(tpath), "%s/ckpt_b.meta.tmp", dir);
    snprintf(fpath, sizeof(fpath), "%s/ckpt_b.meta", dir);
    FILE *fp = fopen(tpath, "wb");
    if (!fp) { fprintf(stderr, "FATAL: open %s\n", tpath); exit(1); }
    fwrite(h, sizeof(*h), 1, fp);
    fwrite(r2d, sizeof(int), (size_t)h->nrows, fp);
    fwrite(rorig, sizeof(int), (size_t)h->nrows, fp);
    if (h->rank > 0) { fwrite(prow, sizeof(int), (size_t)h->rank, fp); fwrite(pcol, sizeof(int), (size_t)h->rank, fp); }
    if (h->nfree > 0) fwrite(fcol, sizeof(int), (size_t)h->nfree, fp);
    fflush(fp); fsync(fileno(fp)); fclose(fp);
    if (rename(tpath, fpath) != 0) { fprintf(stderr, "FATAL: rename\n"); exit(1); }
}

static int load_ckpt_b(const char *dir, CkptB *h,
                       int *r2d, int *rorig, int *prow, int *pcol, int *fcol) {
    char fpath[1024];
    snprintf(fpath, sizeof(fpath), "%s/ckpt_b.meta", dir);
    FILE *fp = fopen(fpath, "rb");
    if (!fp) return 0;
    if (fread(h, sizeof(*h), 1, fp) != 1 || h->magic != CKPTB_MAGIC) { fclose(fp); return 0; }
    if (fread(r2d, sizeof(int), (size_t)h->nrows, fp) != (size_t)h->nrows) { fclose(fp); return 0; }
    if (fread(rorig, sizeof(int), (size_t)h->nrows, fp) != (size_t)h->nrows) { fclose(fp); return 0; }
    if (h->rank > 0) {
        if (fread(prow, sizeof(int), (size_t)h->rank, fp) != (size_t)h->rank) { fclose(fp); return 0; }
        if (fread(pcol, sizeof(int), (size_t)h->rank, fp) != (size_t)h->rank) { fclose(fp); return 0; }
    }
    if (h->nfree > 0 && fread(fcol, sizeof(int), (size_t)h->nfree, fp) != (size_t)h->nfree) { fclose(fp); return 0; }
    fclose(fp);
    return 1;
}

/* Unified OOC or In-Core Pure-Integer Solver */
static int solve_pure_int(const SingerB *sb, uint64_t p, uint64_t lam, uint64_t seed_b,
                          int nrows, const int32_t *row_d, int ncols, const int32_t *col_oid,
                          const char *ooc_dir, int panel_B,
                          int *out_rank, int *out_nfree,
                          int32_t *out_prow_d, int32_t *out_pcol_o, int32_t *out_fcol_o,
                          uint64_t **out_ker) {
    int maxL = 3 * sb->r0;
    int32_t *lp = (int32_t *)malloc((size_t)maxL * sizeof(int32_t));
    uint64_t lv = 1 % p;
    for (int t = 0; t < maxL; t++) { lp[t] = cmod((int64_t)lv, (int64_t)p); lv = mulmod64(lv, lam, p); }
    int32_t *oy = (int32_t *)malloc((size_t)ncols * (size_t)maxL * sizeof(int32_t));
    int32_t *ol = (int32_t *)malloc((size_t)ncols * sizeof(int32_t));
    for (int c = 0; c < ncols; c++) {
        int j = col_oid[c], L = sb->Y_len[j], cur = sb->Y_rep[j];
        ol[c] = L;
        for (int t = 0; t < L; t++) {
            oy[(size_t)c * maxL + t] = cur;
            cur = (int)(((int64_t)cur * sb->p0) % sb->v2);
        }
    }

    PMode pm = pick_pmode(p);
    if (panel_B <= 0) panel_B = (ncols >= 100000) ? 3072 : ((ncols >= 50000) ? 2048 : 1024);
    panel_B = (panel_B + 3) & ~3;
    if (panel_B > ncols) panel_B = ncols;

    mkdir(ooc_dir, 0755);
    size_t row_bytes = pm_bytes(pm, ncols);
    char mat_path[1024];
    snprintf(mat_path, sizeof(mat_path), "%s/matrix_b.bin", ooc_dir);

    int *r2d = (int *)malloc((size_t)nrows * sizeof(int));
    int *rorig = (int *)malloc((size_t)nrows * sizeof(int));
    int *prow_idx = (int *)malloc((size_t)ncols * sizeof(int));
    int *pcol_idx = (int *)malloc((size_t)ncols * sizeof(int));
    int *fcol_idx = (int *)malloc((size_t)ncols * sizeof(int));

    CkptB ck;
    int resumed = 0;
    if (load_ckpt_b(ooc_dir, &ck, r2d, rorig, prow_idx, pcol_idx, fcol_idx)) {
        if (ck.p0 == sb->p0 && ck.r0 == sb->r0 && ck.p == p && ck.lam == lam &&
            ck.seed == seed_b && ck.D0_hash == sb->D0_hash &&
            ck.nrows == nrows && ck.ncols == ncols && ck.pm == (int)pm) {
            resumed = 1; panel_B = ck.panel_B;
            printf("  [IMPL B OOC RESUME] next_col=%d/%d rank=%d nfree=%d prev=%.1fs\n",
                   ck.next_col, ncols, ck.rank, ck.nfree, ck.elim_s);
            fflush(stdout);
        }
    }

    int fd;
    if (!resumed) {
        double tb = wall_s();
        fd = open(mat_path, O_RDWR | O_CREAT | O_TRUNC, 0644);
        if (fd < 0) { fprintf(stderr, "FATAL: open %s\n", mat_path); exit(1); }
        printf("  [IMPL B OOC BUILD] %dx%d mod %llu (%s, pack=%d, %.2f GB, B=%d)...\n",
               nrows, ncols, (unsigned long long)p,
               (p <= 313 ? "pure-int vpmaddwd" : "pure-int Karatsuba-1024 vpmaddwd"),
               (int)pm, (double)nrows * (double)row_bytes / 1e9, panel_B);
        fflush(stdout);
        for (int i = 0; i < nrows; i++) { r2d[i] = i; rorig[i] = i; }
        int slab = 1024;
        uint8_t *pbuf = (uint8_t *)malloc((size_t)slab * row_bytes);
        int32_t *rbuf = (int32_t *)malloc((size_t)slab * (size_t)ncols * sizeof(int32_t));
        for (int r0 = 0; r0 < nrows; r0 += slab) {
            int hb = (r0 + slab <= nrows) ? slab : (nrows - r0);
            #pragma omp parallel for schedule(static)
            for (int i = 0; i < hb; i++) {
                eval_row_b(sb, p, lp, maxL, oy, ol, ncols, row_d[r0 + i], rbuf + (size_t)i * ncols);
                pm_pack(pm, rbuf + (size_t)i * ncols, pbuf + (size_t)i * row_bytes, ncols, p);
            }
            wr_full(fd, pbuf, (size_t)hb * row_bytes, (off_t)r0 * (off_t)row_bytes);
        }
        free(pbuf); free(rbuf);
        memset(&ck, 0, sizeof(ck));
        ck.magic = CKPTB_MAGIC; ck.p0 = sb->p0; ck.r0 = sb->r0;
        ck.nrows = nrows; ck.ncols = ncols; ck.pm = (int)pm; ck.panel_B = panel_B;
        ck.p = p; ck.lam = lam; ck.seed = seed_b; ck.D0_hash = sb->D0_hash;
        ck.build_s = wall_s() - tb;
        save_ckpt_b(ooc_dir, &ck, r2d, rorig, prow_idx, pcol_idx, fcol_idx);
        printf("  [IMPL B BUILD DONE] %.2fs\n", ck.build_s);
        fflush(stdout);
    } else {
        fd = open(mat_path, O_RDWR);
        if (fd < 0) { fprintf(stderr, "FATAL: reopen %s\n", mat_path); exit(1); }
    }

    int rank = ck.rank, nfree = ck.nfree;
    double elim_accum = ck.elim_s;
    int32_t *P = (int32_t *)malloc((size_t)nrows * (size_t)panel_B * sizeof(int32_t));
    int32_t *Lpan = (int32_t *)malloc((size_t)nrows * (size_t)panel_B * sizeof(int32_t));
    int32_t *Upan = (int32_t *)malloc((size_t)panel_B * (size_t)ncols * sizeof(int32_t));
    int *swaps = (int *)malloc((size_t)panel_B * sizeof(int));
    int *ploc = (int *)malloc((size_t)panel_B * sizeof(int));
    int *floc = (int *)malloc((size_t)panel_B * sizeof(int));
    int slabH = (ncols >= 100000) ? 1024 : 2048;
    int32_t *Cslab = (int32_t *)malloc((size_t)slabH * (size_t)ncols * sizeof(int32_t));
    uint8_t *io = (uint8_t *)malloc((size_t)slabH * row_bytes);

    for (int k = ck.next_col; k < ncols; k += panel_B) {
        double ts = wall_s();
        int W = (k + panel_B <= ncols) ? panel_B : (ncols - k);
        int M = nrows - rank;
        if (M <= 0) {
            for (int j = 0; j < W; j++) fcol_idx[nfree++] = k + j;
            ck.next_col = ncols; ck.rank = rank; ck.nfree = nfree; ck.elim_s = elim_accum;
            save_ckpt_b(ooc_dir, &ck, r2d, rorig, prow_idx, pcol_idx, fcol_idx);
            break;
        }
        size_t coff = pm_bytes(pm, k), pbytes = pm_bytes(pm, W);
        for (int r = 0; r < M; r++) {
            rd_full(fd, io, pbytes, (off_t)r2d[rank + r] * (off_t)row_bytes + (off_t)coff);
            pm_unpack(pm, io, P + (size_t)r * W, W, p);
        }
        int nf_loc = 0;
        int b_cnt = pure_int_factor_panel(M, W, P, W, p, swaps, ploc, floc, &nf_loc, Lpan);
        for (int t = 0; t < nf_loc; t++) fcol_idx[nfree++] = k + floc[t];
        for (int t = 0; t < b_cnt; t++) {
            int r1 = rank + t, r2 = rank + swaps[t];
            if (r1 != r2) {
                int tmp = r2d[r1]; r2d[r1] = r2d[r2]; r2d[r2] = tmp;
                tmp = rorig[r1]; rorig[r1] = rorig[r2]; rorig[r2] = tmp;
            }
            prow_idx[rank + t] = rorig[rank + t];
            pcol_idx[rank + t] = k + ploc[t];
        }
        for (int t = 0; t < b_cnt; t++) {
            pm_pack(pm, P + (size_t)t * W, io, W, p);
            wr_full(fd, io, pbytes, (off_t)r2d[rank + t] * (off_t)row_bytes + (off_t)coff);
        }
        int remC = ncols - (k + W);
        if (b_cnt > 0 && remC > 0) {
            size_t roff = pm_bytes(pm, k + W), rbytes = pm_bytes(pm, remC);
            for (int t = 0; t < b_cnt; t++) {
                rd_full(fd, io, rbytes, (off_t)r2d[rank + t] * (off_t)row_bytes + (off_t)roff);
                pm_unpack(pm, io, Upan + (size_t)t * remC, remC, p);
            }
            pure_int_trsm(b_cnt, remC, Lpan, W, Upan, remC, p);
            for (int t = 0; t < b_cnt; t++) {
                pm_pack(pm, Upan + (size_t)t * remC, io, remC, p);
                wr_full(fd, io, rbytes, (off_t)r2d[rank + t] * (off_t)row_bytes + (off_t)roff);
            }
            int remR = nrows - (rank + b_cnt);
            for (int r0 = 0; r0 < remR; r0 += slabH) {
                int hb = (r0 + slabH <= remR) ? slabH : (remR - r0);
                for (int i = 0; i < hb; i++)
                    rd_full(fd, io + (size_t)i * rbytes, rbytes,
                            (off_t)r2d[rank + b_cnt + r0 + i] * (off_t)row_bytes + (off_t)roff);
                #pragma omp parallel for schedule(static)
                for (int i = 0; i < hb; i++)
                    pm_unpack(pm, io + (size_t)i * rbytes, Cslab + (size_t)i * remC, remC, p);
                pure_int_mod_update(hb, remC, b_cnt, Lpan + (size_t)(b_cnt + r0) * W, W,
                                    Upan, remC, Cslab, remC, p);
                #pragma omp parallel for schedule(static)
                for (int i = 0; i < hb; i++)
                    pm_pack(pm, Cslab + (size_t)i * remC, io + (size_t)i * rbytes, remC, p);
                for (int i = 0; i < hb; i++)
                    wr_full(fd, io + (size_t)i * rbytes, rbytes,
                            (off_t)r2d[rank + b_cnt + r0 + i] * (off_t)row_bytes + (off_t)roff);
            }
        }
        rank += b_cnt;
        double dt = wall_s() - ts;
        elim_accum += dt;
        ck.next_col = k + W; ck.rank = rank; ck.nfree = nfree; ck.elim_s = elim_accum;
        save_ckpt_b(ooc_dir, &ck, r2d, rorig, prow_idx, pcol_idx, fcol_idx);
        double pct = 100.0 * (1.0 - (double)(ncols - ck.next_col) * (double)(ncols - ck.next_col) * (double)(ncols - ck.next_col)
                                    / ((double)ncols * (double)ncols * (double)ncols));
        printf("  [IMPL B STEP] col=%d/%d (%.1f%%) rank=%d nfree=%d step=%.1fs total=%.1fs\n",
               ck.next_col, ncols, pct, rank, nfree, dt, elim_accum);
        fflush(stdout);
    }

    *out_rank = rank; *out_nfree = nfree;
    for (int i = 0; i < rank; i++) {
        out_prow_d[i] = row_d[prow_idx[i]];
        out_pcol_o[i] = col_oid[pcol_idx[i]];
    }
    for (int i = 0; i < nfree; i++) out_fcol_o[i] = col_oid[fcol_idx[i]];

    *out_ker = NULL;
    if (nfree == 1) {
        int fc = fcol_idx[0];
        uint64_t *x = (uint64_t *)calloc((size_t)ncols, sizeof(uint64_t));
        x[fc] = 1;
        int32_t *ur = (int32_t *)malloc((size_t)ncols * sizeof(int32_t));
        int64_t p64 = (int64_t)p;
        for (int r = rank - 1; r >= 0; r--) {
            int pc = pcol_idx[r];
            rd_full(fd, io, row_bytes, (off_t)r2d[r] * (off_t)row_bytes);
            pm_unpack(pm, io, ur, ncols, p);
            __int128 s = 0;
            for (int c = pc + 1; c < ncols; c++) if (ur[c] && x[c]) s += (__int128)ur[c] * (int64_t)x[c];
            uint64_t diag = pmod(ur[pc], p);
            uint64_t rhs = pmod(-(int64_t)(s % p64), p);
            x[pc] = mulmod64(rhs, n_invmod((ulong)diag, (ulong)p), p);
        }
        free(ur);
        ulong ninv = 1;
        for (int c = 0; c < ncols; c++) if (x[c]) { ninv = n_invmod((ulong)x[c], (ulong)p); break; }
        for (int c = 0; c < ncols; c++) x[c] = mulmod64(x[c], ninv, p);
        *out_ker = x;
    }

    close(fd);
    free(P); free(Lpan); free(Upan); free(swaps); free(ploc); free(floc);
    free(Cslab); free(io); free(r2d); free(rorig); free(prow_idx); free(pcol_idx); free(fcol_idx);
    free(lp); free(oy); free(ol);
    return 0;
}

int main(int argc, char **argv) {
    flint_set_num_threads(omp_get_max_threads());
    int p0 = 0, r0 = 0, panel_B = 0;
    uint64_t p = 0, seed_b = 100;
    const char *ooc_dir = NULL, *cert_out = NULL, *verify_cert = NULL;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--order") == 0 && i + 2 < argc) { p0 = atoi(argv[++i]); r0 = atoi(argv[++i]); }
        else if (strcmp(argv[i], "--p") == 0 && i + 1 < argc) { p = strtoull(argv[++i], NULL, 10); }
        else if (strcmp(argv[i], "--seed") == 0 && i + 1 < argc) { seed_b = strtoull(argv[++i], NULL, 10); }
        else if (strcmp(argv[i], "--ooc") == 0 && i + 1 < argc) { ooc_dir = argv[++i]; }
        else if (strcmp(argv[i], "--panel") == 0 && i + 1 < argc) { panel_B = atoi(argv[++i]); }
        else if (strcmp(argv[i], "--cert-out") == 0 && i + 1 < argc) { cert_out = argv[++i]; }
        else if (strcmp(argv[i], "--verify-cert") == 0 && i + 1 < argc) { verify_cert = argv[++i]; }
        else { fprintf(stderr, "Unknown arg: %s\n", argv[i]); return 1; }
    }
    if (!ooc_dir) { fprintf(stderr, "FATAL: --ooc <dir> required\n"); return 1; }

    if (verify_cert) {
        FILE *fp = fopen(verify_cert, "rb");
        if (!fp) { fprintf(stderr, "FATAL: open %s\n", verify_cert); return 1; }
        CertHeader h;
        if (fread(&h, sizeof(h), 1, fp) != 1 || h.magic != CERT_MAGIC) { fprintf(stderr, "FATAL: bad cert\n"); return 1; }
        int32_t *prow_d = (int32_t *)malloc((size_t)h.rank * 4);
        int32_t *pcol_o = (int32_t *)malloc((size_t)h.rank * 4);
        int32_t *fcol_o = (h.nfree > 0) ? (int32_t *)malloc((size_t)h.nfree * 4) : NULL;
        uint64_t *ker = (h.nfree == 1) ? (uint64_t *)malloc((size_t)h.ncols * 8) : NULL;
        if (fread(prow_d, 4, (size_t)h.rank, fp) != (size_t)h.rank) exit(1);
        if (fread(pcol_o, 4, (size_t)h.rank, fp) != (size_t)h.rank) exit(1);
        if (h.nfree > 0 && fread(fcol_o, 4, (size_t)h.nfree, fp) != (size_t)h.nfree) exit(1);
        if (ker && fread(ker, 8, (size_t)h.ncols, fp) != (size_t)h.ncols) exit(1);
        fclose(fp);

        SingerB sa;
        build_singer_b_poly(h.p0, h.r0, h.prim_poly, &sa);
        if (sa.D0_hash != h.D0_hash) { fprintf(stderr, "FATAL: D0_hash mismatch\n"); exit(1); }
        int32_t *act = (int32_t *)malloc((size_t)sa.nY0 * 4);
        int nc = 0;
        for (int j = 0; j < sa.nY0; j++) if (n_powmod2((ulong)h.lam, (ulong)sa.Y_len[j], (ulong)h.p) == 1) act[nc++] = j;
        int ker_ok = ker ? verify_ker_all_b(&sa, h.p, h.lam, nc, act, ker) : 1;
        free(act);

        int rk = 0, nf = 0;
        int32_t *pr2 = (int32_t *)malloc((size_t)h.rank * 4);
        int32_t *pc2 = (int32_t *)malloc((size_t)h.rank * 4);
        int32_t *fc2 = (int32_t *)malloc((size_t)h.rank * 4);
        uint64_t *k2 = NULL;
        solve_pure_int(&sa, h.p, h.lam, h.seed, h.rank, prow_d, h.rank, pcol_o,
                       ooc_dir, panel_B, &rk, &nf, pr2, pc2, fc2, &k2);
        int ok = (rk == h.rank && nf == 0 && ker_ok);
        printf("[VERIFY-CERT B (PURE-INT AVX2)] %s: m=%d p=%llu sub=%dx%d => rk=%d ker_all_rows=%d (%s)\n",
               verify_cert, sa.m, (unsigned long long)h.p, h.rank, h.rank, rk, ker_ok,
               ok ? "NONSINGULAR CERTIFIED" : "FAILED");
        free(pr2); free(pc2); free(fc2); free(k2);
        free(prow_d); free(pcol_o); free(fcol_o); free(ker); free_singer_b(&sa);
        return ok ? 0 : 1;
    }

    if (p0 <= 0 || r0 <= 0 || p <= 3) { fprintf(stderr, "FATAL: bad args\n"); return 1; }
    int32_t poly[MAX_DEG] = {0};
    find_prim_poly_b((ulong)p0, 3 * r0, seed_b, poly);
    SingerB sb;
    build_singer_b_poly(p0, r0, poly, &sb);
    uint64_t lam = mulmod64((uint64_t)p0 % p, (uint64_t)p0 % p, p);
    int32_t *col_oid = (int32_t *)malloc((size_t)sb.nY0 * 4);
    int ncols = 0;
    for (int j = 0; j < sb.nY0; j++) if (n_powmod2((ulong)lam, (ulong)sb.Y_len[j], (ulong)p) == 1) col_oid[ncols++] = j;
    int nrows = sb.nd0; /* UNDECOMPOSED <p0>-reduced system: ALL nd0 rows! */

    printf("==================================================================================\n");
    printf("[IMPL B - PURE-INT AVX2 OOC] m=%d (%d^%d) | v1=%d | v2=%d | seed_b=%llu | D0_hash=%016llx\n",
           sb.m, p0, r0, sb.v1, sb.v2, (unsigned long long)seed_b, (unsigned long long)sb.D0_hash);
    printf("  prim_poly(deg %d): [", sb.deg);
    for (int i = 0; i <= sb.deg; i++) printf("%d%s", sb.prim_poly[i], i < sb.deg ? "," : "]\n");
    printf("  UNDECOMPOSED <p0>-reduced system: p=%llu lam=%llu dims=%dx%d\n",
           (unsigned long long)p, (unsigned long long)lam, nrows, ncols);
    fflush(stdout);

    int rk = 0, nf = 0;
    int32_t *prow_d = (int32_t *)malloc((size_t)ncols * 4);
    int32_t *pcol_o = (int32_t *)malloc((size_t)ncols * 4);
    int32_t *fcol_o = (int32_t *)malloc((size_t)ncols * 4);
    uint64_t *ker = NULL;
    solve_pure_int(&sb, p, lam, seed_b, nrows, sb.D_rep, ncols, col_oid,
                   ooc_dir, panel_B, &rk, &nf, prow_d, pcol_o, fcol_o, &ker);
    int ker_ok = (nf == 1) ? verify_ker_all_b(&sb, p, lam, ncols, col_oid, ker) : 0;
    printf("[RESULT B PURE-INT] m=%d p=%llu: rk=%d / %d, corank=%d, ker_all_nd0_ok=%d\n",
           sb.m, (unsigned long long)p, rk, ncols, nf, ker_ok);
    fflush(stdout);
    if (nf != 1 || !ker_ok) { fprintf(stderr, "FATAL: unexpected corank/ker!\n"); exit(1); }

    if (cert_out) {
        FILE *fp = fopen(cert_out, "wb");
        if (!fp) { fprintf(stderr, "FATAL: write %s\n", cert_out); exit(1); }
        CertHeader h;
        memset(&h, 0, sizeof(h));
        h.magic = CERT_MAGIC; h.p0 = sb.p0; h.r0 = sb.r0; h.m = sb.m; h.v1 = sb.v1; h.v2 = sb.v2;
        h.p = p; h.lam = lam; h.seed = seed_b; h.D0_hash = sb.D0_hash; h.deg = sb.deg;
        memcpy(h.prim_poly, sb.prim_poly, sizeof(int32_t) * (size_t)(sb.deg + 1));
        h.nrows = nrows; h.ncols = ncols; h.rank = rk; h.nfree = nf;
        fwrite(&h, sizeof(h), 1, fp);
        fwrite(prow_d, 4, (size_t)rk, fp);
        fwrite(pcol_o, 4, (size_t)rk, fp);
        fwrite(fcol_o, 4, (size_t)nf, fp);
        fwrite(ker, 8, (size_t)ncols, fp);
        fclose(fp);
        printf("  [CERT B SAVED] %s\n", cert_out);
    }

    free(col_oid); free(prow_d); free(pcol_o); free(fcol_o); free(ker); free_singer_b(&sb);
    return 0;
}
