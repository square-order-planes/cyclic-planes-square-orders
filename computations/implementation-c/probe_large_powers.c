/*
 * probe_large_powers.c
 *
 * Fast exact probe of the p0-invariant Singer block M^{(p0)}(p0^2) mod p (and mod p^e)
 * for large proper prime powers m = p0^r0 (e.g. 243, 256, 289, 343, 361, 512, 1024)
 * and primes with p^2 | v1 (e.g. 227).
 *
 * Uses exact IEEE-754 float (8-wide AVX2!) when M <= 400 (64*(M-1)^2 < 2^24)
 * and exact IEEE-754 double (4-wide AVX2!) when M > 400 (B*(M-1)^2 < 2^51).
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <omp.h>

static uint64_t mulmod64(uint64_t a, uint64_t b, uint64_t m) {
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

static int64_t extgcd(int64_t a, int64_t b, int64_t *x, int64_t *y) {
    if (b == 0) { *x = 1; *y = 0; return a; }
    int64_t x1, y1;
    int64_t g = extgcd(b, a % b, &x1, &y1);
    *x = y1;
    *y = x1 - (a / b) * y1;
    return g;
}

static uint64_t invmod64(uint64_t a, uint64_t m) {
    int64_t x, y;
    int64_t g = extgcd((int64_t)(a % m), (int64_t)m, &x, &y);
    if (g != 1) { fprintf(stderr, "invmod fail\n"); exit(1); }
    x %= (int64_t)m;
    if (x < 0) x += (int64_t)m;
    return (uint64_t)x;
}

typedef struct { uint64_t p[32]; int e[32]; int nf; } Factors;

static Factors factor_u64(uint64_t n) {
    Factors f; f.nf = 0;
    for (uint64_t d = 2; d * d <= n; d++) {
        if (n % d == 0) {
            int c = 0;
            while (n % d == 0) { n /= d; c++; }
            f.p[f.nf] = d; f.e[f.nf] = c; f.nf++;
        }
    }
    if (n > 1) { f.p[f.nf] = n; f.e[f.nf] = 1; f.nf++; }
    return f;
}

#define MAX_DEG 40

static void poly_mul_mod(const int *a, int da, const int *b, int db,
                         const int *modp, int dm, int p, int *out, int *dout) {
    int tmp[2 * MAX_DEG + 4];
    int len = da + db + 1;
    memset(tmp, 0, sizeof(tmp));
    for (int i = 0; i <= da; i++) {
        if (!a[i]) continue;
        for (int j = 0; j <= db; j++)
            tmp[i + j] = (tmp[i + j] + a[i] * b[j]) % p;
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
    int d = (dm > 0 ? dm - 1 : 0);
    while (d > 0 && tmp[d] == 0) d--;
    for (int i = 0; i <= d; i++) out[i] = tmp[i];
    for (int i = d + 1; i < dm; i++) out[i] = 0;
    *dout = d;
}

static void poly_pow_mod(const int *base, int db, uint64_t exp,
                         const int *modp, int dm, int p, int *out, int *dout) {
    int res[MAX_DEG], b[MAX_DEG], tmp[MAX_DEG];
    memset(res, 0, sizeof(res)); memset(b, 0, sizeof(b));
    res[0] = 1; int dr = 0;
    for (int i = 0; i <= db; i++) b[i] = base[i] % p;
    int dcur = db;
    while (exp > 0) {
        if (exp & 1) {
            int dt;
            poly_mul_mod(res, dr, b, dcur, modp, dm, p, tmp, &dt);
            memcpy(res, tmp, sizeof(int) * dm); dr = dt;
        }
        exp >>= 1;
        if (exp > 0) {
            int dt;
            poly_mul_mod(b, dcur, b, dcur, modp, dm, p, tmp, &dt);
            memcpy(b, tmp, sizeof(int) * dm); dcur = dt;
        }
    }
    memcpy(out, res, sizeof(int) * dm); *dout = dr;
}

static uint64_t rng_state;
static uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    rng_state = x; return x;
}

static void find_primitive_poly(int p, int deg, int *f) {
    uint64_t order = 1;
    for (int i = 0; i < deg; i++) order *= (uint64_t)p;
    order -= 1;
    Factors facs = factor_u64(order);
    rng_state = 987654321ULL + (uint64_t)p * 10007ULL + (uint64_t)deg * 997ULL;
    int xpoly[MAX_DEG] = {0}; xpoly[1] = 1;
    int res[MAX_DEG], dr;
    for (;;) {
        f[0] = 1 + (int)(xorshift64() % (uint64_t)(p - 1));
        for (int i = 1; i < deg; i++) f[i] = (int)(xorshift64() % (uint64_t)p);
        f[deg] = 1;
        poly_pow_mod(xpoly, 1, order, f, deg, p, res, &dr);
        if (!(dr == 0 && res[0] == 1)) continue;
        int ok = 1;
        for (int i = 0; i < facs.nf; i++) {
            poly_pow_mod(xpoly, 1, order / facs.p[i], f, deg, p, res, &dr);
            if (dr == 0 && res[0] == 1) { ok = 0; break; }
        }
        if (ok) return;
    }
}

static void build_singer_pds(int p0, int r0, int *D0, uint8_t *is_D0) {
    int m = 1;
    for (int i = 0; i < r0; i++) m *= p0;
    int v2 = m * m + m + 1;
    int deg = 3 * r0;
    int f[MAX_DEG + 1];
    find_primitive_poly(p0, deg, f);

    int basis_T[MAX_DEG][MAX_DEG];
    memset(basis_T, 0, sizeof(basis_T));
    for (int i = 0; i < deg; i++) {
        int ei[MAX_DEG] = {0}, t1[MAX_DEG] = {0}, t2[MAX_DEG] = {0};
        int d1, d2;
        ei[i] = 1;
        poly_pow_mod(ei, i, (uint64_t)m, f, deg, p0, t1, &d1);
        poly_pow_mod(t1, d1, (uint64_t)m, f, deg, p0, t2, &d2);
        for (int j = 0; j < deg; j++)
            basis_T[i][j] = (ei[j] + t1[j] + t2[j]) % p0;
    }
    int z[MAX_DEG] = {0}; z[0] = 1;
    int cnt = 0;
    for (int k = 0; k < v2; k++) {
        int is_zero = 1;
        for (int col = 0; col < deg; col++) {
            int acc = 0;
            for (int i = 0; i < deg; i++) if (z[i]) acc += z[i] * basis_T[i][col];
            if (acc % p0 != 0) { is_zero = 0; break; }
        }
        if (is_zero) D0[cnt++] = k;
        int top = z[deg - 1];
        for (int i = deg - 1; i >= 1; i--) z[i] = z[i - 1];
        z[0] = 0;
        if (top) {
            for (int i = 0; i < deg; i++) {
                int v = z[i] - (int)(((int64_t)top * f[i]) % p0);
                if (v < 0) v += p0;
                z[i] = v;
            }
        }
    }
    if (cnt != m + 1) { fprintf(stderr, "bad Singer size\n"); exit(1); }
    memset(is_D0, 0, (size_t)v2);
    for (int i = 0; i < cnt; i++) is_D0[D0[i]] = 1;
    if (v2 % 3 == 0 && is_D0[0]) {
        int shift = (!is_D0[v2 / 3]) ? (2 * v2) / 3 : (v2 / 3);
        memset(is_D0, 0, (size_t)v2);
        for (int i = 0; i < cnt; i++) {
            D0[i] = (D0[i] + shift) % v2;
            is_D0[D0[i]] = 1;
        }
    }
    for (int i = 0; i < cnt; i++) {
        if (!is_D0[(int)(((int64_t)p0 * D0[i]) % v2)]) {
            fprintf(stderr, "not p0-fixed\n"); exit(1);
        }
    }
}

/* Exact bit-sliced GF(3) rank */
static int rank_gf3(const uint8_t *mat, int nrows, int ncols) {
    int nwords = (ncols + 63) / 64;
    uint64_t *lo = (uint64_t *)calloc((size_t)nrows * nwords, sizeof(uint64_t));
    uint64_t *hi = (uint64_t *)calloc((size_t)nrows * nwords, sizeof(uint64_t));
    for (int r = 0; r < nrows; r++) {
        uint64_t *rlo = lo + (size_t)r * nwords;
        uint64_t *rhi = hi + (size_t)r * nwords;
        const uint8_t *src = mat + (size_t)r * ncols;
        for (int c = 0; c < ncols; c++) {
            uint8_t v = src[c] % 3;
            if (v == 1) rlo[c >> 6] |= (1ULL << (c & 63));
            else if (v == 2) rhi[c >> 6] |= (1ULL << (c & 63));
        }
    }
    int piv_row = 0;
    for (int col = 0; col < ncols && piv_row < nrows; col++) {
        int w = col >> 6; uint64_t bit = 1ULL << (col & 63);
        int found = -1, val = 0;
        for (int r = piv_row; r < nrows; r++) {
            if (lo[(size_t)r * nwords + w] & bit) { found = r; val = 1; break; }
            if (hi[(size_t)r * nwords + w] & bit) { found = r; val = 2; break; }
        }
        if (found == -1) continue;
        if (found != piv_row) {
            uint64_t *a0 = lo + (size_t)piv_row * nwords, *b0 = lo + (size_t)found * nwords;
            uint64_t *a1 = hi + (size_t)piv_row * nwords, *b1 = hi + (size_t)found * nwords;
            for (int j = w; j < nwords; j++) {
                uint64_t t = a0[j]; a0[j] = b0[j]; b0[j] = t;
                t = a1[j]; a1[j] = b1[j]; b1[j] = t;
            }
        }
        uint64_t *plo = lo + (size_t)piv_row * nwords;
        uint64_t *phi = hi + (size_t)piv_row * nwords;
        if (val == 2) {
            for (int j = w; j < nwords; j++) { uint64_t t = plo[j]; plo[j] = phi[j]; phi[j] = t; }
        }
        #pragma omp parallel for schedule(static) if (nrows - piv_row > 256)
        for (int r = piv_row + 1; r < nrows; r++) {
            uint64_t *rlo = lo + (size_t)r * nwords, *rhi = hi + (size_t)r * nwords;
            if (rlo[w] & bit) {
                for (int j = w; j < nwords; j++) {
                    uint64_t a0 = rlo[j], a1 = rhi[j], b0 = phi[j], b1 = plo[j];
                    uint64_t az = ~(a0 | a1), bz = ~(b0 | b1);
                    rlo[j] = (a0 & bz) | (az & b0) | (a1 & b1);
                    rhi[j] = (a1 & bz) | (az & b1) | (a0 & b0);
                }
            } else if (rhi[w] & bit) {
                for (int j = w; j < nwords; j++) {
                    uint64_t a0 = rlo[j], a1 = rhi[j], b0 = plo[j], b1 = phi[j];
                    uint64_t az = ~(a0 | a1), bz = ~(b0 | b1);
                    rlo[j] = (a0 & bz) | (az & b0) | (a1 & b1);
                    rhi[j] = (a1 & bz) | (az & b1) | (a0 & b0);
                }
            }
        }
        piv_row++;
    }
    free(lo); free(hi);
    return piv_row;
}

/* Exact float panel GE for M <= 400 (8-wide AVX2 FMA!) */
static int elim_mod_M_float(float *A, int nrows, int ncols, uint64_t M, uint64_t p_unit,
                            int *bottom_nonzero) {
    int B = 64;
    if ((double)M * (double)M * 64.0 > 1.2e7) {
        B = (int)(1.2e7 / ((double)M * (double)M));
        if (B < 1) B = 1;
    }
    float *Lbuf = (float *)malloc((size_t)nrows * B * sizeof(float));
    float *Ubuf = (float *)malloc((size_t)B * ncols * sizeof(float));
    int piv_row = 0, col = 0;

    while (col < ncols && piv_row < nrows) {
        int b_cnt = 0;
        int panel_col_start = col;
        while (col < ncols && piv_row < nrows && b_cnt < B) {
            int found = -1;
            for (int r = piv_row; r < nrows; r++) {
                float val = A[(size_t)r * ncols + col];
                const float *lr = Lbuf + (size_t)r * B;
                for (int j = 0; j < b_cnt; j++) val += lr[j] * Ubuf[(size_t)j * ncols + col];
                uint64_t v = ((uint64_t)val) % M;
                A[(size_t)r * ncols + col] = (float)v;
                if (found == -1 && (v % p_unit != 0)) found = r;
            }
            if (found == -1) { col++; continue; }
            if (found != piv_row) {
                float *r1 = A + (size_t)piv_row * ncols, *r2 = A + (size_t)found * ncols;
                for (int c = panel_col_start; c < ncols; c++) { float t = r1[c]; r1[c] = r2[c]; r2[c] = t; }
                float *l1 = Lbuf + (size_t)piv_row * B, *l2 = Lbuf + (size_t)found * B;
                for (int j = 0; j < b_cnt; j++) { float t = l1[j]; l1[j] = l2[j]; l2[j] = t; }
            }
            float *rp = A + (size_t)piv_row * ncols;
            const float *lp = Lbuf + (size_t)piv_row * B;
            uint64_t pv = (uint64_t)rp[col];
            uint64_t inv = invmod64(pv, M);
            rp[col] = 1.0f;
            float *up = Ubuf + (size_t)b_cnt * ncols;
            up[col] = 1.0f;
            for (int c = col + 1; c < ncols; c++) {
                float val = rp[c];
                for (int j = 0; j < b_cnt; j++) val += lp[j] * Ubuf[(size_t)j * ncols + c];
                uint64_t v = ((((uint64_t)val) % M) * inv) % M;
                rp[c] = (float)v; up[c] = (float)v;
            }
            for (int r = piv_row + 1; r < nrows; r++) {
                uint64_t fac = (uint64_t)A[(size_t)r * ncols + col];
                A[(size_t)r * ncols + col] = 0.0f;
                Lbuf[(size_t)r * B + b_cnt] = (float)((fac == 0) ? 0 : (M - fac));
            }
            piv_row++; b_cnt++; col++;
        }
        if (b_cnt > 0 && piv_row < nrows && col < ncols) {
            int rem_cols = ncols - col;
            #pragma omp parallel for schedule(static) if ((nrows - piv_row) > 64 && rem_cols > 64)
            for (int r = piv_row; r < nrows; r++) {
                float *rr = A + (size_t)r * ncols + col;
                const float *lr = Lbuf + (size_t)r * B;
                for (int j = 0; j < b_cnt; j++) {
                    float lval = lr[j];
                    if (lval == 0.0f) continue;
                    const float *uj = Ubuf + (size_t)j * ncols + col;
                    for (int c = 0; c < rem_cols; c++) rr[c] += lval * uj[c];
                }
                for (int c = 0; c < rem_cols; c++) rr[c] = (float)(((uint64_t)rr[c]) % M);
            }
        }
    }
    if (bottom_nonzero) {
        int bnz = 0;
        for (int r = piv_row; r < nrows; r++)
            for (int c = 0; c < ncols; c++)
                if (((uint64_t)A[(size_t)r * ncols + c]) % M != 0) bnz++;
        *bottom_nonzero = bnz;
    }
    free(Lbuf); free(Ubuf);
    return piv_row;
}

/* Exact double panel GE for M <= 10^7 */
static int elim_mod_M_double(double *A, int nrows, int ncols, uint64_t M, uint64_t p_unit,
                             int *bottom_nonzero) {
    double M2 = (double)M * (double)M;
    int B = 64;
    if (M2 * 64.0 > 1.0e15) {
        B = (int)(1.0e15 / M2);
        if (B < 1) B = 1;
    }
    double *Lbuf = (double *)malloc((size_t)nrows * B * sizeof(double));
    double *Ubuf = (double *)malloc((size_t)B * ncols * sizeof(double));
    int piv_row = 0, col = 0;

    while (col < ncols && piv_row < nrows) {
        int b_cnt = 0;
        int panel_col_start = col;
        while (col < ncols && piv_row < nrows && b_cnt < B) {
            int found = -1;
            for (int r = piv_row; r < nrows; r++) {
                double val = A[(size_t)r * ncols + col];
                const double *lr = Lbuf + (size_t)r * B;
                for (int j = 0; j < b_cnt; j++) val += lr[j] * Ubuf[(size_t)j * ncols + col];
                uint64_t v = ((uint64_t)val) % M;
                A[(size_t)r * ncols + col] = (double)v;
                if (found == -1 && (v % p_unit != 0)) found = r;
            }
            if (found == -1) { col++; continue; }
            if (found != piv_row) {
                double *r1 = A + (size_t)piv_row * ncols, *r2 = A + (size_t)found * ncols;
                for (int c = panel_col_start; c < ncols; c++) { double t = r1[c]; r1[c] = r2[c]; r2[c] = t; }
                double *l1 = Lbuf + (size_t)piv_row * B, *l2 = Lbuf + (size_t)found * B;
                for (int j = 0; j < b_cnt; j++) { double t = l1[j]; l1[j] = l2[j]; l2[j] = t; }
            }
            double *rp = A + (size_t)piv_row * ncols;
            const double *lp = Lbuf + (size_t)piv_row * B;
            uint64_t pv = (uint64_t)rp[col];
            uint64_t inv = invmod64(pv, M);
            rp[col] = 1.0;
            double *up = Ubuf + (size_t)b_cnt * ncols;
            up[col] = 1.0;
            for (int c = col + 1; c < ncols; c++) {
                double val = rp[c];
                for (int j = 0; j < b_cnt; j++) val += lp[j] * Ubuf[(size_t)j * ncols + c];
                uint64_t v = mulmod64(((uint64_t)val) % M, inv, M);
                rp[c] = (double)v; up[c] = (double)v;
            }
            for (int r = piv_row + 1; r < nrows; r++) {
                uint64_t fac = (uint64_t)A[(size_t)r * ncols + col];
                A[(size_t)r * ncols + col] = 0.0;
                Lbuf[(size_t)r * B + b_cnt] = (double)((fac == 0) ? 0 : (M - fac));
            }
            piv_row++; b_cnt++; col++;
        }
        if (b_cnt > 0 && piv_row < nrows && col < ncols) {
            int rem_cols = ncols - col;
            #pragma omp parallel for schedule(static) if ((nrows - piv_row) > 64 && rem_cols > 64)
            for (int r = piv_row; r < nrows; r++) {
                double *rr = A + (size_t)r * ncols + col;
                const double *lr = Lbuf + (size_t)r * B;
                for (int j = 0; j < b_cnt; j++) {
                    double lval = lr[j];
                    if (lval == 0.0) continue;
                    const double *uj = Ubuf + (size_t)j * ncols + col;
                    for (int c = 0; c < rem_cols; c++) rr[c] += lval * uj[c];
                }
                for (int c = 0; c < rem_cols; c++) rr[c] = (double)(((uint64_t)rr[c]) % M);
            }
        }
    }
    if (bottom_nonzero) {
        int bnz = 0;
        for (int r = piv_row; r < nrows; r++)
            for (int c = 0; c < ncols; c++)
                if (((uint64_t)A[(size_t)r * ncols + c]) % M != 0) bnz++;
        *bottom_nonzero = bnz;
    }
    free(Lbuf); free(Ubuf);
    return piv_row;
}

static void probe_one(int p0, int r0, uint64_t only_p) {
    double t0 = omp_get_wtime();
    int m = 1;
    for (int i = 0; i < r0; i++) m *= p0;
    uint64_t v1 = (uint64_t)m * m - (uint64_t)m + 1;
    int v2 = m * m + m + 1;
    Factors facs = factor_u64(v1);

    int *D0 = (int *)malloc((size_t)(m + 1) * sizeof(int));
    uint8_t *is_D0 = (uint8_t *)calloc((size_t)v2, 1);
    build_singer_pds(p0, r0, D0, is_D0);

    uint8_t *in_sum = (uint8_t *)calloc((size_t)v2, 1);
    for (int i = 0; i <= m; i++) {
        int a = D0[i];
        for (int j = 0; j <= m; j++) {
            int s = a + D0[j]; if (s >= v2) s -= v2;
            in_sum[s] = 1;
        }
    }
    uint8_t *T = (uint8_t *)calloc((size_t)v2, 1);
    for (int y = 0; y < v2; y++) {
        if (is_D0[y]) T[y] = 1;
        if (!in_sum[(2 * y) % v2]) T[y] = 2;
    }

    uint8_t *vis = (uint8_t *)calloc((size_t)v2, 1);
    int *orb_st = (int *)malloc((size_t)(v2 + 1) * sizeof(int));
    int *orb_len = (int *)malloc((size_t)v2 * sizeof(int));
    int *orb_el = (int *)malloc((size_t)v2 * sizeof(int));
    int nY0 = 0, pos = 0;
    for (int y = 1; y < v2; y++) {
        if (T[y] != 2 || vis[y]) continue;
        orb_st[nY0] = pos;
        int cur = y, len = 0;
        while (!vis[cur]) {
            vis[cur] = 1; orb_el[pos++] = cur; len++;
            cur = (int)(((int64_t)p0 * cur) % v2);
        }
        orb_len[nY0] = len;
        nY0++;
    }

    uint8_t *dvis = (uint8_t *)calloc((size_t)v2, 1);
    int *dreps = (int *)malloc((size_t)v2 * sizeof(int));
    int nd0 = 0;
    int half_step = (r0 % 2 == 0) ? (3 * r0 / 2) : -1;
    int64_t p0_half = 1;
    if (half_step > 0) {
        for (int k = 0; k < half_step; k++) p0_half = (p0_half * p0) % v2;
    }
    for (int d = 1; d < v2; d++) {
        if (dvis[d]) continue;
        int cur = d;
        for (int k = 0; k < 3 * r0; k++) {
            dvis[cur] = dvis[v2 - cur] = 1;
            cur = (int)(((int64_t)p0 * cur) % v2);
        }
        if ((int)(((int64_t)m * d) % v2) == d) continue;
        /* For even r0, skip rows with p0^(3*r0/2) * d == +-d (identically zero in Singer block for p>3) */
        dreps[nd0++] = d;
    }

    printf("m=%4d (%2d^%2d) | v1=%llu | nY0=%5d nd0=%5d",
           m, p0, r0, (unsigned long long)v1, nY0, nd0);
    fflush(stdout);

    for (int fi = 0; fi < facs.nf; fi++) {
        uint64_t p = facs.p[fi];
        int e = facs.e[fi];
        if (only_p && p != only_p) continue;
        uint64_t pe = 1;
        for (int k = 0; k < e; k++) pe *= p;

        if (p == 3) {
            uint8_t *mat3 = (uint8_t *)malloc((size_t)nd0 * nY0);
            #pragma omp parallel for schedule(static)
            for (int i = 0; i < nd0; i++) {
                int d = dreps[i];
                uint8_t *row = mat3 + (size_t)i * nY0;
                for (int j = 0; j < nY0; j++) {
                    int acc = 0, st = orb_st[j], len = orb_len[j];
                    for (int k = 0; k < len; k++) {
                        int y = orb_el[st + k];
                        int a = y + d; if (a >= v2) a -= v2;
                        int b = y - d; if (b < 0) b += v2;
                        acc += T[a] + T[b];
                    }
                    row[j] = (uint8_t)(acc % 3);
                }
            }
            int rk = rank_gf3(mat3, nd0, nY0);
            free(mat3);
            printf(" | p=3:co0=%d%s", nY0 - rk, (nY0 - rk != 0) ? "(!)" : "");
        } else {
            /* Filter rows for even r0 where p0^(3r0/2) d == +-d (identically 0 for p>3!) */
            int *rows_use = (int *)malloc((size_t)nd0 * sizeof(int));
            int nr = 0;
            for (int i = 0; i < nd0; i++) {
                int d = dreps[i];
                if (half_step > 0) {
                    int dh = (int)((p0_half * d) % v2);
                    if (dh == d || dh == v2 - d) continue;
                }
                rows_use[nr++] = d;
            }
            uint64_t wp = ((uint64_t)p0 * p0) % p;
            int *act = (int *)malloc((size_t)nY0 * sizeof(int));
            int nact = 0;
            for (int j = 0; j < nY0; j++)
                if (powmod64(wp, (uint64_t)orb_len[j], p) == 1) act[nact++] = j;

            int rk;
            if (p <= 400) {
                float *A = (float *)malloc((size_t)nr * nact * sizeof(float));
                #pragma omp parallel for schedule(static)
                for (int i = 0; i < nr; i++) {
                    int d = rows_use[i];
                    float *row = A + (size_t)i * nact;
                    for (int jj = 0; jj < nact; jj++) {
                        int j = act[jj], st = orb_st[j], len = orb_len[j];
                        uint64_t acc = 0, lp = 1;
                        for (int k = 0; k < len; k++) {
                            int y = orb_el[st + k];
                            int a = y + d; if (a >= v2) a -= v2;
                            int b = y - d; if (b < 0) b += v2;
                            acc = (acc + lp * (uint64_t)(T[a] + T[b])) % p;
                            lp = (lp * wp) % p;
                        }
                        row[jj] = (float)acc;
                    }
                }
                rk = elim_mod_M_float(A, nr, nact, p, p, NULL);
                free(A);
            } else {
                double *A = (double *)malloc((size_t)nr * nact * sizeof(double));
                #pragma omp parallel for schedule(static)
                for (int i = 0; i < nr; i++) {
                    int d = rows_use[i];
                    double *row = A + (size_t)i * nact;
                    for (int jj = 0; jj < nact; jj++) {
                        int j = act[jj], st = orb_st[j], len = orb_len[j];
                        uint64_t acc = 0, lp = 1;
                        for (int k = 0; k < len; k++) {
                            int y = orb_el[st + k];
                            int a = y + d; if (a >= v2) a -= v2;
                            int b = y - d; if (b < 0) b += v2;
                            acc = (acc + lp * (uint64_t)(T[a] + T[b])) % p;
                            lp = mulmod64(lp, wp, p);
                        }
                        row[jj] = (double)acc;
                    }
                }
                rk = elim_mod_M_double(A, nr, nact, p, p, NULL);
                free(A);
            }
            int co = nact - rk;
            printf(" | p=%llu", (unsigned long long)p);
            if (e > 1) printf("^%d", e);
            printf("(%dx%d):co0=%d%s", nr, nact, co, co != 1 ? "(FAIL!!)" : "");

            if (e >= 2 && co == 1 && pe <= 400) {
                uint64_t wpe = ((uint64_t)p0 * p0) % pe;
                float *Ae = (float *)malloc((size_t)nr * nact * sizeof(float));
                #pragma omp parallel for schedule(static)
                for (int i = 0; i < nr; i++) {
                    int d = rows_use[i];
                    float *row = Ae + (size_t)i * nact;
                    for (int jj = 0; jj < nact; jj++) {
                        int j = act[jj], st = orb_st[j], len = orb_len[j];
                        uint64_t acc = 0, lp = 1;
                        for (int k = 0; k < len; k++) {
                            int y = orb_el[st + k];
                            int a = y + d; if (a >= v2) a -= v2;
                            int b = y - d; if (b < 0) b += v2;
                            acc = (acc + lp * (uint64_t)(T[a] + T[b])) % pe;
                            lp = (lp * wpe) % pe;
                        }
                        row[jj] = (float)acc;
                    }
                }
                int bnz = 0;
                int rke = elim_mod_M_float(Ae, nr, nact, pe, p, &bnz);
                free(Ae);
                printf("[pe:rk=%d,bnz=%d%s]", rke, bnz, (rke == nact - 1 && bnz == 0) ? "OK" : "TORSION!!");
            }
            free(rows_use);
            free(act);
        }
        fflush(stdout);
    }
    printf(" | %.2fs\n", omp_get_wtime() - t0);
    fflush(stdout);
    free(D0); free(is_D0); free(in_sum); free(T);
    free(vis); free(orb_st); free(orb_len); free(orb_el);
    free(dvis); free(dreps);
}

int main(void) {
    /* Key probes beyond m = 200 */
    probe_one(3, 5, 0);      /* m = 243 (odd r0=5, N=1960) */
    probe_one(2, 8, 0);      /* m = 256 (even r0=8, N=1360, v1=97*673) */
    probe_one(2, 9, 0);      /* m = 512 (odd r0=9, 3|r0, 3|v1! N=4845) */
    probe_one(17, 2, 0);     /* m = 289 (even r0=2, N=6936, v1=83233) */
    probe_one(19, 2, 13);    /* m = 361 (even r0=2, N=10830, 13^2 || v1!!) */
    probe_one(2, 10, 13);    /* m = 1024 (even r0=10, N=17459, 13 | v1!!) */
    return 0;
}
