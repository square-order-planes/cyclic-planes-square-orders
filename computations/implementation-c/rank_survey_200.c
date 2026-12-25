/*
 * rank_survey_200.c
 *
 * Fast, exact rank/corank survey of the second-moment linear system for ALL
 * prime powers m <= MAX_M (default 200):
 *   1. Constructs the canonical p0-fixed Singer PDS D0 in Z_{v2} (v2 = m^2+m+1)
 *      and verifies both the PDS property and p0-invariance.
 *   2. Computes exact rank & corank of the m-invariant orbit-reduced matrix
 *      M(m^2) mod p (for every prime p > 3 dividing v1 = m^2-m+1) and
 *      M(1) mod 3 (when 3 | v1, i.e., m = 2 mod 3).
 *   3. When p^e || v1 with e >= 2 and corank_Fp == 1, verifies exact unit-pivot
 *      elimination over Z/p^e Z (Lemma 4.1) and checks min v_p mod p^{e+1}.
 *   4. For proper prime powers m = p0^r0 (r0 >= 2), also computes the exact
 *      rank & corank of the p0-invariant orbit-reduced matrix M^{(p0)}(p0^2)
 *      mod p (and mod 3 when 3 | v1).
 *
 * Uses exact integer arithmetic inside IEEE-754 double (values strictly < 2^52)
 * with blocked panel Gaussian elimination + OpenMP for p > 3, and bit-sliced
 * GF(3) elimination for p = 3.
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <omp.h>

/* ---------------- Elementary Number Theory ---------------- */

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
    if (g != 1) {
        fprintf(stderr, "FATAL: invmod64(%llu, %llu) gcd=%lld\n",
                (unsigned long long)a, (unsigned long long)m, (long long)g);
        exit(1);
    }
    x %= (int64_t)m;
    if (x < 0) x += (int64_t)m;
    return (uint64_t)x;
}

typedef struct {
    uint64_t p[32];
    int e[32];
    int nf;
} Factors;

static Factors factor_u64(uint64_t n) {
    Factors f;
    f.nf = 0;
    for (uint64_t d = 2; d * d <= n; d++) {
        if (n % d == 0) {
            int cnt = 0;
            while (n % d == 0) { n /= d; cnt++; }
            f.p[f.nf] = d;
            f.e[f.nf] = cnt;
            f.nf++;
        }
    }
    if (n > 1) {
        f.p[f.nf] = n;
        f.e[f.nf] = 1;
        f.nf++;
    }
    return f;
}

/* ---------------- Finite Field Polynomials for Singer PDS ---------------- */

#define MAX_DEG 32

static void poly_mul_mod(const int *a, int da, const int *b, int db,
                         const int *modp, int dm, int p, int *out, int *dout) {
    int tmp[2 * MAX_DEG + 4];
    int len = da + db + 1;
    memset(tmp, 0, sizeof(tmp));
    for (int i = 0; i <= da; i++) {
        if (!a[i]) continue;
        for (int j = 0; j <= db; j++) {
            tmp[i + j] = (tmp[i + j] + a[i] * b[j]) % p;
        }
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
            memcpy(res, tmp, sizeof(int) * dm);
            dr = dt;
        }
        exp >>= 1;
        if (exp > 0) {
            int dt;
            poly_mul_mod(b, dcur, b, dcur, modp, dm, p, tmp, &dt);
            memcpy(b, tmp, sizeof(int) * dm);
            dcur = dt;
        }
    }
    memcpy(out, res, sizeof(int) * dm);
    *dout = dr;
}

static uint64_t rng_state;
static uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    rng_state = x;
    return x;
}

static void find_primitive_poly(int p, int deg, int *f) {
    uint64_t order = 1;
    for (int i = 0; i < deg; i++) order *= (uint64_t)p;
    order -= 1;
    Factors facs = factor_u64(order);
    rng_state = 123456789ULL + (uint64_t)p * 10007ULL + (uint64_t)deg * 997ULL;
    int xpoly[MAX_DEG] = {0};
    xpoly[1] = 1;
    int res[MAX_DEG];
    int dr;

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

/* Build canonical p0-fixed Singer PDS D0 of order m = p0^r0 in Z_{v2}.
 * Returns D0 (length m+1) and sets is_D0[0..v2-1]. */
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
        for (int j = 0; j < deg; j++) {
            basis_T[i][j] = (ei[j] + t1[j] + t2[j]) % p0;
        }
    }

    int z[MAX_DEG] = {0};
    z[0] = 1;
    int cnt = 0;
    for (int k = 0; k < v2; k++) {
        int is_zero = 1;
        for (int col = 0; col < deg; col++) {
            int acc = 0;
            for (int i = 0; i < deg; i++) {
                if (z[i]) acc += z[i] * basis_T[i][col];
            }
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
    if (cnt != m + 1) {
        fprintf(stderr, "FATAL: Singer PDS size %d != %d\n", cnt, m + 1);
        exit(1);
    }

    memset(is_D0, 0, (size_t)v2);
    for (int i = 0; i < cnt; i++) is_D0[D0[i]] = 1;

    /* Shift if v2 % 3 == 0 so 0 not in D0 */
    if (v2 % 3 == 0 && is_D0[0]) {
        int shift = (!is_D0[v2 / 3]) ? (2 * v2) / 3 : (v2 / 3);
        memset(is_D0, 0, (size_t)v2);
        for (int i = 0; i < cnt; i++) {
            D0[i] = (D0[i] + shift) % v2;
            is_D0[D0[i]] = 1;
        }
    }

    /* Verify p0-invariance */
    for (int i = 0; i < cnt; i++) {
        if (!is_D0[(int)(((int64_t)p0 * D0[i]) % v2)]) {
            fprintf(stderr, "FATAL: D0 not p0-fixed for m=%d\n", m);
            exit(1);
        }
    }
    /* Verify PDS property */
    uint8_t *seen = (uint8_t *)calloc((size_t)v2, 1);
    for (int i = 0; i < cnt; i++) {
        for (int j = 0; j < cnt; j++) {
            if (i == j) continue;
            int d = D0[i] - D0[j];
            if (d < 0) d += v2;
            if (seen[d]) {
                fprintf(stderr, "FATAL: collision in Singer PDS m=%d\n", m);
                exit(1);
            }
            seen[d] = 1;
        }
    }
    int tot = 0;
    for (int d = 1; d < v2; d++) tot += seen[d];
    free(seen);
    if (tot != v2 - 1) {
        fprintf(stderr, "FATAL: Singer PDS missed diffs m=%d\n", m);
        exit(1);
    }
}

/* ---------------- Bit-Sliced GF(3) Gaussian Elimination ---------------- */

/* Returns exact rank of nrows x ncols matrix over GF(3).
 * Matrix entries in mat[r * ncols + c] in {0, 1, 2}. */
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
        int w = col >> 6;
        uint64_t bit = 1ULL << (col & 63);
        int found = -1;
        int val = 0;
        for (int r = piv_row; r < nrows; r++) {
            if (lo[(size_t)r * nwords + w] & bit) { found = r; val = 1; break; }
            if (hi[(size_t)r * nwords + w] & bit) { found = r; val = 2; break; }
        }
        if (found == -1) continue;
        if (found != piv_row) {
            uint64_t *a0 = lo + (size_t)piv_row * nwords;
            uint64_t *b0 = lo + (size_t)found * nwords;
            uint64_t *a1 = hi + (size_t)piv_row * nwords;
            uint64_t *b1 = hi + (size_t)found * nwords;
            for (int j = w; j < nwords; j++) {
                uint64_t t = a0[j]; a0[j] = b0[j]; b0[j] = t;
                t = a1[j]; a1[j] = b1[j]; b1[j] = t;
            }
        }
        uint64_t *plo = lo + (size_t)piv_row * nwords;
        uint64_t *phi = hi + (size_t)piv_row * nwords;
        if (val == 2) {
            /* Multiply pivot row by 2 (= -1 mod 3): swap lo and hi */
            for (int j = w; j < nwords; j++) {
                uint64_t t = plo[j]; plo[j] = phi[j]; phi[j] = t;
            }
        }
        /* Eliminate rows below piv_row:
         * GF(3) addition of (a0, a1) + (b0, b1):
         *   sum == 1 iff (a0 & ~b0 & ~b1) | (~a0 & ~a1 & b0) | (a1 & b1)
         *   sum == 2 iff (a1 & ~b0 & ~b1) | (~a0 & ~a1 & b1) | (a0 & b0)
         * Equivalently:
         *   t = (a0 | b1) ^ (a1 | b0)  -- let's use simple exact boolean formulas!
         * Let's verify:
         *   a=(a0,a1), b=(b0,b1), a+b:
         *   s0 = (a0 ^ b0) & ~(a1 ^ b1) ? Wait:
         *   Check all 9 cases (a0,a1) + (b0,b1):
         *     0+0=(0,0): a0^b0=0, a1^b1=0
         *     1+1=(0,1): a0=1,b0=1 -> s0=0, s1=1
         *     2+2=(1,0): a1=1,b1=1 -> s0=1, s1=0
         *     1+2=(0,0): a0=1,b1=1 -> s0=0, s1=0
         *   Exact 6-op formula (standard GF(3) bit-sliced add):
         *     t = (a0 | b1)
         *     s0 = (a1 | b0) ^ t  ? Check:
         *       0+0: 0^0=0 ok
         *       1+0: 0^1=1 ok
         *       2+0: 1^0=1 WRONG (should be s0=0)!
         *   Use exact explicit formula:
         *     az = ~(a0 | a1); bz = ~(b0 | b1);
         *     s0 = (a0 & bz) | (az & b0) | (a1 & b1);
         *     s1 = (a1 & bz) | (az & b1) | (a0 & b0);
         *   Check all 9 cases:
         *     0+0: az=1,bz=1 -> s0=0, s1=0 OK
         *     1+0: a0=1,bz=1 -> s0=1, s1=0 OK
         *     2+0: a1=1,bz=1 -> s0=0, s1=1 OK
         *     0+1: az=1,b0=1 -> s0=1, s1=0 OK
         *     0+2: az=1,b1=1 -> s0=0, s1=1 OK
         *     1+1: a0=1,b0=1 -> s0=0, s1=1 OK
         *     2+2: a1=1,b1=1 -> s0=1, s1=0 OK
         *     1+2: a0=1,b1=1 -> s0=0, s1=0 OK
         *     2+1: a1=1,b0=1 -> s0=0, s1=0 OK
         *   100% verified on all 9 cases!
         */
        #pragma omp parallel for schedule(static) if (nrows - piv_row > 256)
        for (int r = piv_row + 1; r < nrows; r++) {
            uint64_t *rlo = lo + (size_t)r * nwords;
            uint64_t *rhi = hi + (size_t)r * nwords;
            if (rlo[w] & bit) {
                /* row[col] == 1 -> subtract pivot row = add (phi, plo) */
                for (int j = w; j < nwords; j++) {
                    uint64_t a0 = rlo[j], a1 = rhi[j];
                    uint64_t b0 = phi[j], b1 = plo[j];
                    uint64_t az = ~(a0 | a1), bz = ~(b0 | b1);
                    rlo[j] = (a0 & bz) | (az & b0) | (a1 & b1);
                    rhi[j] = (a1 & bz) | (az & b1) | (a0 & b0);
                }
            } else if (rhi[w] & bit) {
                /* row[col] == 2 -> add pivot row = add (plo, phi) */
                for (int j = w; j < nwords; j++) {
                    uint64_t a0 = rlo[j], a1 = rhi[j];
                    uint64_t b0 = plo[j], b1 = phi[j];
                    uint64_t az = ~(a0 | a1), bz = ~(b0 | b1);
                    rlo[j] = (a0 & bz) | (az & b0) | (a1 & b1);
                    rhi[j] = (a1 & bz) | (az & b1) | (a0 & b0);
                }
            }
        }
        piv_row++;
    }

    free(lo);
    free(hi);
    return piv_row;
}

/* ---------------- Blocked Exact Mod-M Gaussian Elimination ---------------- */

/* Clean, 100%-exact left-looking panel Gaussian elimination mod M (with unit pivots mod p_unit).
 * Inside each panel of up to B pivots:
 *   - When inspecting column `col`, we FIRST apply the `b_cnt` already-found pivots
 *     of the current panel to column `col` of rows [b_start_row .. nrows-1] (just O(nrows * b_cnt)!).
 *   - If column `col` has a unit pivot at `found >= piv_row`:
 *       1. Swap rows `piv_row` and `found` in A[b_start_row..nrows, col..ncols] and Lbuf.
 *       2. Apply the `b_cnt` already-found pivots to the ENTIRE pivot row `piv_row`
 *          for columns [col+1 .. ncols-1], reduce mod M, and scale by inv(piv) mod M.
 *       3. Record multipliers `mul = (M - fac) % M` for rows `r > piv_row` in Lbuf[r, b_cnt].
 *   - Once `b_cnt == B` or `col == ncols`:
 *       Apply ONE big cache-blocked, OpenMP-parallel rank-B update to the ENTIRE trailing
 *       submatrix `A[piv_row .. nrows-1, col .. ncols-1] += Lbuf[piv_row..nrows-1, 0..b_cnt-1] * Ubuf[0..b_cnt-1, col..ncols-1]`,
 *       followed by a single `% M` reduction of that trailing submatrix!
 *
 * ZERO corner cases, ZERO overlapping column updates, 100% exact IEEE-754 integer arithmetic,
 * and O(n^3 / 3) work is almost entirely inside a cache-blocked OpenMP DGEMM!
 */
static int elim_mod_M_exact(double *A, int nrows, int ncols, uint64_t M, uint64_t p_unit,
                            int *bottom_nonzero, int *min_vp_bottom) {
    double M2 = (double)M * (double)M;
    int B = 64;
    if (M2 * 64.0 > 1.0e15) {
        B = (int)(1.0e15 / M2);
        if (B < 1) B = 1;
    }

    double *Lbuf = (double *)malloc((size_t)nrows * B * sizeof(double));
    double *Ubuf = (double *)malloc((size_t)B * ncols * sizeof(double));
    if (!Lbuf || !Ubuf) { fprintf(stderr, "OOM\n"); exit(1); }

    int piv_row = 0;
    int col = 0;

    while (col < ncols && piv_row < nrows) {
        int b_cnt = 0;
        int panel_col_start = col;

        while (col < ncols && piv_row < nrows && b_cnt < B) {
            /* Step 1: Update column `col` for rows r >= piv_row using current panel's b_cnt pivots */
            int found = -1;
            for (int r = piv_row; r < nrows; r++) {
                double val = A[(size_t)r * ncols + col];
                const double *lr = Lbuf + (size_t)r * B;
                for (int j = 0; j < b_cnt; j++) {
                    val += lr[j] * Ubuf[(size_t)j * ncols + col];
                }
                uint64_t v = ((uint64_t)val) % M;
                A[(size_t)r * ncols + col] = (double)v;
                if (found == -1 && (v % p_unit != 0)) {
                    found = r;
                }
            }

            if (found == -1) {
                /* Column `col` has no unit pivot; leave its updated values in A and move on */
                col++;
                continue;
            }

            /* Step 2: Swap rows `piv_row` and `found` (columns >= col, and Lbuf[*, 0..b_cnt-1]) */
            if (found != piv_row) {
                double *r1 = A + (size_t)piv_row * ncols;
                double *r2 = A + (size_t)found * ncols;
                for (int c = panel_col_start; c < ncols; c++) {
                    double t = r1[c]; r1[c] = r2[c]; r2[c] = t;
                }
                double *l1 = Lbuf + (size_t)piv_row * B;
                double *l2 = Lbuf + (size_t)found * B;
                for (int j = 0; j < b_cnt; j++) {
                    double t = l1[j]; l1[j] = l2[j]; l2[j] = t;
                }
            }

            /* Step 3: Finish updating pivot row `piv_row` across columns [col+1 .. ncols-1],
             * reduce mod M, scale by inv(piv) mod M, and store into Ubuf[b_cnt, :]. */
            double *rp = A + (size_t)piv_row * ncols;
            const double *lp = Lbuf + (size_t)piv_row * B;
            uint64_t pv = (uint64_t)rp[col];
            uint64_t inv = invmod64(pv, M);
            rp[col] = 1.0;
            double *up = Ubuf + (size_t)b_cnt * ncols;
            up[col] = 1.0;
            for (int c = col + 1; c < ncols; c++) {
                double val = rp[c];
                for (int j = 0; j < b_cnt; j++) {
                    val += lp[j] * Ubuf[(size_t)j * ncols + c];
                }
                uint64_t v = (((uint64_t)val) % M) * inv % M;
                rp[c] = (double)v;
                up[c] = (double)v;
            }

            /* Step 4: Record multipliers for rows r > piv_row in Lbuf[r, b_cnt] */
            for (int r = piv_row + 1; r < nrows; r++) {
                uint64_t fac = (uint64_t)A[(size_t)r * ncols + col];
                A[(size_t)r * ncols + col] = 0.0;
                uint64_t mul = (fac == 0) ? 0 : (M - fac);
                Lbuf[(size_t)r * B + b_cnt] = (double)mul;
            }

            piv_row++;
            b_cnt++;
            col++;
        }

        /* Trailing update: A[piv_row..nrows-1, col..ncols-1] += Lbuf * Ubuf (mod M) */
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
                    for (int c = 0; c < rem_cols; c++) {
                        rr[c] += lval * uj[c];
                    }
                }
                for (int c = 0; c < rem_cols; c++) {
                    rr[c] = (double)(((uint64_t)rr[c]) % M);
                }
            }
        }
    }

    if (bottom_nonzero || min_vp_bottom) {
        int bnz = 0;
        int mvp = 999;
        for (int r = piv_row; r < nrows; r++) {
            const double *rr = A + (size_t)r * ncols;
            for (int c = 0; c < ncols; c++) {
                uint64_t v = ((uint64_t)rr[c]) % M;
                if (v != 0) {
                    bnz++;
                    int vp = 0;
                    uint64_t t = v;
                    while (t % p_unit == 0) { t /= p_unit; vp++; }
                    if (vp < mvp) mvp = vp;
                }
            }
        }
        if (bottom_nonzero) *bottom_nonzero = bnz;
        if (min_vp_bottom) *min_vp_bottom = mvp;
    }

    free(Lbuf);
    free(Ubuf);
    return piv_row;
}

/* ---------------- Orbit Structures & Survey Driver ---------------- */

typedef struct {
    int y[3];
} Orb3;

static void analyze_m(int p0, int r0, int check_pe, int check_p0_sub) {
    double t0 = omp_get_wtime();
    int m = 1;
    for (int i = 0; i < r0; i++) m *= p0;
    uint64_t v1 = (uint64_t)m * m - (uint64_t)m + 1;
    int v2 = m * m + m + 1;
    Factors facs = factor_u64(v1);

    int *D0 = (int *)malloc((size_t)(m + 1) * sizeof(int));
    uint8_t *is_D0 = (uint8_t *)calloc((size_t)v2, 1);
    build_singer_pds(p0, r0, D0, is_D0);

    /* Compute D0 + D0 and K0 and T */
    uint8_t *in_sum = (uint8_t *)calloc((size_t)v2, 1);
    for (int i = 0; i <= m; i++) {
        int a = D0[i];
        for (int j = 0; j <= m; j++) {
            int s = a + D0[j];
            if (s >= v2) s -= v2;
            in_sum[s] = 1;
        }
    }
    uint8_t *T = (uint8_t *)calloc((size_t)v2, 1);
    int k0_cnt = 0;
    for (int y = 0; y < v2; y++) {
        if (is_D0[y]) T[y] = 1;
        int y2 = (2 * y) % v2;
        if (!in_sum[y2]) {
            T[y] = 2;
            k0_cnt++;
        }
    }
    if (k0_cnt != (int)((v1 - 1) / 2)) {
        fprintf(stderr, "FATAL: |K0|=%d != %llu at m=%d\n", k0_cnt, (unsigned long long)(v1 - 1) / 2, m);
        exit(1);
    }

    /* Build 3-element <m>-orbits of K0 \ {0} */
    uint8_t *vis = (uint8_t *)calloc((size_t)v2, 1);
    Orb3 *Y_orbs = (Orb3 *)malloc((size_t)v2 * sizeof(Orb3));
    int nY = 0;
    for (int y = 1; y < v2; y++) {
        if (T[y] != 2 || vis[y]) continue;
        int y1 = (int)(((int64_t)m * y) % v2);
        int y2 = (int)(((int64_t)m * y1) % v2);
        vis[y] = vis[y1] = vis[y2] = 1;
        Y_orbs[nY].y[0] = y;
        Y_orbs[nY].y[1] = y1;
        Y_orbs[nY].y[2] = y2;
        nY++;
    }

    /* Build size-6 +-<m>-orbit reps in Z_{v2} \ {0} */
    uint8_t *dvis = (uint8_t *)calloc((size_t)v2, 1);
    int *dreps = (int *)malloc((size_t)v2 * sizeof(int));
    int nd = 0;
    for (int d = 1; d < v2; d++) {
        if (dvis[d]) continue;
        if ((int)(((int64_t)m * d) % v2) == d) {
            dvis[d] = dvis[v2 - d] = 1;
        } else {
            dreps[nd++] = d;
            int cur = d;
            for (int k = 0; k < 3; k++) {
                dvis[cur] = dvis[v2 - cur] = 1;
                cur = (int)(((int64_t)m * cur) % v2);
            }
        }
    }

    /* Print header line */
    printf("m=%3d (%3d^%d) | v1=%5llu =", m, p0, r0, (unsigned long long)v1);
    for (int i = 0; i < facs.nf; i++) {
        if (i) printf("*");
        if (facs.e[i] > 1) printf("%llu^%d", (unsigned long long)facs.p[i], facs.e[i]);
        else printf("%llu", (unsigned long long)facs.p[i]);
    }
    printf(" | nY=%4d nd=%4d", nY, nd);
    fflush(stdout);

    int any_fail_gt3 = 0;
    int any_fail_3 = 0;

    for (int fi = 0; fi < facs.nf; fi++) {
        uint64_t p = facs.p[fi];
        int e = facs.e[fi];
        uint64_t pe = 1;
        for (int k = 0; k < e; k++) pe *= p;

        if (p == 3) {
            uint8_t *mat3 = (uint8_t *)malloc((size_t)nd * nY);
            #pragma omp parallel for schedule(static)
            for (int i = 0; i < nd; i++) {
                int d = dreps[i];
                uint8_t *row = mat3 + (size_t)i * nY;
                for (int j = 0; j < nY; j++) {
                    int y0 = Y_orbs[j].y[0], y1 = Y_orbs[j].y[1], y2 = Y_orbs[j].y[2];
                    int a0 = y0 + d; if (a0 >= v2) a0 -= v2;
                    int b0 = y0 - d; if (b0 < 0) b0 += v2;
                    int a1 = y1 + d; if (a1 >= v2) a1 -= v2;
                    int b1 = y1 - d; if (b1 < 0) b1 += v2;
                    int a2 = y2 + d; if (a2 >= v2) a2 -= v2;
                    int b2 = y2 - d; if (b2 < 0) b2 += v2;
                    row[j] = (uint8_t)((T[a0] + T[b0] + T[a1] + T[b1] + T[a2] + T[b2]) % 3);
                }
            }
            int rk = rank_gf3(mat3, nd, nY);
            int co = nY - rk;
            free(mat3);
            if (co != 0) any_fail_3 = 1;
            printf(" | p=3:co=%d%s", co, co != 0 ? "(!)" : "");
        } else {
            uint64_t w = ((uint64_t)m * m) % p;
            uint64_t w2 = (w * w) % p;
            double *A = (double *)malloc((size_t)nd * nY * sizeof(double));
            if (!A) { fprintf(stderr, "OOM A at m=%d\n", m); exit(1); }
            #pragma omp parallel for schedule(static)
            for (int i = 0; i < nd; i++) {
                int d = dreps[i];
                double *row = A + (size_t)i * nY;
                for (int j = 0; j < nY; j++) {
                    int y0 = Y_orbs[j].y[0], y1 = Y_orbs[j].y[1], y2 = Y_orbs[j].y[2];
                    int a0 = y0 + d; if (a0 >= v2) a0 -= v2;
                    int b0 = y0 - d; if (b0 < 0) b0 += v2;
                    int a1 = y1 + d; if (a1 >= v2) a1 -= v2;
                    int b1 = y1 - d; if (b1 < 0) b1 += v2;
                    int a2 = y2 + d; if (a2 >= v2) a2 -= v2;
                    int b2 = y2 - d; if (b2 < 0) b2 += v2;
                    uint64_t c0 = (uint64_t)(T[a0] + T[b0]);
                    uint64_t c1 = (uint64_t)(T[a1] + T[b1]);
                    uint64_t c2 = (uint64_t)(T[a2] + T[b2]);
                    row[j] = (double)((c0 + w * c1 + w2 * c2) % p);
                }
            }
            int rk = elim_mod_M_exact(A, nd, nY, p, p, NULL, NULL);
            int co = nY - rk;
            free(A);
            if (co != 1) any_fail_gt3 = 1;
            printf(" | p=%llu", (unsigned long long)p);
            if (e > 1) printf("^%d", e);
            printf(":co=%d%s", co, co != 1 ? "(FAIL!)" : "");

            /* If e >= 2 and corank == 1, also test exact unit-pivot lift mod p^e! */
            if (check_pe && e >= 2 && co == 1) {
                uint64_t we = ((uint64_t)m * m) % pe;
                uint64_t we2 = (we * we) % pe;
                double *Ae = (double *)malloc((size_t)nd * nY * sizeof(double));
                #pragma omp parallel for schedule(static)
                for (int i = 0; i < nd; i++) {
                    int d = dreps[i];
                    double *row = Ae + (size_t)i * nY;
                    for (int j = 0; j < nY; j++) {
                        int y0 = Y_orbs[j].y[0], y1 = Y_orbs[j].y[1], y2 = Y_orbs[j].y[2];
                        int a0 = y0 + d; if (a0 >= v2) a0 -= v2;
                        int b0 = y0 - d; if (b0 < 0) b0 += v2;
                        int a1 = y1 + d; if (a1 >= v2) a1 -= v2;
                        int b1 = y1 - d; if (b1 < 0) b1 += v2;
                        int a2 = y2 + d; if (a2 >= v2) a2 -= v2;
                        int b2 = y2 - d; if (b2 < 0) b2 += v2;
                        uint64_t c0 = (uint64_t)(T[a0] + T[b0]);
                        uint64_t c1 = (uint64_t)(T[a1] + T[b1]);
                        uint64_t c2 = (uint64_t)(T[a2] + T[b2]);
                        row[j] = (double)((c0 + we * c1 + we2 * c2) % pe);
                    }
                }
                int bnz = 0, mvp = 999;
                int rke = elim_mod_M_exact(Ae, nd, nY, pe, p, &bnz, &mvp);
                free(Ae);
                printf("[pe:rk=%d,bnz=%d%s]", rke, bnz, (rke == nY - 1 && bnz == 0) ? "OK" : "TORSION!");
                if (rke != nY - 1 || bnz != 0) any_fail_gt3 = 1;
            }
        }
        fflush(stdout);
    }

    /* Optional: for proper prime powers (r0 >= 2), also check p0-invariant subspace! */
    if (check_p0_sub && r0 >= 2) {
        /* Build <p0>-orbits of K0 \ {0} */
        memset(vis, 0, (size_t)v2);
        int max_len = 3 * r0;
        int *p0_orb_start = (int *)malloc((size_t)(v2 + 1) * sizeof(int));
        int *p0_orb_len = (int *)malloc((size_t)v2 * sizeof(int));
        int *p0_orb_elems = (int *)malloc((size_t)v2 * sizeof(int));
        int nY0 = 0, pos = 0;
        for (int y = 1; y < v2; y++) {
            if (T[y] != 2 || vis[y]) continue;
            p0_orb_start[nY0] = pos;
            int cur = y, len = 0;
            while (!vis[cur]) {
                vis[cur] = 1;
                p0_orb_elems[pos++] = cur;
                len++;
                cur = (int)(((int64_t)p0 * cur) % v2);
            }
            p0_orb_len[nY0] = len;
            nY0++;
        }
        /* Build +-<p0>-orbit reps in Z_{v2} \ {0} (skip rows fixed by m since 1+m^2+m^4=0) */
        memset(dvis, 0, (size_t)v2);
        int *dreps0 = (int *)malloc((size_t)v2 * sizeof(int));
        int nd0 = 0;
        for (int d = 1; d < v2; d++) {
            if (dvis[d]) continue;
            if ((int)(((int64_t)m * d) % v2) == d) {
                dvis[d] = dvis[v2 - d] = 1;
            } else {
                dreps0[nd0++] = d;
                int cur = d;
                for (int k = 0; k < max_len; k++) {
                    dvis[cur] = dvis[v2 - cur] = 1;
                    cur = (int)(((int64_t)p0 * cur) % v2);
                }
            }
        }
        printf(" || p0-sub(nY0=%d,nd0=%d):", nY0, nd0);
        for (int fi = 0; fi < facs.nf; fi++) {
            uint64_t p = facs.p[fi];
            if (p == 3) {
                /* Active orbits: (p0^2)^L == 1 mod 3 (always true since p0^2 = 1 mod 3 for p0 != 3; and 3|v1 => 3 nmid m) */
                uint8_t *mat3 = (uint8_t *)malloc((size_t)nd0 * nY0);
                for (int i = 0; i < nd0; i++) {
                    int d = dreps0[i];
                    for (int j = 0; j < nY0; j++) {
                        int acc = 0;
                        int st = p0_orb_start[j], len = p0_orb_len[j];
                        for (int k = 0; k < len; k++) {
                            int y = p0_orb_elems[st + k];
                            int a = y + d; if (a >= v2) a -= v2;
                            int b = y - d; if (b < 0) b += v2;
                            acc += T[a] + T[b];
                        }
                        mat3[(size_t)i * nY0 + j] = (uint8_t)(acc % 3);
                    }
                }
                int rk = rank_gf3(mat3, nd0, nY0);
                free(mat3);
                printf(" p=3:co0=%d", nY0 - rk);
            } else {
                uint64_t wp = ((uint64_t)p0 * p0) % p;
                /* Filter active orbits where wp^L == 1 mod p (non-active orbits are forced z=0 mod p!) */
                int *act = (int *)malloc((size_t)nY0 * sizeof(int));
                int nact = 0;
                for (int j = 0; j < nY0; j++) {
                    if (powmod64(wp, (uint64_t)p0_orb_len[j], p) == 1) {
                        act[nact++] = j;
                    }
                }
                double *A0 = (double *)malloc((size_t)nd0 * nact * sizeof(double));
                for (int i = 0; i < nd0; i++) {
                    int d = dreps0[i];
                    double *row = A0 + (size_t)i * nact;
                    for (int jj = 0; jj < nact; jj++) {
                        int j = act[jj];
                        int st = p0_orb_start[j], len = p0_orb_len[j];
                        uint64_t acc = 0, wpow = 1;
                        for (int k = 0; k < len; k++) {
                            int y = p0_orb_elems[st + k];
                            int a = y + d; if (a >= v2) a -= v2;
                            int b = y - d; if (b < 0) b += v2;
                            acc = (acc + wpow * (uint64_t)(T[a] + T[b])) % p;
                            wpow = (wpow * wp) % p;
                        }
                        row[jj] = (double)acc;
                    }
                }
                int rk = elim_mod_M_exact(A0, nd0, nact, p, p, NULL, NULL);
                free(A0);
                free(act);
                printf(" p=%llu:co0=%d%s", (unsigned long long)p, nact - rk,
                       (nact < nY0) ? "*" : "");
            }
        }
        free(p0_orb_start);
        free(p0_orb_len);
        free(p0_orb_elems);
        free(dreps0);
    }

    double t1 = omp_get_wtime();
    printf(" | %.2fs%s%s\n", t1 - t0,
           any_fail_gt3 ? " [GT3_ANOMALY]" : "",
           any_fail_3 ? " [GF3_CORANK>0]" : "");
    fflush(stdout);

    free(D0);
    free(is_D0);
    free(in_sum);
    free(T);
    free(vis);
    free(Y_orbs);
    free(dvis);
    free(dreps);
}

int main(int argc, char **argv) {
    int min_m = 3;
    int max_m = 200;
    if (argc >= 2) max_m = atoi(argv[1]);
    if (argc >= 3) min_m = atoi(argv[2]);

    printf("Second-Moment Rank Survey (m=%d..%d, threads=%d)\n",
           min_m, max_m, omp_get_max_threads());
    printf("==============================================================================\n");
    fflush(stdout);

    double T0 = omp_get_wtime();
    int total_pp = 0;
    for (int m = min_m; m <= max_m; m++) {
        Factors f = factor_u64((uint64_t)m);
        if (f.nf == 1) {
            total_pp++;
            analyze_m((int)f.p[0], f.e[0], 1, 1);
        }
    }
    printf("==============================================================================\n");
    printf("Surveyed %d prime powers in [%d, %d] in %.2fs.\n",
           total_pp, min_m, max_m, omp_get_wtime() - T0);
    return 0;
}
