/*
 * certify_next_layer.c
 *
 * Exact, self-contained C certifier for cyclic projective planes of square order
 * q = m^2 (m = p0^r0 >= 3), assuming every cyclic plane of order m is Desarguesian.
 *
 * Uses lossless p0-invariance (proved unconditionally in SquareOrderPlanes.lean:
 *   square_order_canonical_m_fixed + pin_baer_subplane + bruck_result8_mul),
 * exact unit-pivot Gaussian elimination over Z/p^e Z (p > 3) and GF(3) (when 3 | v1),
 * exact Bruck Result 9 backtracking with LIFO rollback (check_and_add_iff_isProdPDS),
 * and TWO independent end-to-end checks for every found solution:
 *   (1) Direct full Z_V planar difference set check of all V - 1 ordered differences;
 *   (2) Explicit set-equality equivalence to the genuine trace-hyperplane Singer PDS
 *       over GF(p0^(6*r0)).
 *
 * Build:
 *   gcc -O3 -march=native -fopenmp -Wall -Wextra -o certify_next_layer certify_next_layer.c -lm
 *
 * Usage:
 *   ./certify_next_layer --validate        (validates on m=8,9,16,25,27,32 vs Table 1)
 *   ./certify_next_layer --next            (certifies m=49,64,81,121,125,128,169)
 *   ./certify_next_layer --order p0 r0 [seed_offset]
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <omp.h>

/* ==================== 64-bit / 128-bit Modular Arithmetic ==================== */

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

static uint64_t gcd64(uint64_t a, uint64_t b) {
    while (b) { uint64_t t = a % b; a = b; b = t; }
    return a;
}

typedef struct {
    uint64_t p[32];
    int e[32];
    uint64_t pe[32];
    int nf;
} Factors;

static Factors factor_u64(uint64_t n) {
    Factors f;
    f.nf = 0;
    for (uint64_t d = 2; d * d <= n; d++) {
        if (n % d == 0) {
            int c = 0;
            uint64_t pe = 1;
            while (n % d == 0) { n /= d; c++; pe *= d; }
            f.p[f.nf] = d;
            f.e[f.nf] = c;
            f.pe[f.nf] = pe;
            f.nf++;
        }
    }
    if (n > 1) {
        f.p[f.nf] = n;
        f.e[f.nf] = 1;
        f.pe[f.nf] = n;
        f.nf++;
    }
    return f;
}

/* Tonelli-Shanks: returns a square root of a mod odd prime p, or -1 if non-residue */
static int64_t sqrt_mod_prime(uint64_t a, uint64_t p) {
    a %= p;
    if (a == 0) return 0;
    if (p == 2) return (int64_t)a;
    if (powmod64(a, (p - 1) / 2, p) != 1) return -1;
    if (p % 4 == 3) return (int64_t)powmod64(a, (p + 1) / 4, p);
    uint64_t q = p - 1;
    int s = 0;
    while ((q & 1) == 0) { q >>= 1; s++; }
    uint64_t z = 2;
    while (powmod64(z, (p - 1) / 2, p) != p - 1) z++;
    uint64_t m_ts = (uint64_t)s;
    uint64_t c = powmod64(z, q, p);
    uint64_t t = powmod64(a, q, p);
    uint64_t r = powmod64(a, (q + 1) / 2, p);
    while (t != 1) {
        uint64_t i = 1, tt = mulmod64(t, t, p);
        while (tt != 1) { tt = mulmod64(tt, tt, p); i++; }
        uint64_t b = powmod64(c, 1ULL << (m_ts - i - 1), p);
        m_ts = i;
        c = mulmod64(b, b, p);
        t = mulmod64(t, c, p);
        r = mulmod64(r, b, p);
    }
    return (int64_t)r;
}

/* All square roots of a mod odd prime power p^e (stored in out[], returns count). */
static int sqrts_mod_prime_power(uint64_t a, uint64_t p, int e, uint64_t pe, uint64_t *out, int max_out) {
    a %= pe;
    if (e == 1) {
        int64_t r = sqrt_mod_prime(a, p);
        if (r < 0) return 0;
        if (r == 0) { out[0] = 0; return 1; }
        uint64_t r1 = (uint64_t)r, r2 = p - r1;
        if (r1 < r2) { out[0] = r1; out[1] = r2; }
        else { out[0] = r2; out[1] = r1; }
        return 2;
    }
    /* General odd p^e: brute force if pe <= 20000, else Hensel lift for gcd(a,p)==1 */
    if (a % p != 0) {
        int64_t r0 = sqrt_mod_prime(a % p, p);
        if (r0 < 0) return 0;
        uint64_t r = (uint64_t)r0;
        uint64_t mod = p;
        for (int k = 1; k < e; k++) {
            uint64_t next_mod = mod * p;
            /* Lift: (r + t*mod)^2 = a mod next_mod => 2*r*t = (a - r^2)/mod mod p */
            uint64_t r2 = mulmod64(r, r, next_mod);
            uint64_t diff = (a + next_mod - r2) % next_mod;
            uint64_t rhs = (diff / mod) % p;
            uint64_t t = mulmod64(rhs, invmod64((2 * r) % p, p), p);
            r = (r + t * mod) % next_mod;
            mod = next_mod;
        }
        uint64_t r2 = (pe - r) % pe;
        if (r < r2) { out[0] = r; out[1] = r2; }
        else { out[0] = r2; out[1] = r; }
        return 2;
    }
    /* p | a: exact enumeration */
    int cnt = 0;
    for (uint64_t x = 0; x < pe; x += p) {
        if (mulmod64(x, x, pe) == a) {
            if (cnt >= max_out) { fprintf(stderr, "FATAL: too many sqrts\n"); exit(1); }
            out[cnt++] = x;
        }
    }
    return cnt;
}

/* ==================== Finite Field / Singer PDS Construction ==================== */

#define MAX_DEG 56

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
        for (int i = 0; i < facs.nf; i++) {
            poly_pow_mod(xpoly, 1, order / facs.p[i], f, deg, p, res, &dr);
            if (dr == 0 && res[0] == 1) { ok = 0; break; }
        }
        if (ok) return;
    }
}

/* Build canonical p0-fixed Singer PDS D0 of order m = p0^r0 in Z_{v2} */
static void build_singer_pds_m(int p0, int r0, uint64_t seed_offset, int *D0, uint8_t *is_D0) {
    int m = 1;
    for (int i = 0; i < r0; i++) m *= p0;
    int v2 = m * m + m + 1;
    if (v2 <= 0) exit(1);
    int deg = 3 * r0;
    int f[MAX_DEG + 1];
    find_primitive_poly(p0, deg, f, seed_offset);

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

    int z[MAX_DEG] = {0};
    z[0] = 1;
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
    if (cnt != m + 1) { fprintf(stderr, "FATAL: Singer D0 size %d != %d\n", cnt, m + 1); exit(1); }
    memset(is_D0, 0, (size_t)v2);
    for (int i = 0; i < cnt; i++) is_D0[D0[i]] = 1;

    /* Ensure 0 not in D0 when 3 | v2 (standard canonicalization) */
    if (v2 % 3 == 0 && is_D0[0]) {
        int shift = (!is_D0[v2 / 3]) ? (2 * v2) / 3 : (v2 / 3);
        memset(is_D0, 0, (size_t)v2);
        for (int i = 0; i < cnt; i++) {
            D0[i] = (D0[i] + shift) % v2;
            is_D0[D0[i]] = 1;
        }
    }

    /* Verify D0 is a genuine planar difference set of order m AND p0-fixed */
    uint8_t *seen = (uint8_t *)calloc((size_t)v2, 1);
    for (int i = 0; i < cnt; i++) {
        if (!is_D0[(int)(((int64_t)p0 * D0[i]) % v2)]) {
            fprintf(stderr, "FATAL: D0 not p0-fixed\n"); exit(1);
        }
        for (int j = 0; j < cnt; j++) {
            if (i == j) continue;
            int d = D0[i] - D0[j];
            if (d < 0) d += v2;
            if (d == 0 || seen[d]) { fprintf(stderr, "FATAL: D0 not PDS\n"); exit(1); }
            seen[d] = 1;
        }
    }
    free(seen);
}

/*
 * Fast parallel construction of the genuine trace-hyperplane Singer PDS B_S
 * of order q = m^2 = p0^(2*r0) in Z_V (V = q^2 + q + 1), over GF(p0^(6*r0)).
 * Uses bitwise uint64_t LFSR for p0 == 2 and compact mod-p0 LFSR for odd p0.
 */
static uint64_t *build_singer_pds_q(int p0, int r0, uint64_t seed_offset, int *out_cnt) {
    uint64_t m = 1;
    for (int i = 0; i < r0; i++) m *= (uint64_t)p0;
    uint64_t q = m * m;
    uint64_t V = q * q + q + 1;
    int deg = 6 * r0;
    int f[MAX_DEG + 1];
    find_primitive_poly(p0, deg, f, seed_offset + 777ULL);

    /* Linear map Tr_{GF(q^3)/GF(q)}(z) = z + z^q + z^(q^2) as deg x deg matrix over GF(p0).
     * Reduce rows to a basis of its column space (rank = 2*r0 over GF(p0))! */
    int Tmat[MAX_DEG][MAX_DEG];
    memset(Tmat, 0, sizeof(Tmat));
    for (int i = 0; i < deg; i++) {
        int ei[MAX_DEG] = {0}, t1[MAX_DEG] = {0}, t2[MAX_DEG] = {0};
        int d1, d2;
        ei[i] = 1;
        poly_pow_mod(ei, i, q, f, deg, p0, t1, &d1);
        poly_pow_mod(t1, d1, q, f, deg, p0, t2, &d2);
        for (int j = 0; j < deg; j++)
            Tmat[j][i] = (ei[j] + t1[j] + t2[j]) % p0;
    }
    /* Extract independent rows of Tmat (there are exactly 2*r0 independent linear functionals!) */
    int eqs[MAX_DEG][MAX_DEG];
    int neqs = 0;
    int tmpM[MAX_DEG][MAX_DEG];
    memcpy(tmpM, Tmat, sizeof(tmpM));
    for (int col = 0; col < deg && neqs < deg; col++) {
        int piv = -1;
        for (int r = neqs; r < deg; r++) if (tmpM[r][col] % p0 != 0) { piv = r; break; }
        if (piv == -1) continue;
        if (piv != neqs) {
            for (int c = 0; c < deg; c++) { int t = tmpM[neqs][c]; tmpM[neqs][c] = tmpM[piv][c]; tmpM[piv][c] = t; }
        }
        int inv = (int)invmod64((uint64_t)tmpM[neqs][col], (uint64_t)p0);
        for (int c = 0; c < deg; c++) tmpM[neqs][c] = (tmpM[neqs][c] * inv) % p0;
        for (int r = neqs + 1; r < deg; r++) {
            int fac = tmpM[r][col];
            if (fac) {
                for (int c = 0; c < deg; c++) {
                    int v = tmpM[r][c] - (fac * tmpM[neqs][c]) % p0;
                    if (v < 0) v += p0;
                    tmpM[r][c] = v;
                }
            }
        }
        for (int c = 0; c < deg; c++) eqs[neqs][c] = tmpM[neqs][c];
        neqs++;
    }
    if (neqs != 2 * r0) {
        fprintf(stderr, "FATAL: Tr rank %d != %d\n", neqs, 2 * r0);
        exit(1);
    }

    uint64_t *B = (uint64_t *)malloc((size_t)(q + 1) * sizeof(uint64_t));
    int nthreads = omp_get_max_threads();
    uint64_t **tb = (uint64_t **)malloc((size_t)nthreads * sizeof(uint64_t *));
    int *tc = (int *)calloc((size_t)nthreads, sizeof(int));
    for (int t = 0; t < nthreads; t++)
        tb[t] = (uint64_t *)malloc((size_t)(q + 16) * sizeof(uint64_t));

    if (p0 == 2 && deg <= 62) {
        /* Ultra-fast 64-bit bitwise LFSR over GF(2) */
        uint64_t fmask = 0;
        for (int i = 0; i < deg; i++) if (f[i] & 1) fmask |= (1ULL << i);
        uint64_t eqmask[MAX_DEG];
        for (int e = 0; e < neqs; e++) {
            uint64_t em = 0;
            for (int c = 0; c < deg; c++) if (eqs[e][c] & 1) em |= (1ULL << c);
            eqmask[e] = em;
        }
        uint64_t top_bit = 1ULL << (deg - 1);
        uint64_t all_mask = (1ULL << deg) - 1;

        #pragma omp parallel
        {
            int tid = omp_get_thread_num();
            int nt = omp_get_num_threads();
            uint64_t k0 = (V * (uint64_t)tid) / (uint64_t)nt;
            uint64_t k1 = (V * (uint64_t)(tid + 1)) / (uint64_t)nt;
            int xpoly[MAX_DEG] = {0}, startp[MAX_DEG] = {0}, ds;
            xpoly[1] = 1;
            poly_pow_mod(xpoly, 1, k0, f, deg, 2, startp, &ds);
            uint64_t state = 0;
            for (int i = 0; i < deg; i++) if (startp[i] & 1) state |= (1ULL << i);

            uint64_t *out = tb[tid];
            int cnt = 0;
            uint64_t em0 = eqmask[0];
            for (uint64_t k = k0; k < k1; k++) {
                if ((__builtin_parityll(state & em0)) == 0) {
                    int ok = 1;
                    for (int e = 1; e < neqs; e++) {
                        if (__builtin_parityll(state & eqmask[e])) { ok = 0; break; }
                    }
                    if (ok) out[cnt++] = k;
                }
                uint64_t hi = (state & top_bit) ? fmask : 0ULL;
                state = ((state << 1) & all_mask) ^ hi;
            }
            tc[tid] = cnt;
        }
    } else {
        /* Fast mod-p0 LFSR for odd p0 (with precomputed neg_f table) */
        int neg_f[MAX_DEG];
        for (int i = 0; i < deg; i++) neg_f[i] = (p0 - f[i]) % p0;

        #pragma omp parallel
        {
            int tid = omp_get_thread_num();
            int nt = omp_get_num_threads();
            uint64_t k0 = (V * (uint64_t)tid) / (uint64_t)nt;
            uint64_t k1 = (V * (uint64_t)(tid + 1)) / (uint64_t)nt;
            int xpoly[MAX_DEG] = {0}, z[MAX_DEG] = {0}, ds;
            xpoly[1] = 1;
            poly_pow_mod(xpoly, 1, k0, f, deg, p0, z, &ds);

            uint64_t *out = tb[tid];
            int cnt = 0;
            for (uint64_t k = k0; k < k1; k++) {
                int acc0 = 0;
                for (int c = 0; c < deg; c++) acc0 += z[c] * eqs[0][c];
                if (acc0 % p0 == 0) {
                    int ok = 1;
                    for (int e = 1; e < neqs; e++) {
                        int acc = 0;
                        for (int c = 0; c < deg; c++) acc += z[c] * eqs[e][c];
                        if (acc % p0 != 0) { ok = 0; break; }
                    }
                    if (ok) out[cnt++] = k;
                }
                int top = z[deg - 1];
                for (int i = deg - 1; i >= 1; i--) z[i] = z[i - 1];
                z[0] = 0;
                if (top) {
                    for (int i = 0; i < deg; i++) {
                        int v = z[i] + top * neg_f[i];
                        z[i] = v % p0;
                    }
                }
            }
            tc[tid] = cnt;
        }
    }

    int total = 0;
    for (int t = 0; t < nthreads; t++) {
        memcpy(B + total, tb[t], (size_t)tc[t] * sizeof(uint64_t));
        total += tc[t];
        free(tb[t]);
    }
    free(tb);
    free(tc);

    if ((uint64_t)total != q + 1) {
        fprintf(stderr, "FATAL: Singer B_S size %d != %llu\n", total, (unsigned long long)(q + 1));
        exit(1);
    }
    *out_cnt = total;
    return B;
}

/* ==================== Exact Linear Solvers (GF(3) and Z/p^e Z) ==================== */

/*
 * Bit-sliced GF(3) augmented solver: solves M * x = rhs (mod 3).
 * mat is nrows x ncols (values in 0..2), rhs is length nrows (values in 0..2).
 * Returns corank (and if corank <= 2, enumerates ALL 3^corank affine solutions
 * into sols_out[s * ncols + c], setting *nsols).
 */
static int solve_gf3(const uint8_t *mat, const uint8_t *rhs, int nrows, int ncols,
                     uint8_t *sols_out, int max_sols, int *nsols) {
    int tot_cols = ncols + 1;
    int nwords = (tot_cols + 63) / 64;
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
        uint8_t rv = rhs[r] % 3;
        if (rv == 1) rlo[ncols >> 6] |= (1ULL << (ncols & 63));
        else if (rv == 2) rhi[ncols >> 6] |= (1ULL << (ncols & 63));
    }

    int *piv_col = (int *)malloc((size_t)ncols * sizeof(int));
    int *free_cols = (int *)malloc((size_t)ncols * sizeof(int));
    int piv_row = 0, nfree = 0;

    for (int col = 0; col < ncols && piv_row < nrows; col++) {
        int w = col >> 6;
        uint64_t bit = 1ULL << (col & 63);
        int found = -1, val = 0;
        for (int r = piv_row; r < nrows; r++) {
            if (lo[(size_t)r * nwords + w] & bit) { found = r; val = 1; break; }
            if (hi[(size_t)r * nwords + w] & bit) { found = r; val = 2; break; }
        }
        if (found == -1) { free_cols[nfree++] = col; continue; }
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
            for (int j = w; j < nwords; j++) {
                uint64_t t = plo[j]; plo[j] = phi[j]; phi[j] = t;
            }
        }
        #pragma omp parallel for schedule(static) if (nrows - piv_row > 256)
        for (int r = piv_row + 1; r < nrows; r++) {
            uint64_t *rlo = lo + (size_t)r * nwords;
            uint64_t *rhi = hi + (size_t)r * nwords;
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
        piv_col[piv_row++] = col;
    }
    for (int col = (piv_row > 0 ? piv_col[piv_row - 1] + 1 : 0); col < ncols; col++) {
        /* Any remaining columns after piv_row == nrows */
        int already = 0;
        for (int k = 0; k < nfree; k++) if (free_cols[k] == col) { already = 1; break; }
        if (!already) free_cols[nfree++] = col;
    }

    /* Check consistency in remaining rows */
    int rw = ncols >> 6;
    uint64_t rbit = 1ULL << (ncols & 63);
    for (int r = piv_row; r < nrows; r++) {
        if ((lo[(size_t)r * nwords + rw] & rbit) || (hi[(size_t)r * nwords + rw] & rbit)) {
            fprintf(stderr, "FATAL: GF(3) system inconsistent!\n");
            exit(1);
        }
    }

    int corank = ncols - piv_row;
    if (corank != nfree) { fprintf(stderr, "FATAL: GF(3) nfree mismatch\n"); exit(1); }

    int total_sols = 1;
    for (int i = 0; i < corank; i++) total_sols *= 3;
    if (total_sols > max_sols) {
        fprintf(stderr, "FATAL: GF(3) corank %d too large\n", corank);
        exit(1);
    }

    for (int s = 0; s < total_sols; s++) {
        uint8_t *x = sols_out + (size_t)s * ncols;
        memset(x, 0, (size_t)ncols);
        int tmp = s;
        for (int i = 0; i < corank; i++) {
            x[free_cols[i]] = (uint8_t)(tmp % 3);
            tmp /= 3;
        }
        for (int r = piv_row - 1; r >= 0; r--) {
            const uint64_t *rlo = lo + (size_t)r * nwords;
            const uint64_t *rhi = hi + (size_t)r * nwords;
            int pc = piv_col[r];
            int rv = (rlo[rw] & rbit) ? 1 : ((rhi[rw] & rbit) ? 2 : 0);
            int sum = 0;
            for (int c = pc + 1; c < ncols; c++) {
                if (!x[c]) continue;
                int cw = c >> 6; uint64_t cbit = 1ULL << (c & 63);
                int a = (rlo[cw] & cbit) ? 1 : ((rhi[cw] & cbit) ? 2 : 0);
                sum += a * x[c];
            }
            int val = (rv - (sum % 3) + 3) % 3;
            x[pc] = (uint8_t)val;
        }
    }
    *nsols = total_sols;

    free(lo); free(hi); free(piv_col); free(free_cols);
    return corank;
}

/*
 * Exact unit-pivot panel Gaussian elimination mod M = p^e (p_unit = p) using IEEE-754 double.
 * Exactness guarantee: B * (M - 1)^2 + (M - 1) < 2^51 < 2^53.
 * Breaks panel whenever a free column is hit, so every pivot row 0..piv_row-1 is
 * 100% exact across ALL columns for back-substitution (even when e >= 2!).
 *
 * Returns rank (= piv_row). Sets *bottom_nonzero.
 * If corank == 1 and *bottom_nonzero == 0, extracts exact kernel vector into ker_out[0..ncols-1].
 */
static int solve_kernel_mod_pe(double *A, int nrows, int ncols, uint64_t M, uint64_t p_unit,
                               int *bottom_nonzero, uint64_t *ker_out) {
    double M2 = (double)M * (double)M;
    int B = 64;
    if (M2 * 64.0 > 1.0e15) {
        B = (int)(1.0e15 / M2);
        if (B < 1) B = 1;
    }
    double *Lbuf = (double *)malloc((size_t)nrows * B * sizeof(double));
    double *Ubuf = (double *)malloc((size_t)B * ncols * sizeof(double));
    int *piv_col = (int *)malloc((size_t)ncols * sizeof(int));
    int *free_cols = (int *)malloc((size_t)ncols * sizeof(int));
    int piv_row = 0, col = 0, nfree = 0;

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
            if (found == -1) {
                /* Flush panel before skipping free column so trailing rows are exact! */
                free_cols[nfree++] = col;
                col++;
                break;
            }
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
                rp[c] = (double)v;
                up[c] = (double)v;
            }
            for (int r = piv_row + 1; r < nrows; r++) {
                uint64_t fac = (uint64_t)A[(size_t)r * ncols + col];
                A[(size_t)r * ncols + col] = 0.0;
                Lbuf[(size_t)r * B + b_cnt] = (double)((fac == 0) ? 0 : (M - fac));
            }
            piv_col[piv_row] = col;
            piv_row++;
            b_cnt++;
            col++;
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
    while (col < ncols) { free_cols[nfree++] = col++; }

    int bnz = 0;
    for (int r = piv_row; r < nrows; r++) {
        for (int c = 0; c < ncols; c++) {
            if (((uint64_t)A[(size_t)r * ncols + c]) % M != 0) bnz++;
        }
    }
    *bottom_nonzero = bnz;

    if (nfree == 1 && bnz == 0 && ker_out != NULL) {
        memset(ker_out, 0, (size_t)ncols * sizeof(uint64_t));
        ker_out[free_cols[0]] = 1;
        for (int r = piv_row - 1; r >= 0; r--) {
            int pc = piv_col[r];
            const double *row = A + (size_t)r * ncols;
            uint64_t acc = 0;
            for (int c = pc + 1; c < ncols; c++) {
                if (ker_out[c] == 0) continue;
                uint64_t a = ((uint64_t)row[c]) % M;
                if (a) acc = (acc + mulmod64(a, ker_out[c], M)) % M;
            }
            ker_out[pc] = (acc == 0) ? 0 : (M - acc);
        }
    }

    free(Lbuf); free(Ubuf); free(piv_col); free(free_cols);
    return piv_row;
}

/* ==================== Backtracking State & Exact Bruck Result 9 ==================== */

typedef struct {
    int p0, r0, m;
    int v1, v2;
    uint64_t V;
    int *D0;           /* size m + 1 */
    uint8_t *is_D0;
    int half_v1;       /* (v1 - 1) / 2 */

    /* Codomain p0-orbits on K(D0) \ {0} */
    int nY0;
    int *orb_st, *orb_len, *orb_el;

    /* Domain <-1, p0>-orbits on Z_{v1} \ {0} */
    int *x_to_doid;    /* size v1 */
    int *doid_size;    /* size of <-1, p0>-orbit (2 * orbit_len of pairs) */
    int ndoids;

    /* Candidate lists per codomain orbit j */
    int *cand_st, *cand_cnt;
    int *cands;        /* canonical r in [1, half_v1] */

    /* Mutable backtracking state */
    uint64_t *used_diff;   /* bitset of size (half_v1 + 1) * v2 bits */
    uint64_t *undo_stack;  /* bit indices set in used_diff */
    size_t undo_top;
    size_t undo_cap;

    int *assigned_x;       /* canonical x in [1, half_v1] currently assigned */
    int *assigned_y;       /* corresponding y = f(x) */
    int n_assigned;        /* number of assigned pairs {+-x} */

    uint8_t *used_doid;    /* domain orbit used? */
    uint8_t *used_x;       /* canonical x in [1, half_v1] used? */
    int *orb_choice;       /* chosen r for codomain orbit j, or -1 */

    /* Statistics & stored solutions */
    uint64_t nodes;
    int max_sols;
    int nsols;
    int **sols_f;          /* sols_f[s][x] = f(x) for x = 1..v1-1 */
} SearchCtx;

static inline int bit_test_and_set(SearchCtx *ctx, uint64_t idx) {
    uint64_t w = idx >> 6;
    uint64_t b = 1ULL << (idx & 63);
    if (ctx->used_diff[w] & b) return 0; /* collision! */
    ctx->used_diff[w] |= b;
    ctx->undo_stack[ctx->undo_top++] = idx;
    return 1;
}

static inline void rollback_to(SearchCtx *ctx, size_t mark) {
    while (ctx->undo_top > mark) {
        uint64_t idx = ctx->undo_stack[--ctx->undo_top];
        ctx->used_diff[idx >> 6] &= ~(1ULL << (idx & 63));
    }
}

/* Add a single pair { (+x, y), (-x, y) } with 1 <= x <= half_v1; returns 1 on success, 0 on collision (with full rollback). */
static int add_pair(SearchCtx *ctx, int x, int y) {
    if (ctx->used_x[x]) return 0;
    size_t mark = ctx->undo_top;
    int v1 = ctx->v1, v2 = ctx->v2, hv1 = ctx->half_v1;

    /* 1. Type B differences against {0} x D0 */
    const int *D0 = ctx->D0;
    int d0len = ctx->m + 1;
    uint64_t row_x = (uint64_t)x * (uint64_t)v2;
    for (int i = 0; i < d0len; i++) {
        int b = D0[i];
        int d2a = y - b; if (d2a < 0) d2a += v2;
        if (!bit_test_and_set(ctx, row_x + (uint64_t)d2a)) { rollback_to(ctx, mark); return 0; }
        int d2b = b - y; if (d2b < 0) d2b += v2;
        if (!bit_test_and_set(ctx, row_x + (uint64_t)d2b)) { rollback_to(ctx, mark); return 0; }
    }

    /* 2. Internal Type C difference: (+x, y) - (-x, y) = (2x, 0) */
    int d1_int = 2 * x;
    if (d1_int > hv1) d1_int = v1 - d1_int;
    if (!bit_test_and_set(ctx, (uint64_t)d1_int * (uint64_t)v2)) { rollback_to(ctx, mark); return 0; }

    /* 3. Cross Type C differences against all previously assigned pairs {+-x', y'} */
    int na = ctx->n_assigned;
    const int *ax = ctx->assigned_x;
    const int *ay = ctx->assigned_y;
    for (int i = 0; i < na; i++) {
        int xp = ax[i];
        int yp = ay[i];
        int dy = y - yp; if (dy < 0) dy += v2;
        int ndy = (dy == 0) ? 0 : (v2 - dy);

        /* Difference x - xp */
        int d1 = (x > xp) ? (x - xp) : (xp - x);
        uint64_t base1 = (uint64_t)d1 * (uint64_t)v2;
        if (!bit_test_and_set(ctx, base1 + (uint64_t)dy)) { rollback_to(ctx, mark); return 0; }
        if (!bit_test_and_set(ctx, base1 + (uint64_t)ndy)) { rollback_to(ctx, mark); return 0; }

        /* Sum x + xp */
        int s1 = x + xp;
        if (s1 > hv1) s1 = v1 - s1;
        uint64_t base2 = (uint64_t)s1 * (uint64_t)v2;
        if (!bit_test_and_set(ctx, base2 + (uint64_t)dy)) { rollback_to(ctx, mark); return 0; }
        if (!bit_test_and_set(ctx, base2 + (uint64_t)ndy)) { rollback_to(ctx, mark); return 0; }
    }

    ctx->used_x[x] = 1;
    ctx->assigned_x[ctx->n_assigned] = x;
    ctx->assigned_y[ctx->n_assigned] = y;
    ctx->n_assigned++;
    return 1;
}

static int add_orbit(SearchCtx *ctx, int j, int r, size_t *out_diff_mark, int *out_pair_mark) {
    int doid = ctx->x_to_doid[r];
    if (ctx->used_doid[doid]) return 0;
    *out_diff_mark = ctx->undo_top;
    *out_pair_mark = ctx->n_assigned;

    int st = ctx->orb_st[j], len = ctx->orb_len[j];
    int v1 = ctx->v1, hv1 = ctx->half_v1, p0 = ctx->p0;
    int cur = r;
    for (int k = 0; k < len; k++) {
        int x = (cur <= hv1) ? cur : (v1 - cur);
        int y = ctx->orb_el[st + k];
        if (!add_pair(ctx, x, y)) {
            /* Roll back pairs added so far in this orbit */
            while (ctx->n_assigned > *out_pair_mark) {
                ctx->n_assigned--;
                ctx->used_x[ctx->assigned_x[ctx->n_assigned]] = 0;
            }
            rollback_to(ctx, *out_diff_mark);
            return 0;
        }
        cur = (int)(((int64_t)cur * p0) % v1);
    }
    ctx->used_doid[doid] = 1;
    ctx->orb_choice[j] = r;
    return 1;
}

static void undo_orbit(SearchCtx *ctx, int j, int r, size_t diff_mark, int pair_mark) {
    ctx->orb_choice[j] = -1;
    ctx->used_doid[ctx->x_to_doid[r]] = 0;
    while (ctx->n_assigned > pair_mark) {
        ctx->n_assigned--;
        ctx->used_x[ctx->assigned_x[ctx->n_assigned]] = 0;
    }
    rollback_to(ctx, diff_mark);
}

/* Probe whether assigning (j, r) is immediately consistent (100% lossless forward check) */
static int probe_orbit(SearchCtx *ctx, int j, int r) {
    size_t dm; int pm;
    if (!add_orbit(ctx, j, r, &dm, &pm)) return 0;
    undo_orbit(ctx, j, r, dm, pm);
    return 1;
}

static void backtrack(SearchCtx *ctx, int remaining) {
    ctx->nodes++;
    if (remaining == 0) {
        if (ctx->n_assigned != ctx->half_v1) {
            fprintf(stderr, "FATAL: incomplete assignment %d != %d\n", ctx->n_assigned, ctx->half_v1);
            exit(1);
        }
        if (ctx->nsols >= ctx->max_sols) {
            fprintf(stderr, "FATAL: exceeded max_sols=%d\n", ctx->max_sols);
            exit(1);
        }
        int *f_arr = (int *)malloc((size_t)ctx->v1 * sizeof(int));
        f_arr[0] = -1;
        for (int i = 0; i < ctx->n_assigned; i++) {
            int x = ctx->assigned_x[i], y = ctx->assigned_y[i];
            f_arr[x] = y;
            f_arr[ctx->v1 - x] = y;
        }
        ctx->sols_f[ctx->nsols++] = f_arr;
        return;
    }

    /*
     * Exact MRV + lossless 1-step forward-checking (unit propagation):
     *   1. First check if any undecided orbit has 0 or 1 unused-doid candidates.
     *   2. Otherwise probe candidates of undecided orbits until we find one with
     *      0 feasible candidates (immediate prune!) or 1 feasible candidate (forced!),
     *      stopping early on the first forced orbit.
     *   3. If all undecided orbits have >= 2 feasible candidates, branch on the first one.
     */
    int best_j = -1;
    int best_cnt = 1000000000;
    int best_cands[64];

    for (int j = 0; j < ctx->nY0; j++) {
        if (ctx->orb_choice[j] >= 0) continue;
        int st = ctx->cand_st[j], cnt = ctx->cand_cnt[j];
        int avail = 0, last_r = -1;
        for (int k = 0; k < cnt; k++) {
            int r = ctx->cands[st + k];
            if (!ctx->used_doid[ctx->x_to_doid[r]]) { avail++; last_r = r; }
        }
        if (avail == 0) return; /* dead end */
        if (avail == 1) {
            size_t dm; int pm;
            if (add_orbit(ctx, j, last_r, &dm, &pm)) {
                backtrack(ctx, remaining - 1);
                undo_orbit(ctx, j, last_r, dm, pm);
            }
            return;
        }
        if (best_j == -1) best_j = j;
    }

    /* Forward check: find an undecided orbit with <= 1 immediately consistent candidate */
    int fc_best_j = -1;
    for (int j = 0; j < ctx->nY0; j++) {
        if (ctx->orb_choice[j] >= 0) continue;
        int st = ctx->cand_st[j], cnt = ctx->cand_cnt[j];
        int feas = 0, feas_cands[64];
        for (int k = 0; k < cnt; k++) {
            int r = ctx->cands[st + k];
            if (ctx->used_doid[ctx->x_to_doid[r]]) continue;
            if (probe_orbit(ctx, j, r)) {
                if (feas < 64) feas_cands[feas] = r;
                feas++;
            }
        }
        if (feas == 0) return; /* immediate contradiction! */
        if (feas == 1) {
            size_t dm; int pm;
            if (add_orbit(ctx, j, feas_cands[0], &dm, &pm)) {
                backtrack(ctx, remaining - 1);
                undo_orbit(ctx, j, feas_cands[0], dm, pm);
            }
            return;
        }
        if (feas < best_cnt) {
            best_cnt = feas;
            fc_best_j = j;
            for (int k = 0; k < feas && k < 64; k++) best_cands[k] = feas_cands[k];
            /* If we only have 2-candidate orbits and already tried 16 orbits without unit prop, branch! */
            if (best_cnt == 2 && j > best_j + 16) break;
        }
    }

    int j = fc_best_j;
    for (int k = 0; k < best_cnt; k++) {
        int r = best_cands[k];
        size_t dm; int pm;
        if (add_orbit(ctx, j, r, &dm, &pm)) {
            backtrack(ctx, remaining - 1);
            undo_orbit(ctx, j, r, dm, pm);
        }
    }
}

/* ==================== Independent Verification of Solutions ==================== */

static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x < y) ? -1 : ((x > y) ? 1 : 0);
}

/*
 * Independent Check 1: Direct Z_V planar difference set check!
 * Lifts D = ({0} x D0) U {(x, f[x]) : x != 0} to B in Z_V via CRT,
 * and checks directly in a raw V-bit bitset that ALL (q+1)*q = V - 1
 * ordered differences b_i - b_j mod V (i != j) are distinct and nonzero.
 */
static void verify_direct_ZV_pds(int m, int v1, int v2, uint64_t V,
                                 const int *D0, const int *f_arr) {
    uint64_t q = (uint64_t)m * (uint64_t)m;
    int Bsize = (int)(q + 1);
    uint64_t *B = (uint64_t *)malloc((size_t)Bsize * sizeof(uint64_t));

    /* CRT lift: x = (a * v2 * inv(v2, v1) + b * v1 * inv(v1, v2)) mod V */
    uint64_t e1 = (uint64_t)v2 * invmod64((uint64_t)v2, (uint64_t)v1);
    uint64_t e2 = (uint64_t)v1 * invmod64((uint64_t)v1, (uint64_t)v2);
    int idx = 0;
    for (int i = 0; i <= m; i++) {
        B[idx++] = mulmod64((uint64_t)D0[i], e2, V);
    }
    for (int x = 1; x < v1; x++) {
        uint64_t val = (mulmod64((uint64_t)x, e1, V) + mulmod64((uint64_t)f_arr[x], e2, V)) % V;
        B[idx++] = val;
    }
    if (idx != Bsize) { fprintf(stderr, "FATAL: CRT lift size\n"); exit(1); }
    qsort(B, (size_t)Bsize, sizeof(uint64_t), cmp_u64);
    for (int i = 1; i < Bsize; i++) {
        if (B[i] == B[i - 1]) { fprintf(stderr, "FATAL: duplicate element in B\n"); exit(1); }
    }

    size_t nwords = (size_t)((V + 63) / 64);
    uint64_t *seen = (uint64_t *)calloc(nwords, sizeof(uint64_t));
    if (!seen) { fprintf(stderr, "FATAL: OOM allocating Z_V bitset\n"); exit(1); }

    uint64_t diff_cnt = 0;
    for (int i = 0; i < Bsize; i++) {
        uint64_t bi = B[i];
        for (int j = 0; j < Bsize; j++) {
            if (i == j) continue;
            uint64_t d = (bi >= B[j]) ? (bi - B[j]) : (bi + V - B[j]);
            uint64_t w = d >> 6, bit = 1ULL << (d & 63);
            if (d == 0 || (seen[w] & bit)) {
                fprintf(stderr, "FATAL: direct Z_V PDS check FAILED at d=%llu!\n",
                        (unsigned long long)d);
                exit(1);
            }
            seen[w] |= bit;
            diff_cnt++;
        }
    }
    if (diff_cnt != V - 1) {
        fprintf(stderr, "FATAL: diff_cnt %llu != V-1\n", (unsigned long long)diff_cnt);
        exit(1);
    }
    free(seen);
    free(B);
}

/*
 * Independent Check 2: Normalize genuine Singer PDS B_S to have Baer subplane D0,
 * and verify explicit first-coordinate dilation a_dil giving EXACT set equality
 * f_sol(a_dil * x) = f_Singer_norm(x) for every x in Z_{v1} \ {0}.
 */
static void build_normalized_singer_f(int p0, int r0, uint64_t seed_offset,
                                      int m, int v1, int v2, const int *D0, const uint8_t *is_D0,
                                      int *f_singer_norm, int *out_r, int *out_g) {
    int Bsize = 0;
    uint64_t *B_S = build_singer_pds_q(p0, r0, seed_offset, &Bsize);

    /* Extract Baer subplane of B_S: elements with x % v1 == 0 */
    int *D_S = (int *)malloc((size_t)(m + 1) * sizeof(int));
    int ds_cnt = 0;
    int *f_raw = (int *)malloc((size_t)v1 * sizeof(int));
    for (int i = 0; i < v1; i++) f_raw[i] = -1;
    for (int i = 0; i < Bsize; i++) {
        int a = (int)(B_S[i] % (uint64_t)v1);
        int b = (int)(B_S[i] % (uint64_t)v2);
        if (a == 0) {
            if (ds_cnt >= m + 1) { fprintf(stderr, "FATAL: B_S Baer > m+1\n"); exit(1); }
            D_S[ds_cnt++] = b;
        } else {
            if (f_raw[a] != -1) { fprintf(stderr, "FATAL: B_S not graph\n"); exit(1); }
            f_raw[a] = b;
        }
    }
    free(B_S);
    if (ds_cnt != m + 1) { fprintf(stderr, "FATAL: B_S Baer size %d != %d\n", ds_cnt, m + 1); exit(1); }

    /* Find (r, g) with r * D_S + g = D0 (mod v2), g in {0, v2/3, 2*v2/3} if 3|v2 else {0} */
    int a_unit = -1;
    for (int i = 0; i <= m; i++) {
        if (gcd64((uint64_t)D_S[i], (uint64_t)v2) == 1) { a_unit = D_S[i]; break; }
    }
    if (a_unit < 0) { fprintf(stderr, "FATAL: no unit in D_S\n"); exit(1); }
    uint64_t inv_a = invmod64((uint64_t)a_unit, (uint64_t)v2);

    int g_cands[3] = {0, 0, 0};
    int ng = 1;
    if (v2 % 3 == 0) { g_cands[1] = v2 / 3; g_cands[2] = (2 * v2) / 3; ng = 3; }

    int found_r = -1, found_g = -1;
    for (int gi = 0; gi < ng && found_r < 0; gi++) {
        int g = g_cands[gi];
        for (int i = 0; i <= m; i++) {
            int diff = D0[i] - g;
            if (diff < 0) diff += v2;
            int r = (int)(((uint64_t)diff * inv_a) % (uint64_t)v2);
            if (gcd64((uint64_t)r, (uint64_t)v2) != 1) continue;
            int ok = 1;
            for (int j = 0; j <= m; j++) {
                int y = (int)(((uint64_t)r * (uint64_t)D_S[j] + (uint64_t)g) % (uint64_t)v2);
                if (!is_D0[y]) { ok = 0; break; }
            }
            if (ok) { found_r = r; found_g = g; break; }
        }
    }
    free(D_S);
    if (found_r < 0) {
        fprintf(stderr, "FATAL: could not align Singer Baer subplane to D0!\n");
        exit(1);
    }

    f_singer_norm[0] = -1;
    for (int x = 1; x < v1; x++) {
        f_singer_norm[x] = (int)(((uint64_t)found_r * (uint64_t)f_raw[x] + (uint64_t)found_g) % (uint64_t)v2);
    }
    free(f_raw);
    *out_r = found_r;
    *out_g = found_g;
}

static int verify_singer_equiv(int v1, const int *f_sol, const int *f_singer_norm, int *out_adil) {
    /* Find x_S = 1 -> y_star = f_singer_norm[1], find x with f_sol[x] == y_star */
    int y_star = f_singer_norm[1];
    int x_match[2] = {-1, -1};
    int nm = 0;
    for (int x = 1; x < v1; x++) {
        if (f_sol[x] == y_star) {
            if (nm < 2) x_match[nm] = x;
            nm++;
        }
    }
    if (nm != 2) return 0;
    /* Try a_dil = x_match[0] (so f_sol(a_dil * 1) = y_star = f_singer_norm(1)) */
    for (int k = 0; k < 2; k++) {
        int a = x_match[k];
        if (gcd64((uint64_t)a, (uint64_t)v1) != 1) continue;
        int ok = 1;
        for (int x = 1; x < v1; x++) {
            int ax = (int)(((int64_t)a * x) % v1);
            if (f_sol[ax] != f_singer_norm[x]) { ok = 0; break; }
        }
        if (ok) { *out_adil = a; return 1; }
    }
    return 0;
}

/* ==================== Main Certification Driver for One Order ==================== */

static void certify_order(int p0, int r0, uint64_t seed_offset) {
    double t_start = omp_get_wtime();
    int m = 1;
    for (int i = 0; i < r0; i++) m *= p0;
    int v1 = m * m - m + 1;
    int v2 = m * m + m + 1;
    uint64_t q = (uint64_t)m * (uint64_t)m;
    uint64_t V = (uint64_t)v1 * (uint64_t)v2;
    Factors facs = factor_u64((uint64_t)v1);

    printf("========================================================================\n");
    printf("CERTIFYING m = %d (%d^%d) => q = m^2 = %llu, V = %llu\n",
           m, p0, r0, (unsigned long long)q, (unsigned long long)V);
    printf("  v1 = %d = ", v1);
    for (int i = 0; i < facs.nf; i++) {
        if (i) printf(" * ");
        printf("%llu", (unsigned long long)facs.p[i]);
        if (facs.e[i] > 1) printf("^%d", facs.e[i]);
    }
    int expected_sols = 1 << (facs.nf - 1);
    printf(" (omega=%d, expected normalized sols = %d), v2 = %d\n",
           facs.nf, expected_sols, v2);
    fflush(stdout);

    /* Step 1: Canonical p0-fixed Singer Baer subplane D0 */
    int *D0 = (int *)malloc((size_t)(m + 1) * sizeof(int));
    uint8_t *is_D0 = (uint8_t *)calloc((size_t)v2, 1);
    build_singer_pds_m(p0, r0, seed_offset, D0, is_D0);

    uint8_t *in_sum = (uint8_t *)calloc((size_t)v2, 1);
    for (int i = 0; i <= m; i++) {
        int a = D0[i];
        for (int j = 0; j <= m; j++) {
            int s = a + D0[j]; if (s >= v2) s -= v2;
            in_sum[s] = 1;
        }
    }
    uint8_t *T = (uint8_t *)calloc((size_t)v2, 1);
    int k0_cnt = 0;
    for (int y = 0; y < v2; y++) {
        if (is_D0[y]) T[y] = 1;
        else if (!in_sum[(2 * y) % v2]) { T[y] = 2; k0_cnt++; }
    }
    free(in_sum);
    if (k0_cnt != (v1 - 1) / 2) {
        fprintf(stderr, "FATAL: |K0| = %d != %d\n", k0_cnt, (v1 - 1) / 2);
        exit(1);
    }

    /* Partition K(D0) \ {0} into <p0>-orbits */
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
            vis[cur] = 1;
            orb_el[pos++] = cur;
            len++;
            cur = (int)(((int64_t)p0 * cur) % v2);
        }
        orb_len[nY0] = len;
        nY0++;
    }
    free(vis);

    /* Non-redundant row representatives d under <-1, p0>, excluding m*d = d */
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
        dreps[nd0++] = d;
    }
    free(dvis);
    printf("  [Step 1] D0 built & verified (p0-fixed PDS): |K0|=%d, nY0=%d, nd0=%d (%.2fs)\n",
           k0_cnt, nY0, nd0, omp_get_wtime() - t_start);
    fflush(stdout);

    /* Step 2: Solve exact p0-invariant second-moment systems for every p^e || v1 */
    double t_la = omp_get_wtime();
    uint64_t **vp_norm = (uint64_t **)calloc((size_t)facs.nf, sizeof(uint64_t *));
    int has_p3 = 0;
    int n_z3_admissible = 0;
    uint8_t *z3_admissible = NULL;

    for (int fi = 0; fi < facs.nf; fi++) {
        uint64_t p = facs.p[fi];
        int e = facs.e[fi];
        uint64_t pe = facs.pe[fi];

        if (p == 3) {
            has_p3 = 1;
            uint8_t *mat3 = (uint8_t *)malloc((size_t)nd0 * nY0);
            uint8_t *rhs3 = (uint8_t *)malloc((size_t)nd0);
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
                int r = (1 - (T[d] + T[v2 - d])) % 3;
                if (r < 0) r += 3;
                rhs3[i] = (uint8_t)r;
            }
            uint8_t *all_sols = (uint8_t *)malloc((size_t)9 * nY0);
            int nsols3 = 0;
            int co3 = solve_gf3(mat3, rhs3, nd0, nY0, all_sols, 9, &nsols3);
            free(mat3); free(rhs3);

            z3_admissible = (uint8_t *)malloc((size_t)nsols3 * nY0);
            n_z3_admissible = 0;
            for (int s = 0; s < nsols3; s++) {
                const uint8_t *sol = all_sols + (size_t)s * nY0;
                int ok = 1;
                for (int j = 0; j < nY0; j++) {
                    if (sol[j] == 2) { ok = 0; break; }
                }
                if (!ok) continue;
                /* Independent direct check on ALL d in 1..v2-1 */
                uint8_t *zfull = (uint8_t *)calloc((size_t)v2, 1);
                zfull[0] = 1;
                for (int j = 0; j < nY0; j++) {
                    int st = orb_st[j], len = orb_len[j];
                    for (int k = 0; k < len; k++) zfull[orb_el[st + k]] = sol[j];
                }
                for (int d = 1; d < v2; d++) {
                    int acc = 0;
                    for (int y = 0; y < v2; y++) {
                        if (!zfull[y]) continue;
                        int a = y + d; if (a >= v2) a -= v2;
                        int b = y - d; if (b < 0) b += v2;
                        acc += zfull[y] * (T[a] + T[b]);
                    }
                    if (acc % 3 != 1) {
                        fprintf(stderr, "FATAL: GF(3) direct check failed at d=%d\n", d);
                        exit(1);
                    }
                }
                free(zfull);
                memcpy(z3_admissible + (size_t)n_z3_admissible * nY0, sol, (size_t)nY0);
                n_z3_admissible++;
            }
            free(all_sols);
            printf("  [Step 2] p=3: corank=%d, total_sols=%d, admissible({0,1})=%d\n",
                   co3, nsols3, n_z3_admissible);
            fflush(stdout);
        } else {
            /* Filter rows where p0^(3*r0/2) * d == +-d for even r0 (identically 0 mod p^e) */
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
            uint64_t wpe = ((uint64_t)p0 * (uint64_t)p0) % pe;
            int *act = (int *)malloc((size_t)nY0 * sizeof(int));
            int nact = 0;
            for (int j = 0; j < nY0; j++) {
                uint64_t pow_l = powmod64(wpe, (uint64_t)orb_len[j], pe);
                if (pow_l % p == 1) {
                    if (pow_l != 1) {
                        fprintf(stderr, "FATAL: partial p-torsion orbit len %d mod %llu\n",
                                orb_len[j], (unsigned long long)pe);
                        exit(1);
                    }
                    act[nact++] = j;
                }
            }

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
                        acc = (acc + lp * (uint64_t)(T[a] + T[b])) % pe;
                        lp = mulmod64(lp, wpe, pe);
                    }
                    row[jj] = (double)acc;
                }
            }

            int bnz = 0;
            uint64_t *ker = (uint64_t *)malloc((size_t)nact * sizeof(uint64_t));
            int rk = solve_kernel_mod_pe(A, nr, nact, pe, p, &bnz, ker);
            free(A);
            int co = nact - rk;
            if (co != 1 || bnz != 0) {
                fprintf(stderr, "FATAL: p=%llu^%d FAILED rank-1 free check: rk=%d/%d bnz=%d\n",
                        (unsigned long long)p, e, rk, nact, bnz);
                exit(1);
            }

            /* Expand to all nY0 orbits & normalize first unit coordinate to 1 */
            vp_norm[fi] = (uint64_t *)calloc((size_t)nY0, sizeof(uint64_t));
            int j_unit = -1;
            for (int jj = 0; jj < nact; jj++) {
                if (ker[jj] % p != 0) { j_unit = jj; break; }
            }
            if (j_unit < 0) { fprintf(stderr, "FATAL: kernel has no unit entry\n"); exit(1); }
            uint64_t inv_u = invmod64(ker[j_unit], pe);
            for (int jj = 0; jj < nact; jj++) {
                vp_norm[fi][act[jj]] = mulmod64(ker[jj], inv_u, pe);
            }
            free(ker);

            /* Self-certify kernel vector on ALL d in 1..v2-1 (including skipped rows!) */
            uint64_t *zfull = (uint64_t *)calloc((size_t)v2, sizeof(uint64_t));
            for (int j = 0; j < nY0; j++) {
                uint64_t val = vp_norm[fi][j];
                int st = orb_st[j], len = orb_len[j];
                uint64_t lp = 1;
                for (int k = 0; k < len; k++) {
                    zfull[orb_el[st + k]] = mulmod64(val, lp, pe);
                    lp = mulmod64(lp, wpe, pe);
                }
            }
            #pragma omp parallel for schedule(static)
            for (int d = 1; d < v2; d++) {
                uint64_t acc = 0;
                for (int y = 1; y < v2; y++) {
                    if (T[y] != 2) continue;
                    int a = y + d; if (a >= v2) a -= v2;
                    int b = y - d; if (b < 0) b += v2;
                    acc = (acc + zfull[y] * (uint64_t)(T[a] + T[b])) % pe;
                }
                if (acc != 0) {
                    fprintf(stderr, "FATAL: kernel self-check failed mod %llu at d=%d\n",
                            (unsigned long long)pe, d);
                    exit(1);
                }
            }
            free(zfull);

            /* Verify every coordinate is a quadratic residue mod p^e */
            for (int j = 0; j < nY0; j++) {
                uint64_t sr[64];
                int nsr = sqrts_mod_prime_power(vp_norm[fi][j], p, e, pe, sr, 64);
                if (nsr == 0) {
                    fprintf(stderr, "FATAL: non-square in normalized kernel mod %llu at j=%d\n",
                            (unsigned long long)pe, j);
                    exit(1);
                }
            }
            printf("  [Step 2] p=%llu^%d (%dx%d): rk=%d, co=1, bnz=0, self-checked on all %d rows & all QR!\n",
                   (unsigned long long)p, e, nr, nact, rk, v2 - 1);
            fflush(stdout);
            free(rows_use);
            free(act);
        }
    }
    printf("  [Step 2 done in %.2fs]\n", omp_get_wtime() - t_la);
    fflush(stdout);

    /* Step 3: Build domain <-1, p0>-orbits on Z_{v1} \ {0} */
    int half_v1 = (v1 - 1) / 2;
    int *x_to_doid = (int *)malloc((size_t)v1 * sizeof(int));
    int *doid_size = (int *)malloc((size_t)v1 * sizeof(int));
    for (int i = 0; i < v1; i++) x_to_doid[i] = -1;
    int ndoids = 0;
    for (int x = 1; x <= half_v1; x++) {
        if (x_to_doid[x] != -1) continue;
        if (has_p3 && x == v1 / 3) continue; /* pre-assigned to y = 0 */
        int cur = x, sz = 0;
        while (x_to_doid[cur] == -1) {
            x_to_doid[cur] = ndoids;
            x_to_doid[v1 - cur] = ndoids;
            sz += 2;
            cur = (int)(((int64_t)cur * p0) % v1);
        }
        doid_size[ndoids++] = sz;
    }

    /* Step 4: For each admissible z3 branch (1 branch if 3\nmid v1 or co3==0), run exact search */
    int n_z3_branches = has_p3 ? n_z3_admissible : 1;
    int total_solutions = 0;
    int **all_found_f = (int **)malloc(64 * sizeof(int *));
    uint64_t total_nodes = 0;
    double t_bt = omp_get_wtime();

    for (int zb = 0; zb < n_z3_branches; zb++) {
        /* Assemble z_v1[j] via CRT & enumerate ALL candidate r in [1, half_v1] per orbit j */
        int *cand_st = (int *)malloc((size_t)(nY0 + 1) * sizeof(int));
        int *cand_cnt = (int *)malloc((size_t)nY0 * sizeof(int));
        int cand_cap = nY0 * 16 + 64;
        int *cands = (int *)malloc((size_t)cand_cap * sizeof(int));
        int cpos = 0;
        int max_c = 0, single_c = 0, empty_c = 0;

        for (int j = 0; j < nY0; j++) {
            /* Compute all square roots mod each prime power p_i^{e_i} and combine via CRT */
            uint64_t cur_r[128] = {0};
            int ncur = 1;
            uint64_t cur_mod = 1;

            for (int fi = 0; fi < facs.nf; fi++) {
                uint64_t p = facs.p[fi], pe = facs.pe[fi];
                int e = facs.e[fi];
                uint64_t val = (p == 3)
                    ? (uint64_t)z3_admissible[(size_t)zb * nY0 + j]
                    : vp_norm[fi][j];
                uint64_t sr[64];
                int nsr = sqrts_mod_prime_power(val, p, e, pe, sr, 64);

                uint64_t next_r[128];
                int nnext = 0;
                uint64_t inv_cm = invmod64(cur_mod % pe, pe);
                uint64_t next_mod = cur_mod * pe;
                for (int a = 0; a < ncur; a++) {
                    for (int b = 0; b < nsr; b++) {
                        uint64_t diff = (sr[b] + pe - (cur_r[a] % pe)) % pe;
                        uint64_t k = mulmod64(diff, inv_cm, pe);
                        uint64_t comb = cur_r[a] + k * cur_mod;
                        if (nnext >= 128) { fprintf(stderr, "FATAL: too many CRT roots\n"); exit(1); }
                        next_r[nnext++] = comb;
                    }
                }
                memcpy(cur_r, next_r, (size_t)nnext * sizeof(uint64_t));
                ncur = nnext;
                cur_mod = next_mod;
            }

            cand_st[j] = cpos;
            int kept = 0;
            for (int a = 0; a < ncur; a++) {
                int r = (int)cur_r[a];
                if (r < 1 || r > half_v1) continue;
                int doid = x_to_doid[r];
                if (doid < 0) continue;
                if (doid_size[doid] != 2 * orb_len[j]) continue;
                if (cpos >= cand_cap) {
                    cand_cap *= 2;
                    cands = (int *)realloc(cands, (size_t)cand_cap * sizeof(int));
                }
                cands[cpos++] = r;
                kept++;
            }
            cand_cnt[j] = kept;
            if (kept > max_c) max_c = kept;
            if (kept == 1) single_c++;
            if (kept == 0) empty_c++;
        }

        if (empty_c > 0) {
            printf("  [Step 4] z3-branch %d/%d: %d orbits have 0 candidates => pruned!\n",
                   zb + 1, n_z3_branches, empty_c);
            free(cand_st); free(cand_cnt); free(cands);
            continue;
        }

        /* Special ultra-fast path when EVERY orbit has EXACTLY 1 candidate (e.g. prime v1: m=81, 169!) */
        if (single_c == nY0) {
            printf("  [Step 4] z3-branch %d/%d: ALL %d orbits have |C_j| = 1 => ZERO BACKTRACKING!\n",
                   zb + 1, n_z3_branches, nY0);
            fflush(stdout);
            int *f_arr = (int *)malloc((size_t)v1 * sizeof(int));
            for (int x = 0; x < v1; x++) f_arr[x] = -1;
            if (has_p3) { f_arr[v1 / 3] = 0; f_arr[v1 - v1 / 3] = 0; }
            int ok = 1;
            for (int j = 0; j < nY0 && ok; j++) {
                int r = cands[cand_st[j]];
                int st = orb_st[j], len = orb_len[j];
                int cur = r;
                for (int k = 0; k < len; k++) {
                    int y = orb_el[st + k];
                    if (f_arr[cur] != -1 || f_arr[v1 - cur] != -1) { ok = 0; break; }
                    f_arr[cur] = y;
                    f_arr[v1 - cur] = y;
                    cur = (int)(((int64_t)cur * p0) % v1);
                }
            }
            for (int x = 1; x < v1; x++) if (f_arr[x] == -1) ok = 0;
            if (ok) {
                all_found_f[total_solutions++] = f_arr;
            } else {
                free(f_arr);
            }
            total_nodes += 1;
            free(cand_st); free(cand_cnt); free(cands);
            continue;
        }

        /* General exact backtracking with flat used_diff bitset */
        SearchCtx ctx;
        memset(&ctx, 0, sizeof(ctx));
        ctx.p0 = p0; ctx.r0 = r0; ctx.m = m;
        ctx.v1 = v1; ctx.v2 = v2; ctx.V = V;
        ctx.D0 = D0; ctx.is_D0 = is_D0; ctx.half_v1 = half_v1;
        ctx.nY0 = nY0; ctx.orb_st = orb_st; ctx.orb_len = orb_len; ctx.orb_el = orb_el;
        ctx.x_to_doid = x_to_doid; ctx.doid_size = doid_size; ctx.ndoids = ndoids;
        ctx.cand_st = cand_st; ctx.cand_cnt = cand_cnt; ctx.cands = cands;

        size_t nbits = (size_t)(half_v1 + 1) * (size_t)v2;
        ctx.used_diff = (uint64_t *)calloc((nbits + 63) / 64, sizeof(uint64_t));
        ctx.undo_cap = nbits + 64;
        ctx.undo_stack = (uint64_t *)malloc(ctx.undo_cap * sizeof(uint64_t));
        ctx.assigned_x = (int *)malloc((size_t)(half_v1 + 1) * sizeof(int));
        ctx.assigned_y = (int *)malloc((size_t)(half_v1 + 1) * sizeof(int));
        ctx.used_doid = (uint8_t *)calloc((size_t)ndoids, 1);
        ctx.used_x = (uint8_t *)calloc((size_t)(half_v1 + 1), 1);
        ctx.orb_choice = (int *)malloc((size_t)nY0 * sizeof(int));
        for (int j = 0; j < nY0; j++) ctx.orb_choice[j] = -1;
        ctx.max_sols = 64;
        ctx.sols_f = (int **)malloc((size_t)ctx.max_sols * sizeof(int *));

        int pre_ok = 1;
        if (has_p3) pre_ok = add_pair(&ctx, v1 / 3, 0);
        if (pre_ok) backtrack(&ctx, nY0);

        printf("  [Step 4] z3-branch %d/%d: max|C_j|=%d, forced=%d/%d, nodes=%llu, sols=%d\n",
               zb + 1, n_z3_branches, max_c, single_c, nY0,
               (unsigned long long)ctx.nodes, ctx.nsols);
        fflush(stdout);

        total_nodes += ctx.nodes;
        for (int s = 0; s < ctx.nsols; s++) all_found_f[total_solutions++] = ctx.sols_f[s];

        free(ctx.used_diff); free(ctx.undo_stack);
        free(ctx.assigned_x); free(ctx.assigned_y);
        free(ctx.used_doid); free(ctx.used_x); free(ctx.orb_choice);
        free(ctx.sols_f);
        free(cand_st); free(cand_cnt); free(cands);
    }
    printf("  [Step 4 done in %.2fs: total_nodes=%llu, total_solutions=%d (expected %d)]\n",
           omp_get_wtime() - t_bt, (unsigned long long)total_nodes, total_solutions, expected_sols);
    fflush(stdout);

    if (total_solutions != expected_sols) {
        fprintf(stderr, "FATAL: solution count %d != expected %d!\n", total_solutions, expected_sols);
        exit(1);
    }

    /* Step 5: Independent full Z_V PDS verification + explicit Singer equivalence */
    double t_v = omp_get_wtime();
    int *f_singer_norm = (int *)malloc((size_t)v1 * sizeof(int));
    int r_align = 0, g_align = 0;
    build_normalized_singer_f(p0, r0, seed_offset, m, v1, v2, D0, is_D0,
                              f_singer_norm, &r_align, &g_align);
    double t_sg = omp_get_wtime();
    printf("  [Step 5a] Genuine Singer PDS over GF(%d^%d) built & aligned (r=%d, g=%d) in %.2fs\n",
           p0, 6 * r0, r_align, g_align, t_sg - t_v);
    fflush(stdout);

    int exact_identity_hit = 0;
    for (int s = 0; s < total_solutions; s++) {
        double ts0 = omp_get_wtime();
        verify_direct_ZV_pds(m, v1, v2, V, D0, all_found_f[s]);
        int a_dil = -1;
        int eq = verify_singer_equiv(v1, all_found_f[s], f_singer_norm, &a_dil);
        if (!eq) {
            fprintf(stderr, "FATAL: Solution #%d is NOT equivalent to Singer PDS!\n", s + 1);
            exit(1);
        }
        if (a_dil == 1 || a_dil == v1 - 1) exact_identity_hit = 1;
        printf("  [Step 5b] Sol #%d/%d: DIRECT Z_V PDS CHECK PASSED (%llu diffs) & EXACT SINGER EQUIV (a_dil=%d, a^2 mod v1=%llu) [%.2fs]\n",
               s + 1, total_solutions, (unsigned long long)(V - 1), a_dil,
               (unsigned long long)mulmod64((uint64_t)a_dil, (uint64_t)a_dil, (uint64_t)v1),
               omp_get_wtime() - ts0);
        fflush(stdout);
        free(all_found_f[s]);
    }
    free(all_found_f);
    free(f_singer_norm);

    /* Cleanup */
    for (int fi = 0; fi < facs.nf; fi++) free(vp_norm[fi]);
    free(vp_norm);
    free(z3_admissible);
    free(D0); free(is_D0); free(T);
    free(orb_st); free(orb_len); free(orb_el);
    free(dreps); free(x_to_doid); free(doid_size);

    printf("  ==> CERTIFIED: EVERY cyclic projective plane of order q = %d^2 = %llu is DESARGUESIAN!\n",
           m, (unsigned long long)q);
    printf("      (Assuming base case order m=%d; exact_identity_hit=%d; total=%.2fs)\n",
           m, exact_identity_hit, omp_get_wtime() - t_start);
    fflush(stdout);
}

int main(int argc, char **argv) {
    printf("certify_next_layer (OpenMP threads = %d)\n", omp_get_max_threads());
    if (argc >= 2 && strcmp(argv[1], "--validate") == 0) {
        int val[][2] = {{2,3}, {3,2}, {2,4}, {5,2}, {3,3}, {2,5}};
        for (int i = 0; i < 6; i++) certify_order(val[i][0], val[i][1], 0);
        return 0;
    }
    if (argc >= 2 && strcmp(argv[1], "--next") == 0) {
        uint64_t seed = (argc >= 3) ? (uint64_t)strtoull(argv[2], NULL, 10) : 0ULL;
        int orders[][2] = {{7,2}, {2,6}, {3,4}, {11,2}, {5,3}, {2,7}, {13,2}};
        for (int i = 0; i < 7; i++) certify_order(orders[i][0], orders[i][1], seed);
        return 0;
    }
    if (argc >= 4 && strcmp(argv[1], "--order") == 0) {
        int p0 = atoi(argv[2]);
        int r0 = atoi(argv[3]);
        uint64_t seed = (argc >= 5) ? (uint64_t)strtoull(argv[4], NULL, 10) : 0ULL;
        certify_order(p0, r0, seed);
        return 0;
    }
    fprintf(stderr, "Usage: %s [--validate | --next [seed] | --order p0 r0 [seed]]\n", argv[0]);
    return 1;
}
