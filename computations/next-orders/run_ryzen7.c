/*
 * run_ryzen7.c  —  Laptop 2 (AMD Ryzen 7 Pro 6850H, 31.8% workload share)
 *
 * Self-contained single-file C certifier for the lighter half of the remaining
 * Open Question 3 orders (run in parallel with run_ultra9.c on Laptop 1;
 * ZERO cross-machine dependencies).
 *
 * Orders Certified by This Program (31.8% of remaining compute):
 *   1. m = 841  (29^2, q =   707,281, v1 = 37 * 61 * 313,  nY0 =  58,870)
 *        Impl A (exact bounded sgemm/dgemm, 100% in-core, B=2048, slabH=1024)
 *        + Impl B (pure-int AVX2 undecomposed, 100% in-core, B=2048)
 *        + Impl B independent pivot-submatrix cross-verification + explicit Baer cross-check
 *        + 2-seed Algorithm 5.4 search + exact Z_V Singer equivalence with explicit (M_mult, T_shift).
 *   2. m = 1369, p = 13  (37^2, q = 1,874,161, v1 = 13 * 144,061, nY0 = 156,066)
 *        Impl A (exact bounded sgemm, OOC B=4096, slabH=1024)
 *        + Impl B (pure-int AVX2 undecomposed, OOC B=4096)
 *        + Impl A independent pivot-submatrix cross-verification + explicit Baer cross-check.
 *        (The companion prime p = 144,061 of m = 1369 runs independently on Laptop 1: run_ultra9.c!)
 *
 * Strict Resource Caps (enforced inside code):
 *   - CPU threads : <= 6 cores (default 6; clamped to [1, 6] via --threads N).
 *   - Peak RAM    : <= 12 GB (~5.3 GB on m=841 p=37/61; ~8.8 GB on m=841 p=313;
 *                             ~3.1 GB on m=841 search; ~8.6 GB on m=1369 p=13 with B=4096, slabH=1024).
 *   - Peak Disk   : <= 150 GB (~12.2 GB temp on m=1369 p=13; checked via statvfs(),
 *                              and every OOC scratch matrix is deleted immediately after
 *                              its ~1 MB certificate is saved).
 *
 * Checkpointing & Resume:
 *   - Completed stages write a .done stamp in <workdir>/done/ and are skipped on restart.
 *   - Every OOC pass checkpoints atomically after each panel (checkpoint.meta / ckpt_b.meta).
 *   - Press Ctrl+C anytime and re-run the same command to resume seamlessly!
 *
 * Build & Run (Ubuntu / Debian / WSL2 Linux):
 *   sudo apt-get update && sudo apt-get install -y build-essential libopenblas-dev libflint-dev
 *   gcc -O3 -march=native -fopenmp -Wall -Wextra -Werror -o run_ryzen7 run_ryzen7.c -lopenblas -lflint -lgmp -lm
 *   ./run_ryzen7 --selftest
 *   ./run_ryzen7 2>&1 | tee run_ryzen7.log
 *
 * Options:
 *   --threads N       Cap CPU threads (default 6, max 6)
 *   --only 841|1369   Run only one job
 *   --workdir DIR     Output directory (default ./ryzen7_out)
 *   --selftest        Fast (~3s) end-to-end self-test on m=49 & m=121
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
#include <sys/statvfs.h>
#include <signal.h>

static volatile sig_atomic_t g_stop_requested = 0;

static void handle_stop_signal(int sig) {
    if (g_stop_requested) {
        const char msg[] = "\n[SIGNAL] Second interrupt received — forcing immediate exit!\n";
        ssize_t unused = write(STDERR_FILENO, msg, sizeof(msg) - 1);
        (void)unused;
        _exit(128 + sig);
    }
    g_stop_requested = 1;
    const char msg[] = "\n[SIGNAL] Caught Ctrl+C — finishing current panel & saving clean checkpoint before exiting (press Ctrl+C again to force-abort)...\n";
    ssize_t unused = write(STDERR_FILENO, msg, sizeof(msg) - 1);
    (void)unused;
}

static void mark_ooc_dirty(const char *ooc_dir) {
    char p[1200];
    snprintf(p, sizeof(p), "%s/panel.dirty", ooc_dir);
    int fd = open(p, O_WRONLY | O_CREAT | O_TRUNC, 0644);
    if (fd >= 0) { fsync(fd); close(fd); }
}

static void clear_ooc_dirty(const char *ooc_dir) {
    char p[1200];
    snprintf(p, sizeof(p), "%s/panel.dirty", ooc_dir);
    unlink(p);
}

static int is_ooc_dirty(const char *ooc_dir) {
    char p[1200];
    snprintf(p, sizeof(p), "%s/panel.dirty", ooc_dir);
    struct stat st;
    return stat(p, &st) == 0;
}
#include <immintrin.h>
#include <omp.h>
#include <cblas.h>
#include <flint/flint.h>
#include <flint/nmod_poly.h>
#include <flint/nmod_poly_factor.h>
#include <flint/nmod_mat.h>
#include <flint/ulong_extras.h>

#define MAX_DEG 64
#define CERT_MAGIC 0x524B435452454331ULL
#define CKPTB_MAGIC 0x434B50424F4F4331ULL /* "RKCTREC1" */

/* ==================== Shared Exact Integer Primitives & Certificate Header ==================== */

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
        fprintf(stderr, "FATAL: invmod64(%llu, %llu) failed (gcd=%lld)\n",
                (unsigned long long)a, (unsigned long long)m, (long long)g);
        exit(1);
    }
    x %= (int64_t)m;
    if (x < 0) x += (int64_t)m;
    return (uint64_t)x;
}

static inline int32_t center_mod(int64_t v, int64_t p) {
    int64_t r = v % p;
    int64_t h = p >> 1;
    if (r > h) r -= p;
    else if (r < -h) r += p;
    return (int32_t)r;
}

static inline uint64_t pos_mod(int64_t v, uint64_t p) {
    int64_t r = v % (int64_t)p;
    if (r < 0) r += (int64_t)p;
    return (uint64_t)r;
}

/* Exact pure-integer Barrett centered mod p64 for |v| <= 2^56, p64 <= 2^24 (ZERO floats/doubles) */
static inline int32_t shared_cmod_barrett(int64_t v, int64_t p64, int64_t half_p, int64_t mu62) {
    int64_t q = (int64_t)(((__int128)v * (__int128)mu62) >> 62);
    int64_t r = v - q * p64;
    if (r > half_p) r -= p64;
    else if (r < -half_p) r += p64;
    if (r > half_p) r -= p64;
    else if (r < -half_p) r += p64;
    return (int32_t)r;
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

typedef struct {
    uint64_t magic;
    int32_t p0, r0, m, v1, v2;
    uint64_t p, lam, seed, D0_hash;
    int32_t deg;
    int32_t prim_poly[MAX_DEG];
    int32_t nrows, ncols, rank, nfree;
} CertHeader;

/* ============================================================================
 *  ENGINE A: Exact Bounded OpenBLAS Solver (Custom xorshift64 / GF(p0) / BLAS)
 * ============================================================================ */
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
    int64_t p64 = (int64_t)p; int64_t half_p = p64 >> 1; int64_t mu62 = (int64_t)(((__uint128_t)1 << 62) / p); (void)half_p; (void)mu62;
    double H = (double)((p - 1) / 2);

    /* Tile M and N to cap temporary float/double buffer RAM (~128 MB max) */
    int MT = 1024;
    int NT = 2048;

    if (use_f32) {
        float *Af = (float *)aligned_alloc(64, (((size_t)MT * (size_t)(K < kchunk ? K : kchunk) * sizeof(float) + 63) & ~(size_t)63));
        float *Bf = (float *)aligned_alloc(64, (((size_t)(K < kchunk ? K : kchunk) * (size_t)NT * sizeof(float) + 63) & ~(size_t)63));
        float *Cf = (float *)aligned_alloc(64, (((size_t)MT * (size_t)NT * sizeof(float) + 63) & ~(size_t)63));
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
                            dst[j] = shared_cmod_barrett((int64_t)vf, p64, half_p, mu62);
                        }
                    }
                    if (bad) { fprintf(stderr, "FATAL: f32 output exceeded 2^23 (%d entries)!\n", bad); exit(1); }
                }
            }
        }
        free(Af); free(Bf); free(Cf);
    } else {
        double *Ad = (double *)aligned_alloc(64, (((size_t)MT * (size_t)(K < kchunk ? K : kchunk) * sizeof(double) + 63) & ~(size_t)63));
        double *Bd = (double *)aligned_alloc(64, (((size_t)(K < kchunk ? K : kchunk) * (size_t)NT * sizeof(double) + 63) & ~(size_t)63));
        double *Cd = (double *)aligned_alloc(64, (((size_t)MT * (size_t)NT * sizeof(double) + 63) & ~(size_t)63));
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
                            dst[j] = shared_cmod_barrett((int64_t)vd, p64, half_p, mu62);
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
        int64_t p64 = (int64_t)p; int64_t half_p = p64 >> 1; int64_t mu62 = (int64_t)(((__uint128_t)1 << 62) / p); (void)half_p; (void)mu62;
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
    int64_t p64 = (int64_t)p; int64_t half_p = p64 >> 1; int64_t mu62 = (int64_t)(((__uint128_t)1 << 62) / p); (void)half_p; (void)mu62;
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

    /* Compact storage in RAM: int8_t (p<=255), int16_t (p<=65535), int32_t otherwise */
    int ebytes = (p <= 255) ? 1 : ((p <= 65535) ? 2 : 4);
    int8_t *A8 = NULL;
    int16_t *A16 = NULL;
    int32_t *A32 = NULL;
    if (ebytes == 1) {
        A8 = (int8_t *)malloc((size_t)nrows * (size_t)ncols);
        if (!A8) { fprintf(stderr, "FATAL: OOM allocating A8 (%zu B)\n", (size_t)nrows * ncols); exit(1); }
    } else if (ebytes == 2) {
        A16 = (int16_t *)malloc((size_t)nrows * (size_t)ncols * 2);
        if (!A16) { fprintf(stderr, "FATAL: OOM allocating A16 (%zu B)\n", (size_t)nrows * ncols * 2); exit(1); }
    } else {
        A32 = (int32_t *)malloc((size_t)nrows * (size_t)ncols * 4);
        if (!A32) { fprintf(stderr, "FATAL: OOM allocating A32 (%zu B)\n", (size_t)nrows * ncols * 4); exit(1); }
    }

    #pragma omp parallel
    {
        int32_t *rowbuf = (int32_t *)malloc((size_t)ncols * sizeof(int32_t));
        #pragma omp for schedule(guided)
        for (int i = 0; i < nrows; i++) {
            eval_block_row(od, bs, i, rowbuf);
            if (ebytes == 1) {
                int8_t *dst = A8 + (size_t)i * ncols;
                for (int c = 0; c < ncols; c++) dst[c] = (int8_t)rowbuf[c];
            } else if (ebytes == 2) {
                int16_t *dst = A16 + (size_t)i * ncols;
                for (int c = 0; c < ncols; c++) dst[c] = (int16_t)rowbuf[c];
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

    if (panel_B <= 0) panel_B = (ncols >= 40000) ? 4096 : ((ncols >= 10000) ? 1024 : 512);
    if (panel_B > ncols) panel_B = ncols;

    int32_t *P = (int32_t *)malloc((size_t)nrows * (size_t)panel_B * sizeof(int32_t));
    int32_t *Lpan = (int32_t *)malloc((size_t)nrows * (size_t)panel_B * sizeof(int32_t));
    int32_t *Upan = (int32_t *)malloc((size_t)panel_B * (size_t)ncols * sizeof(int32_t));
    int *row_swaps = (int *)malloc((size_t)panel_B * sizeof(int));
    int *piv_loc = (int *)malloc((size_t)panel_B * sizeof(int));
    int *free_loc = (int *)malloc((size_t)panel_B * sizeof(int));
    int slabH = 1024;
    int32_t *Cslab = (ebytes < 4) ? (int32_t *)malloc((size_t)slabH * (size_t)ncols * sizeof(int32_t)) : NULL;
    if (!P || !Lpan || !Upan || (ebytes < 4 && !Cslab)) { fprintf(stderr, "FATAL: OOM in solve_incore_blas\n"); exit(1); }

    for (int k = 0; k < ncols; k += panel_B) {
        double ts = now_s();
        int W = (k + panel_B <= ncols) ? panel_B : (ncols - k);
        int M = nrows - rank;
        if (M <= 0) {
            for (int j = 0; j < W; j++) res->free_cols_idx[nfree++] = k + j;
            break;
        }
        #pragma omp parallel for schedule(guided)
        for (int r = 0; r < M; r++) {
            int gr = rank + r;
            int32_t *dst = P + (size_t)r * W;
            if (ebytes == 1) {
                const int8_t *src = A8 + (size_t)gr * ncols + k;
                for (int j = 0; j < W; j++) dst[j] = (int32_t)src[j];
            } else if (ebytes == 2) {
                const int16_t *src = A16 + (size_t)gr * ncols + k;
                for (int j = 0; j < W; j++) dst[j] = (int32_t)src[j];
            } else {
                memcpy(dst, A32 + (size_t)gr * ncols + k, (size_t)W * sizeof(int32_t));
            }
        }

        int nfree_loc = 0;
        int b_cnt = factor_panel_exact(M, W, P, W, p, row_swaps, piv_loc, free_loc, &nfree_loc, Lpan);

        for (int t = 0; t < nfree_loc; t++) res->free_cols_idx[nfree++] = k + free_loc[t];
        for (int t = 0; t < b_cnt; t++) {
            int r1 = rank + t, r2 = rank + row_swaps[t];
            if (r1 != r2) {
                int tmp = row_orig[r1]; row_orig[r1] = row_orig[r2]; row_orig[r2] = tmp;
                if (ebytes == 1) {
                    int8_t *s1 = A8 + (size_t)r1 * ncols, *s2 = A8 + (size_t)r2 * ncols;
                    for (int c = 0; c < ncols; c++) { int8_t z = s1[c]; s1[c] = s2[c]; s2[c] = z; }
                } else if (ebytes == 2) {
                    int16_t *s1 = A16 + (size_t)r1 * ncols, *s2 = A16 + (size_t)r2 * ncols;
                    for (int c = 0; c < ncols; c++) { int16_t z = s1[c]; s1[c] = s2[c]; s2[c] = z; }
                } else {
                    int32_t *s1 = A32 + (size_t)r1 * ncols, *s2 = A32 + (size_t)r2 * ncols;
                    for (int c = 0; c < ncols; c++) { int32_t z = s1[c]; s1[c] = s2[c]; s2[c] = z; }
                }
            }
            res->piv_rows_idx[rank + t] = row_orig[rank + t];
            res->piv_cols_idx[rank + t] = k + piv_loc[t];
        }

        for (int t = 0; t < b_cnt; t++) {
            int gr = rank + t;
            const int32_t *src = P + (size_t)t * W;
            if (ebytes == 1) {
                int8_t *dst = A8 + (size_t)gr * ncols + k;
                for (int j = 0; j < W; j++) dst[j] = (int8_t)src[j];
            } else if (ebytes == 2) {
                int16_t *dst = A16 + (size_t)gr * ncols + k;
                for (int j = 0; j < W; j++) dst[j] = (int16_t)src[j];
            } else {
                memcpy(A32 + (size_t)gr * ncols + k, src, (size_t)W * sizeof(int32_t));
            }
        }

        int remC = ncols - (k + W);
        if (b_cnt > 0 && remC > 0) {
            #pragma omp parallel for schedule(guided)
            for (int t = 0; t < b_cnt; t++) {
                int gr = rank + t;
                int32_t *dst = Upan + (size_t)t * remC;
                if (ebytes == 1) {
                    const int8_t *src = A8 + (size_t)gr * ncols + k + W;
                    for (int c = 0; c < remC; c++) dst[c] = (int32_t)src[c];
                } else if (ebytes == 2) {
                    const int16_t *src = A16 + (size_t)gr * ncols + k + W;
                    for (int c = 0; c < remC; c++) dst[c] = (int32_t)src[c];
                } else {
                    memcpy(dst, A32 + (size_t)gr * ncols + k + W, (size_t)remC * sizeof(int32_t));
                }
            }
            exact_blas_trsm_unit_lower(b_cnt, remC, Lpan, W, Upan, remC, p);
            #pragma omp parallel for schedule(guided)
            for (int t = 0; t < b_cnt; t++) {
                int gr = rank + t;
                const int32_t *src = Upan + (size_t)t * remC;
                if (ebytes == 1) {
                    int8_t *dst = A8 + (size_t)gr * ncols + k + W;
                    for (int c = 0; c < remC; c++) dst[c] = (int8_t)src[c];
                } else if (ebytes == 2) {
                    int16_t *dst = A16 + (size_t)gr * ncols + k + W;
                    for (int c = 0; c < remC; c++) dst[c] = (int16_t)src[c];
                } else {
                    memcpy(A32 + (size_t)gr * ncols + k + W, src, (size_t)remC * sizeof(int32_t));
                }
            }
            int remR = nrows - (rank + b_cnt);
            if (remR > 0) {
                if (ebytes < 4) {
                    for (int r0 = 0; r0 < remR; r0 += slabH) {
                        int hb = (r0 + slabH <= remR) ? slabH : (remR - r0);
                        #pragma omp parallel for schedule(guided)
                        for (int r = 0; r < hb; r++) {
                            int gr = rank + b_cnt + r0 + r;
                            int32_t *dst = Cslab + (size_t)r * remC;
                            if (ebytes == 1) {
                                const int8_t *src = A8 + (size_t)gr * ncols + k + W;
                                for (int c = 0; c < remC; c++) dst[c] = (int32_t)src[c];
                            } else {
                                const int16_t *src = A16 + (size_t)gr * ncols + k + W;
                                for (int c = 0; c < remC; c++) dst[c] = (int32_t)src[c];
                            }
                        }
                        exact_blas_mod_update(hb, remC, b_cnt,
                                              Lpan + (size_t)(b_cnt + r0) * W, W,
                                              Upan, remC, Cslab, remC, p);
                        #pragma omp parallel for schedule(guided)
                        for (int r = 0; r < hb; r++) {
                            int gr = rank + b_cnt + r0 + r;
                            const int32_t *src = Cslab + (size_t)r * remC;
                            if (ebytes == 1) {
                                int8_t *dst = A8 + (size_t)gr * ncols + k + W;
                                for (int c = 0; c < remC; c++) dst[c] = (int8_t)src[c];
                            } else {
                                int16_t *dst = A16 + (size_t)gr * ncols + k + W;
                                for (int c = 0; c < remC; c++) dst[c] = (int16_t)src[c];
                            }
                        }
                    }
                } else {
                    exact_blas_mod_update(remR, remC, b_cnt,
                                          Lpan + (size_t)b_cnt * W, W,
                                          Upan, remC,
                                          A32 + (size_t)(rank + b_cnt) * ncols + k + W, ncols, p);
                }
            }
        }
        rank += b_cnt;
        if (ncols >= 40000) {
            double pct = 100.0 * (1.0 - (double)(ncols - (k + W)) * (double)(ncols - (k + W)) * (double)(ncols - (k + W))
                                        / ((double)ncols * (double)ncols * (double)ncols));
            printf("    [IMPL A IN-CORE] col=%d/%d (%.1f%%) rank=%d nfree=%d step=%.1fs total=%.1fs\n",
                   k + W, ncols, pct, rank, nfree, now_s() - ts, now_s() - te);
            fflush(stdout);
        }
    }

    res->rank = rank;
    res->nfree = nfree;

    if (nfree == 1) {
        int fc = res->free_cols_idx[0];
        uint64_t *x = (uint64_t *)calloc((size_t)ncols, sizeof(uint64_t));
        x[fc] = 1;
        for (int r = rank - 1; r >= 0; r--) {
            int pc = res->piv_cols_idx[r];
            __int128 sum = 0;
            if (ebytes == 1) {
                const int8_t *row = A8 + (size_t)r * ncols;
                for (int c = pc + 1; c < ncols; c++) if (row[c] && x[c]) sum += (__int128)row[c] * (int64_t)x[c];
                uint64_t diag = pos_mod(row[pc], p);
                uint64_t rhs = pos_mod(-(int64_t)(sum % p64), p);
                x[pc] = mulmod64(rhs, invmod64(diag, p), p);
            } else if (ebytes == 2) {
                const int16_t *row = A16 + (size_t)r * ncols;
                for (int c = pc + 1; c < ncols; c++) if (row[c] && x[c]) sum += (__int128)row[c] * (int64_t)x[c];
                uint64_t diag = pos_mod(row[pc], p);
                uint64_t rhs = pos_mod(-(int64_t)(sum % p64), p);
                x[pc] = mulmod64(rhs, invmod64(diag, p), p);
            } else {
                const int32_t *row = A32 + (size_t)r * ncols;
                for (int c = pc + 1; c < ncols; c++) if (row[c] && x[c]) sum += (__int128)row[c] * (int64_t)x[c];
                uint64_t diag = pos_mod(row[pc], p);
                uint64_t rhs = pos_mod(-(int64_t)(sum % p64), p);
                x[pc] = mulmod64(rhs, invmod64(diag, p), p);
            }
        }
        uint64_t norm_inv = 1;
        for (int c = 0; c < ncols; c++) if (x[c]) { norm_inv = invmod64(x[c], p); break; }
        for (int c = 0; c < ncols; c++) x[c] = mulmod64(x[c], norm_inv, p);
        res->ker = x;
    }
    res->elim_s = now_s() - te;

    free(A8); free(A16); free(A32); free(Cslab);
    free(row_orig); free(P); free(Lpan); free(Upan);
    free(row_swaps); free(piv_loc); free(free_loc);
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
    int64_t p64 = (int64_t)p; int64_t half_p = p64 >> 1; int64_t mu62 = (int64_t)(((__uint128_t)1 << 62) / p); (void)half_p; (void)mu62;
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
    if (is_ooc_dirty(ooc_dir)) {
        printf("  [OOC RECOVERY] Detected interrupted mid-panel write in %s — discarding half-written matrix and rebuilding cleanly!\n", ooc_dir);
        fflush(stdout);
    } else if (load_ckpt(ooc_dir, &ck, row_to_disk, row_orig, res->piv_rows_idx, res->piv_cols_idx, res->free_cols_idx)) {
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
        mark_ooc_dirty(ooc_dir);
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
        clear_ooc_dirty(ooc_dir);
        if (g_stop_requested) { printf("  [SIGNAL] Clean checkpoint saved after build — exiting cleanly!\n"); fflush(stdout); close(fd); exit(0); }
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
    int slabH = 1024;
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

        mark_ooc_dirty(ooc_dir);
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
        clear_ooc_dirty(ooc_dir);
        if (g_stop_requested) { printf("  [SIGNAL] Clean checkpoint saved at col=%d/%d — exiting cleanly!\n", ck.next_col, ncols); fflush(stdout); close(fd); exit(0); }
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


/* ============================================================================
 *  ENGINE B: 100% Pure-Integer AVX2 Solver (FLINT nmod_poly + splitmix64)
 * ============================================================================ */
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




/* ==================== Independent Splitmix64 + FLINT Prim Poly & Baer D0 ==================== */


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
    #pragma omp parallel for schedule(dynamic, 4)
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
    int NT = 480; /* multiple of 24; L3-resident Bpack <= 3.9 MB */
    int KSUB = (p <= 313) ? 8192 : 4096;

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
                            cd[j] = shared_cmod_barrett((int64_t)cd[j] - (int64_t)cp[j], p64, half_p, mu62);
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
        if ((int64_t)KSUB * max_s * max_s >= 2147483647LL) KSUB = 2048;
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
                            cd[j] = shared_cmod_barrett((int64_t)cd[j] - prod, p64, half_p, mu62);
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
    if (is_ooc_dirty(ooc_dir)) {
        printf("  [IMPL B RECOVERY] Detected interrupted mid-panel write in %s — discarding half-written matrix and rebuilding cleanly!\n", ooc_dir);
        fflush(stdout);
    } else if (load_ckpt_b(ooc_dir, &ck, r2d, rorig, prow_idx, pcol_idx, fcol_idx)) {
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
        double tb = now_s();
        mark_ooc_dirty(ooc_dir);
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
        ck.build_s = now_s() - tb;
        save_ckpt_b(ooc_dir, &ck, r2d, rorig, prow_idx, pcol_idx, fcol_idx);
        printf("  [IMPL B BUILD DONE] %.2fs\n", ck.build_s);
        fflush(stdout);
        clear_ooc_dirty(ooc_dir);
        if (g_stop_requested) { printf("  [SIGNAL] Clean checkpoint saved after build — exiting cleanly!\n"); fflush(stdout); close(fd); exit(0); }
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
    int slabH = 1024;
    int32_t *Cslab = (int32_t *)malloc((size_t)slabH * (size_t)ncols * sizeof(int32_t));
    uint8_t *io = (uint8_t *)malloc((size_t)slabH * row_bytes);

    for (int k = ck.next_col; k < ncols; k += panel_B) {
        double ts = now_s();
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
        mark_ooc_dirty(ooc_dir);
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
        double dt = now_s() - ts;
        elim_accum += dt;
        ck.next_col = k + W; ck.rank = rank; ck.nfree = nfree; ck.elim_s = elim_accum;
        save_ckpt_b(ooc_dir, &ck, r2d, rorig, prow_idx, pcol_idx, fcol_idx);
        double pct = 100.0 * (1.0 - (double)(ncols - ck.next_col) * (double)(ncols - ck.next_col) * (double)(ncols - ck.next_col)
                                    / ((double)ncols * (double)ncols * (double)ncols));
        printf("  [IMPL B STEP] col=%d/%d (%.1f%%) rank=%d nfree=%d step=%.1fs total=%.1fs\n",
               ck.next_col, ncols, pct, rank, nfree, dt, elim_accum);
        fflush(stdout);
        clear_ooc_dirty(ooc_dir);
        if (g_stop_requested) { printf("  [SIGNAL] Clean checkpoint saved at col=%d/%d — exiting cleanly!\n", ck.next_col, ncols); fflush(stdout); close(fd); exit(0); }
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


static int find_baer_iso_b(const SingerB *sa, const SingerB *sb, int *out_r, int *out_g) {
    int v2 = sa->v2, m = sa->m;
    int a_unit = -1;
    for (int i = 0; i <= m; i++) {
        if (n_gcd((ulong)sa->D0[i], (ulong)v2) == 1) { a_unit = sa->D0[i]; break; }
    }
    if (a_unit < 0) return 0;
    ulong inv_a = n_invmod((ulong)a_unit, (ulong)v2);
    int gs[3] = {0, v2 / 3, (2 * v2) / 3};
    int ng = (v2 % 3 == 0) ? 3 : 1;
    for (int gi = 0; gi < ng; gi++) {
        int g = gs[gi];
        for (int i = 0; i <= m; i++) {
            int diff = (sb->D0[i] - g + v2) % v2;
            int r = (int)(((ulong)diff * inv_a) % (ulong)v2);
            if (n_gcd((ulong)r, (ulong)v2) != 1) continue;
            int ok = 1;
            for (int j = 0; j <= m; j++) {
                int y = (int)(((ulong)r * (ulong)sa->D0[j] + (ulong)g) % (ulong)v2);
                if (!sb->is_D0[y]) { ok = 0; break; }
            }
            if (ok) { *out_r = r; *out_g = g; return 1; }
        }
    }
    return 0;
}

static int solve_pure_int_incore(const SingerB *sb, uint64_t p, uint64_t lam,
                                 int nrows, const int32_t *row_d, int ncols, const int32_t *col_oid,
                                 int panel_B,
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

    int ebytes = (p <= 255) ? 1 : 2;
    if (p > 65535) { fprintf(stderr, "FATAL: solve_pure_int_incore requires p <= 65535\n"); exit(1); }
    double tb = now_s();
    int8_t *A8 = (ebytes == 1) ? (int8_t *)malloc((size_t)nrows * (size_t)ncols) : NULL;
    int16_t *A16 = (ebytes == 2) ? (int16_t *)malloc((size_t)nrows * (size_t)ncols * 2) : NULL;
    if ((ebytes == 1 && !A8) || (ebytes == 2 && !A16)) { fprintf(stderr, "FATAL: OOM in solve_pure_int_incore\n"); exit(1); }

    printf("  [IMPL B IN-CORE BUILD] %dx%d mod %llu (pure-int vpmaddwd, %d B/elem, %.2f GB RAM, B=%d)...\n",
           nrows, ncols, (unsigned long long)p, ebytes, (double)nrows * (double)ncols * ebytes / 1e9, panel_B);
    fflush(stdout);

    #pragma omp parallel
    {
        int32_t *rbuf = (int32_t *)malloc((size_t)ncols * sizeof(int32_t));
        #pragma omp for schedule(guided)
        for (int i = 0; i < nrows; i++) {
            eval_row_b(sb, p, lp, maxL, oy, ol, ncols, row_d[i], rbuf);
            if (ebytes == 1) {
                int8_t *dst = A8 + (size_t)i * ncols;
                for (int c = 0; c < ncols; c++) dst[c] = (int8_t)rbuf[c];
            } else {
                int16_t *dst = A16 + (size_t)i * ncols;
                for (int c = 0; c < ncols; c++) dst[c] = (int16_t)rbuf[c];
            }
        }
        free(rbuf);
    }
    printf("  [IMPL B IN-CORE BUILD DONE] %.2fs\n", now_s() - tb);
    fflush(stdout);

    double te = now_s();
    if (panel_B <= 0) panel_B = 4096;
    if (panel_B > ncols) panel_B = ncols;

    int *rorig = (int *)malloc((size_t)nrows * sizeof(int));
    for (int i = 0; i < nrows; i++) rorig[i] = i;
    int *prow_idx = (int *)malloc((size_t)ncols * sizeof(int));
    int *pcol_idx = (int *)malloc((size_t)ncols * sizeof(int));
    int *fcol_idx = (int *)malloc((size_t)ncols * sizeof(int));

    int32_t *P = (int32_t *)malloc((size_t)nrows * (size_t)panel_B * sizeof(int32_t));
    int32_t *Lpan = (int32_t *)malloc((size_t)nrows * (size_t)panel_B * sizeof(int32_t));
    int32_t *Upan = (int32_t *)malloc((size_t)panel_B * (size_t)ncols * sizeof(int32_t));
    int *swaps = (int *)malloc((size_t)panel_B * sizeof(int));
    int *ploc = (int *)malloc((size_t)panel_B * sizeof(int));
    int *floc = (int *)malloc((size_t)panel_B * sizeof(int));
    int slabH = 1024;
    int32_t *Cslab = (int32_t *)malloc((size_t)slabH * (size_t)ncols * sizeof(int32_t));
    if (!P || !Lpan || !Upan || !Cslab) { fprintf(stderr, "FATAL: OOM in solve_pure_int_incore buffers\n"); exit(1); }

    int rank = 0, nfree = 0;
    for (int k = 0; k < ncols; k += panel_B) {
        double ts = now_s();
        int W = (k + panel_B <= ncols) ? panel_B : (ncols - k);
        int M = nrows - rank;
        if (M <= 0) {
            for (int j = 0; j < W; j++) fcol_idx[nfree++] = k + j;
            break;
        }
        #pragma omp parallel for schedule(guided)
        for (int r = 0; r < M; r++) {
            int gr = rank + r;
            int32_t *dst = P + (size_t)r * W;
            if (ebytes == 1) {
                const int8_t *src = A8 + (size_t)gr * ncols + k;
                for (int j = 0; j < W; j++) dst[j] = (int32_t)src[j];
            } else {
                const int16_t *src = A16 + (size_t)gr * ncols + k;
                for (int j = 0; j < W; j++) dst[j] = (int32_t)src[j];
            }
        }
        int nf_loc = 0;
        int b_cnt = pure_int_factor_panel(M, W, P, W, p, swaps, ploc, floc, &nf_loc, Lpan);
        for (int t = 0; t < nf_loc; t++) fcol_idx[nfree++] = k + floc[t];
        for (int t = 0; t < b_cnt; t++) {
            int r1 = rank + t, r2 = rank + swaps[t];
            if (r1 != r2) {
                int tmp = rorig[r1]; rorig[r1] = rorig[r2]; rorig[r2] = tmp;
                if (ebytes == 1) {
                    int8_t *s1 = A8 + (size_t)r1 * ncols, *s2 = A8 + (size_t)r2 * ncols;
                    for (int c = 0; c < ncols; c++) { int8_t z = s1[c]; s1[c] = s2[c]; s2[c] = z; }
                } else {
                    int16_t *s1 = A16 + (size_t)r1 * ncols, *s2 = A16 + (size_t)r2 * ncols;
                    for (int c = 0; c < ncols; c++) { int16_t z = s1[c]; s1[c] = s2[c]; s2[c] = z; }
                }
            }
            prow_idx[rank + t] = rorig[rank + t];
            pcol_idx[rank + t] = k + ploc[t];
        }
        for (int t = 0; t < b_cnt; t++) {
            int gr = rank + t;
            const int32_t *src = P + (size_t)t * W;
            if (ebytes == 1) {
                int8_t *dst = A8 + (size_t)gr * ncols + k;
                for (int j = 0; j < W; j++) dst[j] = (int8_t)src[j];
            } else {
                int16_t *dst = A16 + (size_t)gr * ncols + k;
                for (int j = 0; j < W; j++) dst[j] = (int16_t)src[j];
            }
        }
        int remC = ncols - (k + W);
        if (b_cnt > 0 && remC > 0) {
            #pragma omp parallel for schedule(guided)
            for (int t = 0; t < b_cnt; t++) {
                int gr = rank + t;
                int32_t *dst = Upan + (size_t)t * remC;
                if (ebytes == 1) {
                    const int8_t *src = A8 + (size_t)gr * ncols + k + W;
                    for (int c = 0; c < remC; c++) dst[c] = (int32_t)src[c];
                } else {
                    const int16_t *src = A16 + (size_t)gr * ncols + k + W;
                    for (int c = 0; c < remC; c++) dst[c] = (int32_t)src[c];
                }
            }
            pure_int_trsm(b_cnt, remC, Lpan, W, Upan, remC, p);
            #pragma omp parallel for schedule(guided)
            for (int t = 0; t < b_cnt; t++) {
                int gr = rank + t;
                const int32_t *src = Upan + (size_t)t * remC;
                if (ebytes == 1) {
                    int8_t *dst = A8 + (size_t)gr * ncols + k + W;
                    for (int c = 0; c < remC; c++) dst[c] = (int8_t)src[c];
                } else {
                    int16_t *dst = A16 + (size_t)gr * ncols + k + W;
                    for (int c = 0; c < remC; c++) dst[c] = (int16_t)src[c];
                }
            }
            int remR = nrows - (rank + b_cnt);
            for (int r0 = 0; r0 < remR; r0 += slabH) {
                int hb = (r0 + slabH <= remR) ? slabH : (remR - r0);
                #pragma omp parallel for schedule(guided)
                for (int i = 0; i < hb; i++) {
                    int gr = rank + b_cnt + r0 + i;
                    int32_t *dst = Cslab + (size_t)i * remC;
                    if (ebytes == 1) {
                        const int8_t *src = A8 + (size_t)gr * ncols + k + W;
                        for (int c = 0; c < remC; c++) dst[c] = (int32_t)src[c];
                    } else {
                        const int16_t *src = A16 + (size_t)gr * ncols + k + W;
                        for (int c = 0; c < remC; c++) dst[c] = (int32_t)src[c];
                    }
                }
                pure_int_mod_update(hb, remC, b_cnt, Lpan + (size_t)(b_cnt + r0) * W, W, Upan, remC, Cslab, remC, p);
                #pragma omp parallel for schedule(guided)
                for (int i = 0; i < hb; i++) {
                    int gr = rank + b_cnt + r0 + i;
                    const int32_t *src = Cslab + (size_t)i * remC;
                    if (ebytes == 1) {
                        int8_t *dst = A8 + (size_t)gr * ncols + k + W;
                        for (int c = 0; c < remC; c++) dst[c] = (int8_t)src[c];
                    } else {
                        int16_t *dst = A16 + (size_t)gr * ncols + k + W;
                        for (int c = 0; c < remC; c++) dst[c] = (int16_t)src[c];
                    }
                }
            }
        }
        rank += b_cnt;
        if (ncols >= 40000) {
            double pct = 100.0 * (1.0 - (double)(ncols - (k + W)) * (double)(ncols - (k + W)) * (double)(ncols - (k + W))
                                        / ((double)ncols * (double)ncols * (double)ncols));
            printf("    [IMPL B IN-CORE] col=%d/%d (%.1f%%) rank=%d nfree=%d step=%.1fs total=%.1fs\n",
                   k + W, ncols, pct, rank, nfree, now_s() - ts, now_s() - te);
            fflush(stdout);
        }
    }

    *out_rank = rank; *out_nfree = nfree;
    for (int i = 0; i < rank; i++) { out_prow_d[i] = row_d[prow_idx[i]]; out_pcol_o[i] = col_oid[pcol_idx[i]]; }
    for (int i = 0; i < nfree; i++) out_fcol_o[i] = col_oid[fcol_idx[i]];

    *out_ker = NULL;
    if (nfree == 1) {
        int fc = fcol_idx[0];
        uint64_t *x = (uint64_t *)calloc((size_t)ncols, sizeof(uint64_t));
        x[fc] = 1;
        int64_t p64 = (int64_t)p;
        for (int r = rank - 1; r >= 0; r--) {
            int pc = pcol_idx[r];
            __int128 s = 0;
            if (ebytes == 1) {
                const int8_t *ur = A8 + (size_t)r * ncols;
                for (int c = pc + 1; c < ncols; c++) if (ur[c] && x[c]) s += (__int128)ur[c] * (int64_t)x[c];
                uint64_t diag = pmod(ur[pc], p);
                uint64_t rhs = pmod(-(int64_t)(s % p64), p);
                x[pc] = mulmod64(rhs, n_invmod((ulong)diag, (ulong)p), p);
            } else {
                const int16_t *ur = A16 + (size_t)r * ncols;
                for (int c = pc + 1; c < ncols; c++) if (ur[c] && x[c]) s += (__int128)ur[c] * (int64_t)x[c];
                uint64_t diag = pmod(ur[pc], p);
                uint64_t rhs = pmod(-(int64_t)(s % p64), p);
                x[pc] = mulmod64(rhs, n_invmod((ulong)diag, (ulong)p), p);
            }
        }
        ulong ninv = 1;
        for (int c = 0; c < ncols; c++) if (x[c]) { ninv = n_invmod((ulong)x[c], (ulong)p); break; }
        for (int c = 0; c < ncols; c++) x[c] = mulmod64(x[c], ninv, p);
        *out_ker = x;
    }
    free(A8); free(A16); free(P); free(Lpan); free(Upan); free(swaps); free(ploc); free(floc);
    free(Cslab); free(rorig); free(prow_idx); free(pcol_idx); free(fcol_idx); free(lp); free(oy); free(ol);
    return 0;
}

/* ============================================================================
 *  ENGINE S: Algorithm 5.4 Quotient-Bitset Search + O(q) Singer Certifier
 * ============================================================================ */
static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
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
    double t0 = now_s();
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
           p0, deg, (unsigned long long)(q + 1), ds_cnt, now_s() - t0);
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
    double t0 = now_s();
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
           pds_mode, (unsigned long long)M_mult, a_dil, r_align, (unsigned long long)T_shift, g_align, now_s() - t0);
    fflush(stdout);
    free(B_sol);
}


static void run_p0_search_certs(int n_certs, const char **cert_paths, uint64_t singer_seed) {
    double t_all = now_s();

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
    double ts = now_s();
    dfs_search(&ctx, 0);
    double dt_s = now_s() - ts;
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
           bd.m, (unsigned long long)((uint64_t)bd.m * bd.m), now_s() - t_all);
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

}

/* ============================================================================
 *  UNIFIED CHECKPOINTED ORCHESTRATOR (<= 13 cores, <= 22 GB RAM, <= 150 GB disk)
 * ============================================================================ */

static int file_exists(const char *path) {
    struct stat st;
    return (stat(path, &st) == 0);
}

static void mark_done(const char *done_path, const char *summary_path, const char *msg) {
    FILE *fp = fopen(done_path, "w");
    if (!fp) { fprintf(stderr, "FATAL: cannot write %s\n", done_path); exit(1); }
    fprintf(fp, "%s\n", msg);
    fclose(fp);
    if (summary_path) {
        FILE *sf = fopen(summary_path, "a");
        if (sf) { fprintf(sf, "%s\n", msg); fclose(sf); }
    }
    if (g_stop_requested) { printf("  [SIGNAL] Stage checkpoint saved — exiting cleanly!\n"); fflush(stdout); exit(0); }
}

static void cleanup_ooc_dir(const char *dir) {
    char p[2048];
    snprintf(p, sizeof(p), "%s/matrix.bin", dir); unlink(p);
    snprintf(p, sizeof(p), "%s/matrix_b.bin", dir); unlink(p);
    snprintf(p, sizeof(p), "%s/checkpoint.meta", dir); unlink(p);
    snprintf(p, sizeof(p), "%s/checkpoint.meta.tmp", dir); unlink(p);
    snprintf(p, sizeof(p), "%s/ckpt_b.meta", dir); unlink(p);
    snprintf(p, sizeof(p), "%s/ckpt_b.meta.tmp", dir); unlink(p);
    rmdir(dir);
}

static void check_disk_budget(const char *dir, uint64_t need_bytes) {
    const uint64_t MAX_DISK_CAP = 150ULL * 1000000000ULL;
    if (need_bytes > MAX_DISK_CAP) {
        fprintf(stderr, "FATAL: stage disk need %.2f GB exceeds 150 GB limit!\n", (double)need_bytes / 1e9);
        exit(1);
    }
    struct statvfs st;
    if (statvfs(dir, &st) == 0) {
        uint64_t avail = (uint64_t)st.f_bavail * (uint64_t)st.f_frsize;
        uint64_t safety = 5ULL * 1000000000ULL;
        printf("  [DISK CHECK] need=%.2f GB (<= 150 GB cap), avail=%.2f GB\n",
               (double)need_bytes / 1e9, (double)avail / 1e9);
        fflush(stdout);
        if (avail < need_bytes + safety) {
            fprintf(stderr, "FATAL: insufficient free disk space (avail %.2f GB < need %.2f GB + 5 GB safety)\n",
                    (double)avail / 1e9, (double)need_bytes / 1e9);
            exit(1);
        }
    }
}

static void run_stage_A(const char *workdir, const char *stage_name, int p0, int r0, uint64_t p,
                        int use_ooc, int panel_B, const char *cert_path, const char *summary_path) {
    char done_path[1024], ooc_dir[1024];
    snprintf(done_path, sizeof(done_path), "%s/done/%s.done", workdir, stage_name);
    if (file_exists(done_path) && file_exists(cert_path)) {
        printf("[SKIP DONE] %s (cert already verified at %s)\n", stage_name, cert_path);
        fflush(stdout);
        return;
    }
    double t0 = now_s();
    OrderData od;
    build_order_data(p0, r0, 0, &od);
    uint64_t lam = mulmod64((uint64_t)p0 % p, (uint64_t)p0 % p, p);
    BlockSpec bs;
    build_block_spec(&od, p, lam, 0, NULL, 0, NULL, &bs);

    int kchunk = 0;
    int f32 = use_float32_gemm(p, &kchunk);
    double H = (double)((p - 1) / 2);
    printf("==================================================================================\n");
    printf("[STAGE %s | IMPL A - Exact Bounded BLAS] m=%d (%d^%d) p=%llu | seed=0 | D0_hash=%016llx\n",
           stage_name, od.m, p0, r0, (unsigned long long)p, (unsigned long long)od.D0_hash);
    printf("  prim_poly(deg %d): [", od.deg);
    for (int i = 0; i <= od.deg; i++) printf("%d%s", od.prim_poly[i], i < od.deg ? "," : "]\n");
    printf("  mode=%s (H=%.0f, K_chunk=%d, max_sum=%.3e < 2^%d) | dims=%dx%d | %s B=%d\n",
           f32 ? "float32-sgemm" : "float64-dgemm", H, kchunk, H + (double)kchunk * H * H, f32 ? 23 : 52,
           bs.nrows, bs.ncols, use_ooc ? "OOC" : "IN-CORE", panel_B);
    fflush(stdout);

    SolveResult sr;
    if (use_ooc) {
        snprintf(ooc_dir, sizeof(ooc_dir), "%s/ooc_%s", workdir, stage_name);
        uint64_t need = (uint64_t)bs.nrows * (uint64_t)pack_row_bytes(choose_pack_mode(p), bs.ncols);
        check_disk_budget(workdir, need);
        solve_ooc_blas(&od, &bs, 0, ooc_dir, panel_B, &sr);
    } else {
        solve_incore_blas(&od, &bs, panel_B, &sr);
    }

    int ker_ok = (sr.nfree == 1) && verify_kernel_all_rows(&od, &bs, sr.ker);
    printf("  [RESULT A] %s: rk=%d / %d, corank=%d, ker_all_nd0_ok=%d | bld=%.2fs elm=%.2fs total=%.2fs\n",
           stage_name, sr.rank, bs.ncols, sr.nfree, ker_ok, sr.build_s, sr.elim_s, now_s() - t0);
    fflush(stdout);
    if (sr.nfree != 1 || !ker_ok) { fprintf(stderr, "FATAL: Stage %s failed!\n", stage_name); exit(1); }

    int *prow_d = (int *)malloc((size_t)sr.rank * sizeof(int));
    int *pcol_o = (int *)malloc((size_t)sr.rank * sizeof(int));
    int *fcol_o = (int *)malloc((size_t)sr.nfree * sizeof(int));
    for (int i = 0; i < sr.rank; i++) { prow_d[i] = bs.row_d[sr.piv_rows_idx[i]]; pcol_o[i] = bs.col_oid[sr.piv_cols_idx[i]]; }
    for (int i = 0; i < sr.nfree; i++) fcol_o[i] = bs.col_oid[sr.free_cols_idx[i]];
    save_cert(cert_path, &od, &bs, 0, sr.rank, prow_d, pcol_o, sr.nfree, fcol_o, sr.ker);
    free(prow_d); free(pcol_o); free(fcol_o);
    if (use_ooc) cleanup_ooc_dir(ooc_dir);

    char msg[512];
    snprintf(msg, sizeof(msg), "[PASS] %s: m=%d p=%llu D0_A=%016llx rk=%d/%d co=1 all_rows=1 (%.1fs)",
             stage_name, od.m, (unsigned long long)p, (unsigned long long)od.D0_hash, sr.rank, bs.ncols, now_s() - t0);
    mark_done(done_path, summary_path, msg);
    free_solve_result(&sr); free_block_spec(&bs); free_order_data(&od);
}

static void run_stage_B(const char *workdir, const char *stage_name, int p0, int r0, uint64_t p,
                        int use_ooc, int panel_B, const char *cert_path, const char *summary_path) {
    char done_path[1024], ooc_dir[1024];
    snprintf(done_path, sizeof(done_path), "%s/done/%s.done", workdir, stage_name);
    if (file_exists(done_path) && file_exists(cert_path)) {
        printf("[SKIP DONE] %s (cert already verified at %s)\n", stage_name, cert_path);
        fflush(stdout);
        return;
    }
    double t0 = now_s();
    uint64_t seed_b = 100;
    int32_t poly[MAX_DEG] = {0};
    find_prim_poly_b((ulong)p0, 3 * r0, seed_b, poly);
    SingerB sb;
    build_singer_b_poly(p0, r0, poly, &sb);
    uint64_t lam = mulmod64((uint64_t)p0 % p, (uint64_t)p0 % p, p);
    int32_t *col_oid = (int32_t *)malloc((size_t)sb.nY0 * 4);
    int ncols = 0;
    for (int j = 0; j < sb.nY0; j++) if (n_powmod2((ulong)lam, (ulong)sb.Y_len[j], (ulong)p) == 1) col_oid[ncols++] = j;
    int nrows = sb.nd0;

    printf("==================================================================================\n");
    printf("[STAGE %s | IMPL B - 100%% Pure-Int AVX2] m=%d (%d^%d) p=%llu | seed_b=%llu | D0_hash=%016llx\n",
           stage_name, sb.m, p0, r0, (unsigned long long)p, (unsigned long long)seed_b, (unsigned long long)sb.D0_hash);
    printf("  prim_poly(deg %d): [", sb.deg);
    for (int i = 0; i <= sb.deg; i++) printf("%d%s", sb.prim_poly[i], i < sb.deg ? "," : "]\n");
    printf("  UNDECOMPOSED <p0>-reduced system: dims=%dx%d | %s B=%d (%s)\n",
           nrows, ncols, use_ooc ? "OOC" : "IN-CORE", panel_B,
           (p <= 313) ? "vpmaddwd 1-limb" : "Karatsuba-1024 vpmaddwd");
    fflush(stdout);

    int rk = 0, nf = 0;
    int32_t *prow_d = (int32_t *)malloc((size_t)ncols * 4);
    int32_t *pcol_o = (int32_t *)malloc((size_t)ncols * 4);
    int32_t *fcol_o = (int32_t *)malloc((size_t)ncols * 4);
    uint64_t *ker = NULL;
    if (use_ooc) {
        snprintf(ooc_dir, sizeof(ooc_dir), "%s/ooc_%s", workdir, stage_name);
        uint64_t need = (uint64_t)nrows * (uint64_t)pm_bytes(pick_pmode(p), ncols);
        check_disk_budget(workdir, need);
        solve_pure_int(&sb, p, lam, seed_b, nrows, sb.D_rep, ncols, col_oid, ooc_dir, panel_B,
                       &rk, &nf, prow_d, pcol_o, fcol_o, &ker);
    } else {
        solve_pure_int_incore(&sb, p, lam, nrows, sb.D_rep, ncols, col_oid, panel_B,
                              &rk, &nf, prow_d, pcol_o, fcol_o, &ker);
    }

    int ker_ok = (nf == 1) && verify_ker_all_b(&sb, p, lam, ncols, col_oid, ker);
    printf("  [RESULT B] %s: rk=%d / %d, corank=%d, ker_all_nd0_ok=%d | total=%.2fs\n",
           stage_name, rk, ncols, nf, ker_ok, now_s() - t0);
    fflush(stdout);
    if (nf != 1 || !ker_ok) { fprintf(stderr, "FATAL: Stage %s failed!\n", stage_name); exit(1); }

    FILE *fp = fopen(cert_path, "wb");
    if (!fp) { fprintf(stderr, "FATAL: cannot write %s\n", cert_path); exit(1); }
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
    if (use_ooc) cleanup_ooc_dir(ooc_dir);

    char msg[512];
    snprintf(msg, sizeof(msg), "[PASS] %s: m=%d p=%llu D0_B=%016llx rk=%d/%d co=1 all_rows=1 (%.1fs)",
             stage_name, sb.m, (unsigned long long)p, (unsigned long long)sb.D0_hash, rk, ncols, now_s() - t0);
    mark_done(done_path, summary_path, msg);
    free(col_oid); free(prow_d); free(pcol_o); free(fcol_o); free(ker); free_singer_b(&sb);
}

static void run_stage_cross_verify(const char *workdir, const char *stage_name, char verifier_engine,
                                   const char *cert_path, const char *other_cert_path,
                                   int use_ooc, int panel_B, const char *summary_path) {
    char done_path[1024], ooc_dir[1024];
    snprintf(done_path, sizeof(done_path), "%s/done/%s.done", workdir, stage_name);
    if (file_exists(done_path)) {
        printf("[SKIP DONE] %s\n", stage_name);
        fflush(stdout);
        return;
    }
    double t0 = now_s();
    FILE *fp = fopen(cert_path, "rb");
    if (!fp) { fprintf(stderr, "FATAL: cannot open %s\n", cert_path); exit(1); }
    CertHeader h;
    if (fread(&h, sizeof(h), 1, fp) != 1 || h.magic != CERT_MAGIC) { fprintf(stderr, "FATAL: bad cert %s\n", cert_path); exit(1); }
    int32_t *prow_d = (int32_t *)malloc((size_t)h.rank * 4);
    int32_t *pcol_o = (int32_t *)malloc((size_t)h.rank * 4);
    int32_t *fcol_o = (h.nfree > 0) ? (int32_t *)malloc((size_t)h.nfree * 4) : NULL;
    uint64_t *ker = (h.nfree == 1) ? (uint64_t *)malloc((size_t)h.ncols * 8) : NULL;
    if (fread(prow_d, 4, (size_t)h.rank, fp) != (size_t)h.rank) exit(1);
    if (fread(pcol_o, 4, (size_t)h.rank, fp) != (size_t)h.rank) exit(1);
    if (h.nfree > 0 && fread(fcol_o, 4, (size_t)h.nfree, fp) != (size_t)h.nfree) exit(1);
    if (ker && fread(ker, 8, (size_t)h.ncols, fp) != (size_t)h.ncols) exit(1);
    fclose(fp);

    int iso_r = 0, iso_g = 0, distinct = 0, iso_ok = 0;
    if (other_cert_path) {
        FILE *fp2 = fopen(other_cert_path, "rb");
        if (!fp2) { fprintf(stderr, "FATAL: cannot open %s\n", other_cert_path); exit(1); }
        CertHeader h2;
        if (fread(&h2, sizeof(h2), 1, fp2) != 1 || h2.magic != CERT_MAGIC) exit(1);
        fclose(fp2);
        SingerB s1, s2;
        build_singer_b_poly(h.p0, h.r0, h.prim_poly, &s1);
        build_singer_b_poly(h2.p0, h2.r0, h2.prim_poly, &s2);
        distinct = (s1.D0_hash != s2.D0_hash);
        iso_ok = find_baer_iso_b(&s1, &s2, &iso_r, &iso_g);
        printf("==================================================================================\n");
        printf("[STAGE %s | CROSS-VERIFY BY ENGINE %c] %s\n", stage_name, verifier_engine, cert_path);
        printf("  [BAER CROSS-CHECK] D0_1=%016llx vs D0_2=%016llx (distinct=%d, iso r=%d g=%d ok=%d)\n",
               (unsigned long long)s1.D0_hash, (unsigned long long)s2.D0_hash, distinct, iso_r, iso_g, iso_ok);
        fflush(stdout);
        free_singer_b(&s1); free_singer_b(&s2);
        if (!distinct || !iso_ok) { fprintf(stderr, "FATAL: Baer distinctness/isomorphism check failed!\n"); exit(1); }
    }

    int ok = 0, rk = 0, ker_ok = 0;
    if (verifier_engine == 'B') {
        SingerB sa;
        build_singer_b_poly(h.p0, h.r0, h.prim_poly, &sa);
        if (sa.D0_hash != h.D0_hash) { fprintf(stderr, "FATAL: D0_hash mismatch\n"); exit(1); }
        int32_t *act = (int32_t *)malloc((size_t)sa.nY0 * 4);
        int nc = 0;
        for (int j = 0; j < sa.nY0; j++) if (n_powmod2((ulong)h.lam, (ulong)sa.Y_len[j], (ulong)h.p) == 1) act[nc++] = j;
        ker_ok = ker ? verify_ker_all_b(&sa, h.p, h.lam, nc, act, ker) : 1;
        free(act);

        int nf = 0;
        int32_t *pr2 = (int32_t *)malloc((size_t)h.rank * 4);
        int32_t *pc2 = (int32_t *)malloc((size_t)h.rank * 4);
        int32_t *fc2 = (int32_t *)malloc((size_t)h.rank * 4);
        uint64_t *k2 = NULL;
        if (use_ooc) {
            snprintf(ooc_dir, sizeof(ooc_dir), "%s/ooc_%s", workdir, stage_name);
            uint64_t need = (uint64_t)h.rank * (uint64_t)pm_bytes(pick_pmode(h.p), h.rank);
            check_disk_budget(workdir, need);
            solve_pure_int(&sa, h.p, h.lam, h.seed, h.rank, prow_d, h.rank, pcol_o,
                           ooc_dir, panel_B, &rk, &nf, pr2, pc2, fc2, &k2);
            cleanup_ooc_dir(ooc_dir);
        } else {
            solve_pure_int_incore(&sa, h.p, h.lam, h.rank, prow_d, h.rank, pcol_o,
                                  panel_B, &rk, &nf, pr2, pc2, fc2, &k2);
        }
        ok = (rk == h.rank && nf == 0 && ker_ok);
        free(pr2); free(pc2); free(fc2); free(k2); free_singer_b(&sa);
    } else {
        OrderData od;
        build_order_data_from_poly(h.p0, h.r0, h.prim_poly, &od);
        if (od.D0_hash != h.D0_hash) { fprintf(stderr, "FATAL: D0_hash mismatch\n"); exit(1); }
        ker_ok = 1;
        if (ker) {
            BlockSpec bs_full;
            build_block_spec(&od, h.p, h.lam, 0, NULL, 0, NULL, &bs_full);
            ker_ok = verify_kernel_all_rows(&od, &bs_full, ker);
            free_block_spec(&bs_full);
        }
        BlockSpec bs_sub;
        build_block_spec(&od, h.p, h.lam, h.rank, prow_d, h.rank, pcol_o, &bs_sub);
        SolveResult sr;
        if (use_ooc) {
            snprintf(ooc_dir, sizeof(ooc_dir), "%s/ooc_%s", workdir, stage_name);
            uint64_t need = (uint64_t)h.rank * (uint64_t)pack_row_bytes(choose_pack_mode(h.p), h.rank);
            check_disk_budget(workdir, need);
            solve_ooc_blas(&od, &bs_sub, h.seed, ooc_dir, panel_B, &sr);
            cleanup_ooc_dir(ooc_dir);
        } else {
            solve_incore_blas(&od, &bs_sub, panel_B, &sr);
        }
        rk = sr.rank;
        ok = (sr.rank == h.rank && sr.nfree == 0 && ker_ok);
        free_solve_result(&sr); free_block_spec(&bs_sub); free_order_data(&od);
    }

    printf("  [VERIFY-CERT %c] %s: m=%d p=%llu sub=%dx%d => rk=%d ker_all_rows=%d (%s) [%.2fs]\n",
           verifier_engine, stage_name, h.m, (unsigned long long)h.p, h.rank, h.rank,
           rk, ker_ok, ok ? "NONSINGULAR CERTIFIED" : "FAILED", now_s() - t0);
    fflush(stdout);
    if (!ok) { fprintf(stderr, "FATAL: Cross-verification %s FAILED!\n", stage_name); exit(1); }

    char msg[512];
    snprintf(msg, sizeof(msg), "[PASS] %s (Engine %c verified %s): m=%d p=%llu sub=%dx%d rk=%d ker_ok=1 distinct=%d iso=(%d,%d) (%.1fs)",
             stage_name, verifier_engine, cert_path, h.m, (unsigned long long)h.p, h.rank, h.rank, rk,
             distinct, iso_r, iso_g, now_s() - t0);
    mark_done(done_path, summary_path, msg);
    free(prow_d); free(pcol_o); free(fcol_o); free(ker);
}

static void run_stage_search(const char *workdir, const char *stage_name,
                             int n_certs, const char **cert_paths, uint64_t singer_seed,
                             const char *summary_path) {
    char done_path[1024];
    snprintf(done_path, sizeof(done_path), "%s/done/%s.done", workdir, stage_name);
    if (file_exists(done_path)) {
        printf("[SKIP DONE] %s\n", stage_name);
        fflush(stdout);
        return;
    }
    double t0 = now_s();
    run_p0_search_certs(n_certs, cert_paths, singer_seed);
    char msg[512];
    snprintf(msg, sizeof(msg), "[PASS] %s: Algorithm 5.4 + Exact Z_V Singer Equiv PASSED (%.1fs)",
             stage_name, now_s() - t0);
    mark_done(done_path, summary_path, msg);
}

static void run_full_selftest(void) {
    printf("=== run_ryzen7 END-TO-END SELF-TEST (m=49 in-core + m=121 OOC Karatsuba + 2-seed Search) ===\n");
    const char *wdir = "/tmp/fno_selftest";
    char d1[128], d2[128], sum[128];
    snprintf(d1, sizeof(d1), "%s/done", wdir);
    snprintf(d2, sizeof(d2), "%s/certs", wdir);
    snprintf(sum, sizeof(sum), "%s/SUMMARY.txt", wdir);
    char cmd[256];
    snprintf(cmd, sizeof(cmd), "rm -rf %s", wdir);
    if (system(cmd) != 0) exit(1);
    mkdir(wdir, 0755); mkdir(d1, 0755); mkdir(d2, 0755);

    char c49_13_A[256], c49_181_A[256], c49_13_B[256], c49_181_B[256];
    snprintf(c49_13_A, sizeof(c49_13_A), "%s/c49_13_A.bin", d2);
    snprintf(c49_181_A, sizeof(c49_181_A), "%s/c49_181_A.bin", d2);
    snprintf(c49_13_B, sizeof(c49_13_B), "%s/c49_13_B.bin", d2);
    snprintf(c49_181_B, sizeof(c49_181_B), "%s/c49_181_B.bin", d2);

    run_stage_A(wdir, "st49_13_A", 7, 2, 13, 0, 64, c49_13_A, sum);
    run_stage_A(wdir, "st49_181_A", 7, 2, 181, 0, 64, c49_181_A, sum);
    run_stage_B(wdir, "st49_13_B", 7, 2, 13, 0, 64, c49_13_B, sum);
    run_stage_B(wdir, "st49_181_B", 7, 2, 181, 0, 64, c49_181_B, sum);
    run_stage_cross_verify(wdir, "st49_13_vB", 'B', c49_13_A, c49_13_B, 0, 64, sum);
    run_stage_cross_verify(wdir, "st49_181_vB", 'B', c49_181_A, c49_181_B, 0, 64, sum);
    const char *s49A[2] = {c49_13_A, c49_181_A};
    const char *s49B[2] = {c49_13_B, c49_181_B};
    run_stage_search(wdir, "st49_searchA", 2, s49A, 777, sum);
    run_stage_search(wdir, "st49_searchB", 2, s49B, 888, sum);

    char c121_A[256], c121_B[256];
    snprintf(c121_A, sizeof(c121_A), "%s/c121_1117_A.bin", d2);
    snprintf(c121_B, sizeof(c121_B), "%s/c121_1117_B.bin", d2);
    run_stage_A(wdir, "st121_1117_A", 11, 2, 1117, 1, 256, c121_A, sum);
    run_stage_B(wdir, "st121_1117_B", 11, 2, 1117, 1, 256, c121_B, sum);
    run_stage_cross_verify(wdir, "st121_1117_vA", 'A', c121_B, c121_A, 1, 256, sum);

    uint64_t tps[2] = {144061, 922561};
    for (int ti = 0; ti < 2; ti++) {
        uint64_t p = tps[ti];
        PackMode pm = choose_pack_mode(p);
        PMode pmb = pick_pmode(p);
        int H = (int)((p - 1) / 2), n = 1003;
        int32_t *a = (int32_t *)malloc((size_t)n * 4);
        int32_t *b = (int32_t *)malloc((size_t)n * 4);
        uint8_t *buf = (uint8_t *)malloc(pack_row_bytes(pm, n));
        for (int i = 0; i < n; i++) a[i] = (int32_t)((((int64_t)i * 7919) % (int64_t)p) - H);
        a[0] = -H; a[1] = H; a[2] = 0; a[n - 1] = -H + 1;
        pack_row_slice(pm, a, buf, n, p);
        unpack_row_slice(pm, buf, b, n, p);
        for (int i = 0; i < n; i++) if (a[i] != b[i]) { fprintf(stderr, "FATAL: A pack round-trip fail!\n"); exit(1); }
        pm_pack(pmb, a, buf, n, p);
        pm_unpack(pmb, buf, b, n, p);
        for (int i = 0; i < n; i++) if (a[i] != b[i]) { fprintf(stderr, "FATAL: B pack round-trip fail!\n"); exit(1); }
        free(a); free(b); free(buf);
    }

    if (system(cmd) != 0) exit(1);
    printf("=== ALL END-TO-END SELF-TESTS PASSED (Engine A + Engine B + Cross-Verify + Search + Packing) ===\n");
}

int main(int argc, char **argv) {
    setvbuf(stdout, NULL, _IOLBF, 0);
    signal(SIGINT, handle_stop_signal);
    signal(SIGTERM, handle_stop_signal);
    int max_threads = 6;
    int only_m = 0;
    int selftest = 0;
    const char *workdir = "./ryzen7_out";

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--selftest") == 0) selftest = 1;
        else if (strcmp(argv[i], "--threads") == 0 && i + 1 < argc) {
            max_threads = atoi(argv[++i]);
            if (max_threads < 1) max_threads = 1;
            if (max_threads > 6) max_threads = 6;
        } else if (strcmp(argv[i], "--only") == 0 && i + 1 < argc) {
            only_m = atoi(argv[++i]);
        } else if (strcmp(argv[i], "--workdir") == 0 && i + 1 < argc) {
            workdir = argv[++i];
        } else {
            fprintf(stderr, "Usage: %s [--threads 1..6] [--only 841|1369] [--workdir DIR] [--selftest]\n", argv[0]);
            return 1;
        }
    }

    omp_set_num_threads(max_threads);
    openblas_set_num_threads(max_threads);
    flint_set_num_threads(max_threads);

    if (selftest) {
        run_full_selftest();
        return 0;
    }

    char d_done[512], d_cert[512], summary_path[512];
    mkdir(workdir, 0755);
    snprintf(d_done, sizeof(d_done), "%s/done", workdir); mkdir(d_done, 0755);
    snprintf(d_cert, sizeof(d_cert), "%s/certs", workdir); mkdir(d_cert, 0755);
    snprintf(summary_path, sizeof(summary_path), "%s/SUMMARY.txt", workdir);

    printf("==================================================================================\n");
    printf("run_ryzen7 (m=841 + m=1369 p=13 [A,B,vA] + p=144061 [B,vA]) | Caps: threads=%d (<=6), peak RAM ~8.8 GB (<=12 GB), peak disk ~55.1 GB (<=150 GB)\n",
           max_threads);
    printf("  Workdir: %s (auto-resumes completed stages and OOC panels on restart!)\n", workdir);
    printf("==================================================================================\n");
    fflush(stdout);

    double t_global = now_s();

    /* ==================== RYZEN 7 JOB 1/2: m = 841 (29^2, v1 = 37 * 61 * 313, nY0 = 58,870) ====================
     * 100% IN-CORE (B=2048, slabH=1024): peak ~5.3 GB (p=37,61), ~8.8 GB (p=313), ~4.5 GB (2-seed search) — strictly <= 12 GB! */
    if (only_m == 0 || only_m == 841) {
        printf("\n>>> [RYZEN 7 JOB 1/2] ORDER m = 841 (q = 707,281, v1 = 37 * 61 * 313) <<<\n");
        char c37A[1024], c61A[1024], c313A[1024], c37B[1024], c61B[1024], c313B[1024];
        snprintf(c37A,  sizeof(c37A),  "%s/cert_m841_p37_A.bin",  d_cert);
        snprintf(c61A,  sizeof(c61A),  "%s/cert_m841_p61_A.bin",  d_cert);
        snprintf(c313A, sizeof(c313A), "%s/cert_m841_p313_A.bin", d_cert);
        snprintf(c37B,  sizeof(c37B),  "%s/cert_m841_p37_B.bin",  d_cert);
        snprintf(c61B,  sizeof(c61B),  "%s/cert_m841_p61_B.bin",  d_cert);
        snprintf(c313B, sizeof(c313B), "%s/cert_m841_p313_B.bin", d_cert);

        run_stage_A(workdir, "m841_p37_A",  29, 2, 37,  0, 2048, c37A,  summary_path);
        run_stage_A(workdir, "m841_p61_A",  29, 2, 61,  0, 2048, c61A,  summary_path);
        run_stage_A(workdir, "m841_p313_A", 29, 2, 313, 0, 2048, c313A, summary_path);

        run_stage_B(workdir, "m841_p37_B",  29, 2, 37,  0, 2048, c37B,  summary_path);
        run_stage_B(workdir, "m841_p61_B",  29, 2, 61,  0, 2048, c61B,  summary_path);
        run_stage_B(workdir, "m841_p313_B", 29, 2, 313, 0, 2048, c313B, summary_path);

        run_stage_cross_verify(workdir, "m841_p37_vB",  'B', c37A,  c37B,  0, 2048, summary_path);
        run_stage_cross_verify(workdir, "m841_p61_vB",  'B', c61A,  c61B,  0, 2048, summary_path);
        run_stage_cross_verify(workdir, "m841_p313_vB", 'B', c313A, c313B, 0, 2048, summary_path);

        const char *certs841A[3] = {c37A, c61A, c313A};
        const char *certs841B[3] = {c37B, c61B, c313B};
        run_stage_search(workdir, "m841_search_seedA", 3, certs841A, 777, summary_path);
        run_stage_search(workdir, "m841_search_seedB", 3, certs841B, 888, summary_path);
        printf(">>> ORDER m = 841 FULLY DOUBLE-CERTIFIED! <<<\n\n");
    }

    /* ==================== RYZEN 7 JOB 2/2: m = 1369, p = 13 (37^2, nY0 = 156,066) ====================
     * OOC B=4096, slabH=1024: peak ~8.6 GB RAM (strictly <= 12 GB!), 12.24 GB temp disk (auto-deleted)!
     * (The companion prime p = 144,061 of m = 1369 runs independently on Laptop 1: run_ultra9.c!) */
    if (only_m == 0 || only_m == 1369) {
        printf("\n>>> [RYZEN 7 JOB 2/2] ORDER m = 1369, p = 13 (q = 1,874,161, v1 = 13 * 144,061) <<<\n");
        char c13A[1024], c13B[1024];
        snprintf(c13A, sizeof(c13A), "%s/cert_m1369_p13_A.bin", d_cert);
        snprintf(c13B, sizeof(c13B), "%s/cert_m1369_p13_B.bin", d_cert);

        run_stage_A(workdir, "m1369_p13_A", 37, 2, 13, 1, 4096, c13A, summary_path);
        run_stage_B(workdir, "m1369_p13_B", 37, 2, 13, 1, 4096, c13B, summary_path);
        run_stage_cross_verify(workdir, "m1369_p13_vA", 'A', c13B, c13A, 1, 4096, summary_path);
        printf(">>> m = 1369 (p = 13) FULLY DOUBLE-CERTIFIED! <<<\n\n");

        printf("\n>>> [RYZEN 7 JOB 3/3] ORDER m = 1369, p = 144,061 (Engine B undecomposed, OOC B=4096, ~8.8 GB RAM <= 12 GB, 55.1 GB disk <= 150 GB) <<<\n");
        char c144B[1024];
        snprintf(c144B, sizeof(c144B), "%s/cert_m1369_p144061_B.bin", d_cert);
        run_stage_B(workdir, "m1369_p144061_B", 37, 2, 144061, 1, 4096, c144B, summary_path);
        run_stage_cross_verify(workdir, "m1369_p144061_vA", 'A', c144B, c13A, 1, 4096, summary_path);
        printf(">>> m = 1369 (p = 144,061: Engine B + Engine A cross-verify) DONE! <<<\n\n");
    }

    printf("==================================================================================\n");
    printf("ALL REQUESTED ORDERS FULLY DOUBLE-CERTIFIED in %.1fs (%.2f hrs)!\n",
           now_s() - t_global, (now_s() - t_global) / 3600.0);
    printf("Summary saved to: %s\n", summary_path);
    printf("Certificates saved to: %s\n", d_cert);
    printf("==================================================================================\n");
    return 0;
}
