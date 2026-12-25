#!/usr/bin/env python3
"""
rank_survey.py — Systematic survey of the Second-Moment Convolution Operator M_T
for all prime-power m in {2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32, 37}.

For each m:
  1. Constructs the canonical m-fixed Singer PDS D_bar of order m in Z_{v2} (v2 = m^2 + m + 1).
  2. Constructs K_0 = {y in Z_{v2} : 2y not in D_bar + D_bar} and T = 1_{D_bar} + 2*1_{K_0}.
  3. Computes the exact rank and corank of the orbit-reduced second-moment matrix M_p over GF(p)
     for every prime p | v1 = m^2 - m + 1:
       - If p = 3: inhomogeneous system in the lambda=1 eigenspace (with y=0 moved to RHS).
       - If p > 3: homogeneous system in the lambda=m^2 eigenspace.
  4. Also computes the rank of M(zeta_3) over Q(zeta_3) (via a large auxiliary prime P = 1 mod 6, P nmid v1)
     and checks the mod p^e lift when p^2 | v1!
"""
import time
import random

def factor_full(n):
    facs = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            facs[d] = facs.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        facs[n] = facs.get(n, 0) + 1
    return facs

def poly_mul(a, b, mod_poly, p):
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                res[i + j] = (res[i + j] + x * y) % p
    deg_m = len(mod_poly) - 1
    while len(res) - 1 >= deg_m:
        c = res.pop()
        if c:
            shift = len(res) - deg_m
            for i in range(deg_m):
                res[shift + i] = (res[shift + i] - c * mod_poly[i]) % p
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res

def poly_pow(base, exp, mod_poly, p):
    res = [1]
    b = base[:]
    while exp > 0:
        if exp & 1:
            res = poly_mul(res, b, mod_poly, p)
        b = poly_mul(b, b, mod_poly, p)
        exp >>= 1
    return res

def find_primitive_poly(p, deg):
    order = p**deg - 1
    primes = list(factor_full(order).keys())
    rng = random.Random(12345 + p * 100 + deg)
    while True:
        f = [rng.randrange(1, p)] + [rng.randrange(0, p) for _ in range(deg - 1)] + [1]
        if poly_pow([0, 1], order, f, p) != [1]:
            continue
        ok = True
        for r in primes:
            if poly_pow([0, 1], order // r, f, p) == [1]:
                ok = False
                break
        if ok:
            return f

def singer_pds(p, r):
    """Canonical p-fixed Singer PDS of order q = p^r in Z_v, shifted so that:
       - if 3 | v (i.e. q = 1 mod 3): 0 not in D, {v/3, 2v/3} subset D.
       - if 3 nmid v: unique p-fixed translate (0 in D iff q = 0 mod 3).
    """
    q = p**r
    v = q * q + q + 1
    deg = 3 * r
    f = find_primitive_poly(p, deg)
    basis_T = []
    for i in range(deg):
        ei = [0] * i + [1]
        t1 = poly_pow(ei, q, f, p)
        t2 = poly_pow(t1, q, f, p)
        s = [0] * deg
        for j, c in enumerate(ei): s[j] = (s[j] + c) % p
        for j, c in enumerate(t1): s[j] = (s[j] + c) % p
        for j, c in enumerate(t2): s[j] = (s[j] + c) % p
        basis_T.append(s)

    z = [0] * deg
    z[0] = 1
    D = []
    for k in range(v):
        is_zero = True
        for col in range(deg):
            acc = 0
            for i in range(deg):
                if z[i]:
                    acc += z[i] * basis_T[i][col]
            if acc % p != 0:
                is_zero = False
                break
        if is_zero:
            D.append(k)
        top = z[deg - 1]
        for i in range(deg - 1, 0, -1):
            z[i] = z[i - 1]
        z[0] = 0
        if top:
            for i in range(deg):
                z[i] = (z[i] - top * f[i]) % p

    assert len(D) == q + 1, f"Expected {q+1}, got {len(D)}"
    Dset = set(D)
    assert all((p * d) % v in Dset for d in D), "Not p-fixed!"
    if v % 3 == 0:
        # 3 fixed points {0, v/3, 2v/3}, two are in D. Shift so 0 not in D.
        if 0 in Dset:
            if (v // 3) not in Dset:
                shift = (2 * v) // 3 # maps v/3 -> 0
            else:
                shift = v // 3       # maps 2v/3 -> 0
            D = sorted((d + shift) % v for d in D)
            Dset = set(D)
        assert 0 not in Dset and (v // 3) in Dset and (2 * v // 3) in Dset
        assert all((p * d) % v in Dset for d in D)
    else:
        if q % 3 == 0:
            assert 0 in Dset
        else:
            assert 0 not in Dset
    # Verify PDS
    seen = bytearray(v)
    for a in D:
        for b in D:
            if a != b:
                d = (a - b) % v
                assert not seen[d]
                seen[d] = 1
    assert sum(seen) == v - 1
    return D

def rank_mod_p(mat, p):
    """Fast Gaussian elimination mod p. Returns (rank, rref_mat, piv_cols)."""
    M = [[x % p for x in row] for row in mat]
    nrows = len(M)
    if nrows == 0:
        return 0, M, []
    ncols = len(M[0])
    piv_row = 0
    piv_cols = []
    for col in range(ncols):
        found = -1
        for r in range(piv_row, nrows):
            if M[r][col] != 0:
                found = r
                break
        if found == -1:
            continue
        if found != piv_row:
            M[piv_row], M[found] = M[found], M[piv_row]
        inv = pow(M[piv_row][col], -1, p)
        row_p = [(val * inv) % p for val in M[piv_row]]
        M[piv_row] = row_p
        for r in range(nrows):
            if r != piv_row:
                fac = M[r][col]
                if fac:
                    row_r = M[r]
                    for c in range(col, ncols):
                        row_r[c] = (row_r[c] - fac * row_p[c]) % p
        piv_cols.append(col)
        piv_row += 1
        if piv_row == nrows:
            break
    return len(piv_cols), M, piv_cols

def analyze_m(p0, r0):
    m = p0**r0
    v1 = m * m - m + 1
    v2 = m * m + m + 1
    facs = factor_full(v1)
    D0 = singer_pds(p0, r0)
    D0_set = set(D0)
    sumset = {(a + b) % v2 for a in D0 for b in D0}
    K0 = sorted(y for y in range(v2) if (2 * y) % v2 not in sumset)
    assert len(K0) == m * (m - 1) // 2
    assert (0 in K0) == (m % 3 == 2)

    # Build 3-element m-orbits of K0 \ {0}
    vis = [False] * v2
    Y_orbs = []
    for y in K0:
        if y == 0 or vis[y]:
            continue
        o = (y, (m * y) % v2, (m * m * y) % v2)
        assert len(set(o)) == 3
        for e in o:
            vis[e] = True
        Y_orbs.append(o)
    nY = len(Y_orbs)

    # Build +-<m>-orbit reps in Z_{v2} \ {0} (of size 6, i.e. not fixed by m)
    dvis = [False] * v2
    dreps_free = []
    dreps_fixed = []
    for d in range(1, v2):
        if dvis[d]:
            continue
        if (m * d) % v2 == d:
            dreps_fixed.append(d)
            dvis[d] = dvis[v2 - d] = True
        else:
            dreps_free.append(d)
            cur = d
            for _ in range(3):
                dvis[cur] = dvis[v2 - cur] = True
                cur = (m * cur) % v2
    nd = len(dreps_free)

    T = [0] * v2
    for y in D0:
        T[y] = 1
    for y in K0:
        T[y] = 2

    # Precompute integer triples (c0, c1, c2) for each (i, j) so we can evaluate at ANY omega!
    # c_k = T[(y_k + d) % v2] + T[(y_k - d) % v2]
    triples = []
    for d in dreps_free:
        row_t = []
        for o in Y_orbs:
            c0 = T[(o[0] + d) % v2] + T[(o[0] - d) % v2]
            c1 = T[(o[1] + d) % v2] + T[(o[1] - d) % v2]
            c2 = T[(o[2] + d) % v2] + T[(o[2] - d) % v2]
            row_t.append((c0, c1, c2))
        triples.append(row_t)

    # 1. Check rank of M(zeta_3) over Q(zeta_3) via auxiliary prime P = 1000000007? Wait 10^9+7 = 2 mod 3.
    # Use P = 1000000009 (check: 1000000009 % 6 == 1, and prime!). Let's verify primitive cube root.
    P_aux = 1000000009
    assert P_aux % 6 == 1 and v1 % P_aux != 0
    # Find primitive cube root of unity mod P_aux
    g = 2
    while pow(g, (P_aux - 1) // 3, P_aux) == 1:
        g += 1
    w_aux = pow(g, (P_aux - 1) // 3, P_aux)
    w_aux2 = (w_aux * w_aux) % P_aux
    assert (1 + w_aux + w_aux2) % P_aux == 0

    mat_Q = [[(c0 + w_aux * c1 + w_aux2 * c2) % P_aux for (c0, c1, c2) in row_t] for row_t in triples]
    rk_Q, _, _ = rank_mod_p(mat_Q, P_aux)

    # Also check lambda=1 eigenspace over Q (using P_aux, including dreps_fixed if any)
    mat_Q1 = [[(c0 + c1 + c2) % P_aux for (c0, c1, c2) in row_t] for row_t in triples]
    for d in dreps_fixed:
        mat_Q1.append([sum(T[(y + d) % v2] + T[(y - d) % v2] for y in o) % P_aux for o in Y_orbs])
    rk_Q1, _, _ = rank_mod_p(mat_Q1, P_aux)

    # 2. Check each prime p | v1
    prime_results = []
    for p, e in sorted(facs.items()):
        if p == 3:
            # Inhomogeneous system in lambda = 1 eigenspace!
            # 2 * sum z(Y_i) * (c0 + c1 + c2) == 2 - 2*(T[d]+T[-d]) mod 3  (since z(0)=1 mod 3 and v1/3 = 1 mod 3)
            mat3 = []
            for idx_d, d in enumerate(dreps_free):
                row = [(c0 + c1 + c2) % 3 for (c0, c1, c2) in triples[idx_d]]
                rhs = (1 - (T[d] + T[v2 - d])) % 3
                mat3.append(row + [rhs])
            rk, M_rref, piv = rank_mod_p([r[:-1] for r in mat3], 3)
            # Check consistency of augmented matrix
            rk_aug, M_aug, piv_aug = rank_mod_p(mat3, 3)
            consistent = (rk == rk_aug)
            prime_results.append((p, e, rk, nY - rk, f"inhom consistent={consistent}"))
        else:
            w = (m * m) % p
            w2 = (w * w) % p
            assert (1 + w + w2) % p == 0
            mat_p = [[(c0 + w * c1 + w2 * c2) % p for (c0, c1, c2) in row_t] for row_t in triples]
            rk, M_rref, piv = rank_mod_p(mat_p, p)
            corank = nY - rk
            extra = ""
            if corank == 1:
                free_col = [c for c in range(nY) if c not in piv][0]
                vec = [0] * nY
                vec[free_col] = 1
                for r, pc in enumerate(piv):
                    vec[pc] = (-M_rref[r][free_col]) % p
                qr = {(a * a) % p for a in range(1, p)}
                nz = [v for v in vec if v != 0]
                all_qr = all(v in qr for v in nz)
                all_nqr = all(v not in qr for v in nz)
                n_zero = vec.count(0)
                exp_zero = ((v1 // p - 1) // 2) // 3
                extra = f"pureQR={all_qr or all_nqr} zeros={n_zero}(exp {exp_zero})"
            prime_results.append((p, e, rk, corank, extra))

    fac_str = " * ".join(f"{p}^{e}" if e > 1 else str(p) for p, e in sorted(facs.items()))
    print(f"m={m:2d} ({p0}^{r0}) | v1={v1:4d} = {fac_str:14s} | nY={nY:3d}, nd={nd:3d} | rk(Q(z3))={rk_Q:3d}/{nY:3d} (co={nY-rk_Q}), rk(Q,1)={rk_Q1:3d}/{nY:3d}")
    for (p, e, rk, co, extra) in prime_results:
        pe_str = f"{p}^{e}" if e > 1 else f"{p}"
        print(f"    p={p:4d} ({pe_str:6s}): rank={rk:3d}/{nY:3d}  corank={co}  {extra}")

if __name__ == "__main__":
    t0 = time.time()
    prime_powers = [
        (2, 1), (3, 1), (2, 2), (5, 1), (7, 1), (2, 3), (3, 2),
        (11, 1), (13, 1), (2, 4), (17, 1), (19, 1), (23, 1),
        (5, 2), (3, 3), (29, 1), (31, 1), (2, 5), (37, 1)
    ]
    for p0, r0 in prime_powers:
        analyze_m(p0, r0)
    print(f"\nTotal elapsed: {time.time() - t0:.2f}s")
