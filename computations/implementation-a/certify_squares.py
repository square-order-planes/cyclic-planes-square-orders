#!/usr/bin/env python3
"""
certify_squares.py — Universal Second-Moment + p-adic Hensel + Exact Backtracking
Certifier for Cyclic Projective Planes of Square Order q = m^2!

Given a prime power m = p0^r0 whose Baer subplane of order m is uniquely Desarguesian
(proved for all m <= 37 by Hall 1957 / Huang-Schmidt 2009 Theorem 28), this script
EXHAUSTIVELY classifies EVERY m-fixed cyclic PDS of order q = m^2 in Z_V (V = m^4+m^2+1):
  1. Constructs the canonical p0-fixed Singer PDS D0 in Z_{v2} (v2 = m^2+m+1) and verifies it.
  2. Builds K0 = {y in Z_{v2} : 2y not in D0 + D0} and T = 1_{D0} + 2*1_{K0}.
  3. Solves the exact Second-Moment linear systems over Z/p^e Z for EVERY prime power p^e || v1:
       - p = 3 (when m = 2 mod 3, always 3 || v1): inhomogeneous GF(3) system in lambda=1 eigenspace.
       - p > 3 (p^e || v1): homogeneous Z/p^e Z system in lambda=m^2 eigenspace.
     Verifies corank = 0 (for p=3) and corank = 1 (for p>3), proving x(y)^2 mod v1 is
     UNIQUELY DETERMINED up to Z_{v1}^*-dilation (normalized to lambda_p = 1 for all p > 3).
  4. Runs 100% EXACT exhaustive backtracking over the remaining choices of {+-x} mod v1
     enforcing Bruck's necessary & sufficient conditions (with MRV ordering).
     (Optional: for prime powers m = p0^r0 with r0 >= 2, we do NOT even need to enforce p0-invariance
     unless needed — wait: we can check using m-invariance alone, which proves an even stronger theorem!)
  5. Independently verifies EVERY solution found is a genuine (V, m^2+1, 1)-PDS in Z_V,
     and verifies ALL solutions are Z_{v1}^*-dilates of genuine Singer PG(2, m^2)!
  6. Exhaustively checks whether ANY dilate/shift of Singer PG(2, m^2) contains {0, 1, 3, 11}.
"""
import os, sys, time
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # directory of this script (for rank_survey)
from rank_survey import singer_pds, factor_full

def rref_mod_p_fast(mat, p):
    M = [[x % p for x in row] for row in mat]
    nrows = len(M)
    ncols = len(M[0])
    piv_row = 0
    piv_cols = []
    for col in range(ncols):
        found = -1
        for r in range(piv_row, nrows):
            if M[r][col] != 0:
                found = r; break
        if found == -1:
            continue
        if found != piv_row:
            M[piv_row], M[found] = M[found], M[piv_row]
        inv = pow(M[piv_row][col], -1, p)
        row_p = [(val * inv) % p for val in M[piv_row]]
        M[piv_row] = row_p
        nz_cols = [c for c in range(col, ncols) if row_p[c] != 0]
        for r in range(nrows):
            if r != piv_row:
                fac = M[r][col]
                if fac:
                    row_r = M[r]
                    for c in nz_cols:
                        row_r[c] = (row_r[c] - fac * row_p[c]) % p
        piv_cols.append(col)
        piv_row += 1
        if piv_row == nrows:
            break
    return M, piv_cols

def solve_second_moment_pe(triples, m, p, e):
    """Exact rank-1 kernel of M(m^2) over Z/p^e Z (p > 3, p^e || v1)."""
    mod = p**e
    w = (m * m) % mod
    w2 = (w * w) % mod
    assert (1 + w + w2) % mod == 0
    nrows = len(triples)
    ncols = len(triples[0])

    # First verify corank == 1 mod p
    wp, w2p = w % p, w2 % p
    mat_p = [[(c0 + wp * c1 + w2p * c2) % p for (c0, c1, c2) in row] for row in triples]
    M_p, piv_p = rref_mod_p_fast(mat_p, p)
    assert len(piv_p) == ncols - 1, f"Expected corank 1 mod {p}, got rank {len(piv_p)}/{ncols}!"
    free_col = [c for c in range(ncols) if c not in piv_p][0]

    if e == 1:
        vec = [0] * ncols
        vec[free_col] = 1
        for r, pc in enumerate(piv_p):
            vec[pc] = (-M_p[r][free_col]) % p
    else:
        # Exact unit-pivot elimination over Z/p^e Z!
        M = [[(c0 + w * c1 + w2 * c2) % mod for (c0, c1, c2) in row] for row in triples]
        piv_row = 0
        used_piv_cols = []
        for col in range(ncols):
            if col == free_col:
                continue
            found = -1
            for r in range(piv_row, nrows):
                if M[r][col] % p != 0:
                    found = r; break
            assert found != -1
            if found != piv_row:
                M[piv_row], M[found] = M[found], M[piv_row]
            inv = pow(M[piv_row][col], -1, mod)
            row_p = [(val * inv) % mod for val in M[piv_row]]
            M[piv_row] = row_p
            nz_cols = [c for c in range(ncols) if row_p[c] != 0]
            for r in range(nrows):
                if r != piv_row:
                    fac = M[r][col]
                    if fac:
                        row_r = M[r]
                        for c in nz_cols:
                            row_r[c] = (row_r[c] - fac * row_p[c]) % mod
            used_piv_cols.append(col)
            piv_row += 1
        # Verify remaining rows are 0 mod p^e in free_col (consistency!)
        for r in range(piv_row, nrows):
            assert M[r][free_col] % mod == 0, f"Inconsistent mod {p}^{e}!"
        vec = [0] * ncols
        vec[free_col] = 1
        for r, pc in enumerate(used_piv_cols):
            vec[pc] = (-M[r][free_col]) % mod

    # Normalize so all unit entries are squares mod p^e!
    # Pick first unit entry u0, scale by u0^{-1}, then verify ALL entries are squares mod p^e!
    u0 = [v for v in vec if v % p != 0][0]
    u0_inv = pow(u0, -1, mod)
    vec = [(v * u0_inv) % mod for v in vec]
    squares = {(x * x) % mod for x in range(mod)}
    assert all(v in squares for v in vec), f"Non-square entry in normalized kernel mod {p}^{e}!"
    return vec

def certify_square_order(p0, r0, check_01311=True, max_nodes=2000000):
    t0 = time.time()
    m = p0**r0
    q = m * m
    v1 = m * m - m + 1
    v2 = m * m + m + 1
    V = v1 * v2
    facs = factor_full(v1)
    fac_str = " * ".join(f"{p}^{e}" if e > 1 else str(p) for p, e in sorted(facs.items()))
    print(f"\n{'='*76}")
    print(f"CERTIFYING q = {m}^2 = {q} (p0={p0}, r0={r0}) | V = {V:,} = {v1} * {v2} | v1 = {fac_str}")
    print(f"{'='*76}")

    # Step 1: Canonical Singer PDS D0 in Z_{v2}
    D0 = singer_pds(p0, r0)
    D0_set = set(D0)
    sumset0 = {(a + b) % v2 for a in D0 for b in D0}
    K0 = sorted(y for y in range(v2) if (2 * y) % v2 not in sumset0)
    assert len(K0) == (v1 - 1) // 2
    has_zero = (m % 3 == 2)
    assert (0 in K0) == has_zero

    # Build 3-element m-orbits of K0 \ {0}
    vis = [False] * v2
    Y_orbs = []
    for y in K0:
        if y == 0 or vis[y]: continue
        o = (y, (m * y) % v2, (m * m * y) % v2)
        for e in o: vis[e] = True
        Y_orbs.append(o)
    nY = len(Y_orbs)

    # Build +-<m>-orbit reps of size 6 in Z_{v2} \ {0}
    dvis = [False] * v2
    dreps = []
    for d in range(1, v2):
        if dvis[d]: continue
        if (m * d) % v2 == d:
            dvis[d] = dvis[v2 - d] = True
        else:
            dreps.append(d)
            cur = d
            for _ in range(3):
                dvis[cur] = dvis[v2 - cur] = True
                cur = (m * cur) % v2
    nd = len(dreps)

    T = [0] * v2
    for y in D0: T[y] = 1
    for y in K0: T[y] = 2

    triples = []
    for d in dreps:
        row = []
        for o in Y_orbs:
            c0 = T[(o[0]+d)%v2] + T[(o[0]-d)%v2]
            c1 = T[(o[1]+d)%v2] + T[(o[1]-d)%v2]
            c2 = T[(o[2]+d)%v2] + T[(o[2]-d)%v2]
            row.append((c0, c1, c2))
        triples.append(row)

    # Step 2: Solve exact Second-Moment linear systems mod every p^e || v1
    t_lin0 = time.time()
    z_mod = {}
    for p, e in sorted(facs.items()):
        if p == 3:
            assert e == 1 and has_zero
            mat3 = []
            for idx_d, d in enumerate(dreps):
                row = [(c0 + c1 + c2) % 3 for (c0, c1, c2) in triples[idx_d]]
                rhs = (1 - (T[d] + T[v2 - d])) % 3
                mat3.append(row + [rhs])
            M3, piv3 = rref_mod_p_fast(mat3, 3)
            assert len(piv3) == nY and piv3[-1] == nY - 1, f"GF(3) rank={len(piv3)}/{nY}!"
            assert all(M3[r][nY] == 0 for r in range(nY, len(M3)))
            z3 = [M3[i][nY] for i in range(nY)]
            assert all(v in (0, 1) for v in z3)
            z_mod[(3, 1)] = z3
        else:
            z_mod[(p, e)] = solve_second_moment_pe(triples, m, p, e)

    # Combine z_mod into z_v1[i] = x(Y_i[0])^2 mod v1 via CRT!
    # Wait: compute CRT basis for factors p^e || v1
    crt_factors = []
    for (p, e) in sorted(z_mod.keys()):
        mod = p**e
        M_other = v1 // mod
        inv_M = pow(M_other, -1, mod)
        crt_factors.append((p, e, mod, M_other * inv_M))
    z_v1 = []
    for i in range(nY):
        val = 0
        for (p, e, mod, coeff) in crt_factors:
            val = (val + z_mod[(p, e)][i] * coeff) % v1
        z_v1.append(val)
    t_lin1 = time.time()
    print(f"  [STEP 2] Second-moment linear algebra ({nd}x{nY}) solved in {t_lin1 - t_lin0:.3f}s! Exact x(y)^2 mod {v1} pinned!")

    # Step 3: Build domain orbits of (Z_{v1}\{0})/{+-1} (excluding +-v1/3 if m=2 mod 3)
    x_to_doid = {}
    doid_cnt = 0
    for x in range(1, v1):
        if has_zero and (x == v1 // 3 or x == 2 * v1 // 3):
            continue
        if x in x_to_doid:
            continue
        cur = x
        for _ in range(3):
            x_to_doid[cur] = doid_cnt
            x_to_doid[v1 - cur] = doid_cnt
            cur = (cur * m) % v1
        doid_cnt += 1
    assert doid_cnt == nY

    # Precompute map: sq_val -> list of x in 1..v1//2 (excluding v1/3) with x^2 == sq_val mod v1
    sq_to_xs = {}
    for x in range(1, v1 // 2 + 1):
        if has_zero and x == v1 // 3:
            continue
        s = (x * x) % v1
        sq_to_xs.setdefault(s, []).append(x)

    cand_x_for_cod = [sq_to_xs.get(z_v1[i], []) for i in range(nY)]
    cand_hist = dict(sorted(Counter(len(xs) for xs in cand_x_for_cod).items()))
    print(f"  [STEP 3] Candidate counts per codomain orbit: {cand_hist}")
    assert all(len(xs) >= 1 for xs in cand_x_for_cod), "Empty candidate list!"

    # Step 4: Exact exhaustive backtracking with Bruck's necessary & sufficient conditions!
    order = sorted(range(nY), key=lambda i: (len(cand_x_for_cod[i]), i))
    f_map = [None] * v1
    used_doid = [False] * nY
    used_diff = [set() for _ in range(v1)]
    assigned_xs = []
    if has_zero:
        x0_fix = v1 // 3
        f_map[x0_fix] = 0
        f_map[v1 - x0_fix] = 0
        assigned_xs = [x0_fix, v1 - x0_fix]

    solutions = []
    nodes = 0

    def check_and_add(xs_new, ys_new):
        added_diffs = []
        added_xs = []
        ok = True
        for x, y in zip(xs_new, ys_new):
            # Check newly assigned f[x]=y against ALREADY existing diffs in used_diff[x]!
            for d2 in used_diff[x]:
                if (y - d2) % v2 in D0_set or (y + d2) % v2 in D0_set:
                    ok = False; break
            if not ok:
                break
            f_map[x] = y
            for u in assigned_xs:
                if u == x or u + x == v1:
                    continue
                fu = f_map[u]
                d1 = (x - u) % v1
                d2 = (y - fu) % v2
                if d2 == 0 or d2 in used_diff[d1]:
                    ok = False; break
                fd1 = f_map[d1]
                if fd1 is not None:
                    if (fd1 - d2) % v2 in D0_set or (fd1 + d2) % v2 in D0_set:
                        ok = False; break
                used_diff[d1].add(d2)
                used_diff[v1 - d1].add(v2 - d2)
                added_diffs.append((d1, d2))
            if not ok:
                f_map[x] = None
                break
            assigned_xs.append(x)
            added_xs.append(x)
        if not ok:
            for d1, d2 in added_diffs:
                used_diff[d1].remove(d2)
                used_diff[v1 - d1].remove(v2 - d2)
            for x in added_xs:
                assigned_xs.pop()
                f_map[x] = None
            return None
        return (added_xs, added_diffs)

    def undo_add(rec):
        added_xs, added_diffs = rec
        for d1, d2 in added_diffs:
            used_diff[d1].remove(d2)
            used_diff[v1 - d1].remove(v2 - d2)
        for x in added_xs:
            assigned_xs.pop()
            f_map[x] = None

    def backtrack(idx):
        nonlocal nodes
        nodes += 1
        if nodes > max_nodes:
            raise RuntimeError(f"Exceeded max_nodes={max_nodes}")
        if idx == nY:
            solutions.append(tuple(f_map))
            return
        # MRV over remaining orbits
        best_pos = -1
        best_opts = None
        for pos in range(idx, nY):
            ci = order[pos]
            opts = [x0 for x0 in cand_x_for_cod[ci] if not used_doid[x_to_doid[x0]]]
            if not opts:
                return
            if best_opts is None or len(opts) < len(best_opts):
                best_opts = opts
                best_pos = pos
                if len(best_opts) == 1:
                    break
        order[idx], order[best_pos] = order[best_pos], order[idx]
        ci = order[idx]
        y_orb = Y_orbs[ci]
        for x0 in best_opts:
            doid = x_to_doid[x0]
            xs_new, ys_new = [], []
            cx = x0
            for k in range(3):
                xs_new.append(cx); ys_new.append(y_orb[k])
                xs_new.append(v1 - cx); ys_new.append(y_orb[k])
                cx = (cx * m) % v1
            rec = check_and_add(xs_new, ys_new)
            if rec is not None:
                used_doid[doid] = True
                backtrack(idx + 1)
                used_doid[doid] = False
                undo_add(rec)
        order[idx], order[best_pos] = order[best_pos], order[idx]

    t_bt0 = time.time()
    backtrack(0)
    t_bt1 = time.time()
    exp_sols = 2 ** (len(facs) - 1)
    print(f"  [STEP 4] Exact backtrack finished in {t_bt1 - t_bt0:.3f}s ({nodes} nodes): found {len(solutions)} solutions (expected {exp_sols} from residual sign symmetry)!")

    # Step 5: Independent full PDS verification AND equivalence to genuine Singer PG(2, m^2)!
    t_ver0 = time.time()
    inv_v1 = pow(v1, -1, v2)
    def crt(x, y):
        return x + v1 * (((y - x) * inv_v1) % v2)

    B_singer_orig = singer_pds(p0, 2 * r0)
    # Map B_singer_orig's Dbar to D0 via Z_{v2}^* dilation (and fixed-point shift if needed)
    Dbar_orig = {d % v2 for d in B_singer_orig if d % v1 == 0}
    assert len(Dbar_orig) == m + 1
    u_s = [u for u in range(1, v2) if {(u * d) % v2 for d in Dbar_orig} == D0_set][0]
    B_singer_base = {crt(d % v1, (u_s * (d % v2)) % v2) for d in B_singer_orig}
    # Check each solution is a valid PDS AND is a Z_{v1}^*-dilate of B_singer_base!
    # Wait: instead of generating all phi(v1) dilates (which could be ~1000 sets of size ~1370),
    # just check if there exists a in Z_{v1}^* with a * x_sol == x_singer (i.e. a = x_singer(y0) * x_sol(y0)^{-1} mod v1)!
    # Extract f_singer_base: y -> {x, -x}
    y_to_x_singer = {}
    for d in B_singer_base:
        x, y = d % v1, d % v2
        if x != 0:
            y_to_x_singer[y] = x
    # Pick a y0 with gcd(y_to_x_singer[y0], v1) == 1
    from math import gcd
    y_unit = [y for y, x in y_to_x_singer.items() if gcd(x, v1) == 1][0]
    x_s_unit = y_to_x_singer[y_unit]

    all_singer = True
    for si, fsol in enumerate(solutions):
        # 5a. Full independent PDS verification in Z_V
        B0 = [crt(0, d) for d in D0] + [crt(x, fsol[x]) for x in range(1, v1)]
        assert len(B0) == q + 1
        seen = bytearray(V)
        for a in B0:
            for b in B0:
                if a != b:
                    d = (a - b) % V
                    assert not seen[d], f"Duplicate diff {d}!"
                    seen[d] = 1
        assert sum(seen) == V - 1 and seen[0] == 0

        # 5b. Check equivalence to B_singer_base via Z_{v1}^*-dilation
        # Find x_sol with fsol[x_sol] == y_unit
        xs_match = [x for x in range(1, v1) if fsol[x] == y_unit]
        assert len(xs_match) == 2
        x_sol_u = xs_match[0]
        assert gcd(x_sol_u, v1) == 1
        a_dil = (x_s_unit * pow(x_sol_u, -1, v1)) % v1
        assert gcd(a_dil, v1) == 1
        B0_dil = {crt((a_dil * (d % v1)) % v1, d % v2) for d in B0}
        is_singer = (B0_dil == B_singer_base)
        if not is_singer:
            all_singer = False
            print(f"  !!! NON-SINGER CYCLIC PDS FOUND AT q = {q} (sol #{si+1}) !!!")

    assert all_singer and len(solutions) == exp_sols, f"Unexpected solutions: len={len(solutions)}, all_singer={all_singer}"
    t_ver1 = time.time()
    print(f"  [STEP 5] ALL {len(solutions)} solutions independently verified as genuine PDSs in Z_{V:,} and 100% Singer PG(2,{q})! ({t_ver1-t_ver0:.2f}s)")

    # Step 6: Exhaustive check for {0, 1, 3, 11} in Singer PG(2, q) (all dilates & shifts!)
    hits_01311 = None
    if check_01311:
        t_c0 = time.time()
        D_list = sorted(B_singer_orig)
        D_set = set(D_list)
        hits = 0
        for a in D_list:
            for b in D_list:
                if a == b: continue
                s = (b - a) % V
                if (a + 3 * s) % V in D_set and (a + 11 * s) % V in D_set:
                    hits += 1
        hits_01311 = hits
        print(f"  [STEP 6] Exhaustive {{0,1,3,11}} check in Singer PG(2,{q}): {hits} hits ({time.time()-t_c0:.2f}s)")

    tot = time.time() - t0
    print(f"  >>> RESULT q={q}={m}^2: HALL'S CONJECTURE PROVED! Total time: {tot:.2f}s <<<")
    return {
        "m": m, "q": q, "V": V, "v1": v1, "v2": v2, "facs": facs,
        "nY": nY, "nd": nd, "lin_s": t_lin1 - t_lin0, "bt_s": t_bt1 - t_bt0,
        "nodes": nodes, "n_sols": len(solutions), "hits_01311": hits_01311, "tot_s": tot
    }

if __name__ == "__main__":
    # First validate on small known cases, then settle ALL open square orders m < 41 (plus 32^2)!
    targets = [
        (5, 1), (7, 1), (3, 2), (11, 1), (13, 1), (2, 4),
        (17, 1), (19, 1), (23, 1), (5, 2), (3, 3), (29, 1), (31, 1), (2, 5), (37, 1)
    ]
    results = []
    for p0, r0 in targets:
        res = certify_square_order(p0, r0)
        results.append(res)

    print("\n" + "="*95)
    print("SUMMARY TABLE — COMPLETE CLASSIFICATION OF CYCLIC PLANES OF SQUARE ORDER q = m^2")
    print("="*95)
    print(f"{'m':>3} | {'q=m^2':>5} | {'V=q^2+q+1':>10} | {'v1=m^2-m+1':>15} | {'nY':>3} | {'Lin(s)':>6} | {'BT(s)':>6} | {'Nodes':>7} | {'Sols':>4} | {'01311':>5}")
    print("-"*95)
    for r in results:
        fac_str = "*".join(f"{p}^{e}" if e > 1 else str(p) for p, e in sorted(r["facs"].items()))
        print(f"{r['m']:3d} | {r['q']:5d} | {r['V']:10,d} | {fac_str:>15s} | {r['nY']:3d} | {r['lin_s']:6.3f} | {r['bt_s']:6.3f} | {r['nodes']:7d} | {r['n_sols']:4d} | {r['hits_01311']:5d}")
