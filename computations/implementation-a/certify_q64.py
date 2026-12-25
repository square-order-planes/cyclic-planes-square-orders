#!/usr/bin/env python3
"""
certify_q64.py — Exact second-moment certification of q = 8^2 = 64 (m = 8 = 2^3, V = 4161 = 57 * 73),
handling arbitrary GF(3) corank c >= 0 exhaustively (at m = 8, M_3 has rank 8/9, corank 1).

Also inspects:
  1. All 3 affine solutions z3 = z3_base + t * ker3 (mod 3), t in {0, 1, 2}, and which lie in {0, 1}^9.
  2. Whether the GF(3) kernel vector ker3 is invariant under the prime multiplier p0 = 2.
  3. Exhaustive backtracking over EVERY valid z3 in {0, 1}^9 using ONLY m = 8 invariance,
     plus independent PDS verification and equivalence check against Singer PG(2, 64).
"""
import os
import sys
import time
from collections import Counter
from itertools import product
from math import gcd

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from rank_survey import singer_pds, factor_full
from certify_squares import rref_mod_p_fast, solve_second_moment_pe


def solve_gf3_affine(mat3, nY):
    """Return (rank, base_sol, kernel_basis) for augmented GF(3) matrix [A | b] (width nY + 1)."""
    M, piv_cols = rref_mod_p_fast(mat3, 3)
    # Check consistency: no pivot in the augmented column nY
    assert nY not in piv_cols, "Inconsistent GF(3) system!"
    free_cols = [c for c in range(nY) if c not in piv_cols]
    base = [0] * nY
    for r, pc in enumerate(piv_cols):
        base[pc] = M[r][nY] % 3
    basis = []
    for fc in free_cols:
        v = [0] * nY
        v[fc] = 1
        for r, pc in enumerate(piv_cols):
            v[pc] = (-M[r][fc]) % 3
        basis.append(v)
    return len(piv_cols), base, basis


def certify_with_general_gf3(p0, r0):
    t0 = time.time()
    m = p0 ** r0
    q = m * m
    v1 = m * m - m + 1
    v2 = m * m + m + 1
    V = v1 * v2
    facs = factor_full(v1)
    fac_str = " * ".join(f"{p}^{e}" if e > 1 else str(p) for p, e in sorted(facs.items()))
    print(f"\n{'='*78}")
    print(f"CERTIFYING q = {m}^2 = {q} (p0={p0}, r0={r0}) | V = {V:,} = {v1} * {v2} | v1 = {fac_str}")
    print(f"{'='*78}")

    # Step 1: Canonical p0-fixed Singer PDS D0 in Z_{v2}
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
    y_to_oid = {}
    for y in K0:
        if y == 0 or vis[y]:
            continue
        o = (y, (m * y) % v2, (m * m * y) % v2)
        oid = len(Y_orbs)
        for el in o:
            vis[el] = True
            y_to_oid[el] = oid
        Y_orbs.append(o)
    nY = len(Y_orbs)

    # Build size-6 +-<m>-orbit reps in Z_{v2} \ {0}
    dvis = [False] * v2
    dreps = []
    for d in range(1, v2):
        if dvis[d]:
            continue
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
    for y in D0:
        T[y] = 1
    for y in K0:
        T[y] = 2

    triples = []
    for d in dreps:
        row = []
        for o in Y_orbs:
            c0 = T[(o[0] + d) % v2] + T[(o[0] - d) % v2]
            c1 = T[(o[1] + d) % v2] + T[(o[1] - d) % v2]
            c2 = T[(o[2] + d) % v2] + T[(o[2] - d) % v2]
            row.append((c0, c1, c2))
        triples.append(row)

    # Step 2: Solve second-moment systems mod every p^e || v1
    t_lin0 = time.time()
    z_mod_gt3 = {}
    z3_candidates = None
    for p, e in sorted(facs.items()):
        if p == 3:
            assert e == 1 and has_zero
            mat3 = []
            for idx_d, d in enumerate(dreps):
                row = [(c0 + c1 + c2) % 3 for (c0, c1, c2) in triples[idx_d]]
                rhs = (1 - (T[d] + T[v2 - d])) % 3
                mat3.append(row + [rhs])
            rk3, base3, ker3 = solve_gf3_affine(mat3, nY)
            corank3 = nY - rk3
            print(f"  [GF(3) analysis] rank={rk3}/{nY}, corank={corank3}, total affine solutions=3^{corank3}={3**corank3}")
            for bi, kv in enumerate(ker3):
                print(f"    kernel basis vector #{bi}: {kv}")
            # Enumerate ALL 3^corank3 affine solutions and check:
            # (a) entries in {0, 1} (necessary since x^2 mod 3 in {0, 1}),
            # (b) count of zeros == ((v1//3 - 1)//2)//3 (necessary since multiples of 3 in Z_{v1}\{0,+-v1/3}),
            # (c) p0-invariance (informational only; NOT used to filter!).
            exp_z3_zeros = ((v1 // 3 - 1) // 2) // 3
            p0_perm = [y_to_oid[(p0 * Y_orbs[i][0]) % v2] for i in range(nY)]
            z3_candidates = []
            for coeffs in product(range(3), repeat=corank3):
                z3 = base3[:]
                for c, kv in zip(coeffs, ker3):
                    if c:
                        for i in range(nY):
                            z3[i] = (z3[i] + c * kv[i]) % 3
                in_01 = all(v in (0, 1) for v in z3)
                n_zeros = z3.count(0)
                p0_inv = all(z3[p0_perm[i]] == z3[i] for i in range(nY))
                print(f"    affine t={coeffs}: z3={z3} | in_{{0,1}}={in_01} | zeros={n_zeros}(exp {exp_z3_zeros}) | p0-inv={p0_inv}")
                if in_01:
                    z3_candidates.append((coeffs, z3))
            print(f"  [GF(3) filter] Keeping ALL {len(z3_candidates)} affine solution(s) in {{0,1}}^{nY} (zero count & p0-invariance NOT needed to filter).")
        else:
            z_mod_gt3[(p, e)] = solve_second_moment_pe(triples, m, p, e)

    t_lin1 = time.time()

    # Build domain orbits of (Z_{v1}\{0})/{+-1} excluding +-v1/3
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

    sq_to_xs = {}
    for x in range(1, v1 // 2 + 1):
        if has_zero and x == v1 // 3:
            continue
        s = (x * x) % v1
        sq_to_xs.setdefault(s, []).append(x)

    # CRT coefficients
    crt_factors = []
    for (p, e) in sorted(facs.items()):
        mod = p ** e
        M_other = v1 // mod
        inv_M = pow(M_other, -1, mod)
        crt_factors.append((p, e, mod, M_other * inv_M))

    if z3_candidates is None:
        z3_candidates = [((), None)]

    # Step 3 & 4: Run exact backtracking for EVERY surviving z3 candidate!
    t_bt0 = time.time()
    all_solutions = []
    total_nodes = 0

    for coeffs, z3 in z3_candidates:
        z_mod = dict(z_mod_gt3)
        if z3 is not None:
            z_mod[(3, 1)] = z3
        z_v1 = []
        for i in range(nY):
            val = 0
            for (p, e, mod, coeff) in crt_factors:
                val = (val + z_mod[(p, e)][i] * coeff) % v1
            z_v1.append(val)

        cand_x_for_cod = [sq_to_xs.get(z_v1[i], []) for i in range(nY)]
        cand_hist = dict(sorted(Counter(len(xs) for xs in cand_x_for_cod).items()))
        if any(len(xs) == 0 for xs in cand_x_for_cod):
            print(f"  [Branch t={coeffs}] Candidate counts: {cand_hist} -> impossible (0 candidates for some orbit)!")
            continue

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

        branch_sols = []
        branch_nodes = 0

        def check_and_add(xs_new, ys_new):
            added_diffs = []
            added_xs = []
            ok = True
            for x, y in zip(xs_new, ys_new):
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
            nonlocal branch_nodes
            branch_nodes += 1
            if idx == nY:
                branch_sols.append(tuple(f_map))
                return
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

        backtrack(0)
        total_nodes += branch_nodes
        print(f"  [Branch t={coeffs}] Candidate counts: {cand_hist} | Backtrack: {branch_nodes} nodes -> {len(branch_sols)} solutions")
        all_solutions.extend(branch_sols)

    t_bt1 = time.time()

    # Step 5: Independent full PDS verification AND Singer equivalence check!
    inv_v1 = pow(v1, -1, v2)
    def crt(x, y):
        return x + v1 * (((y - x) * inv_v1) % v2)

    B_singer_orig = singer_pds(p0, 2 * r0)
    Dbar_orig = {d % v2 for d in B_singer_orig if d % v1 == 0}
    assert len(Dbar_orig) == m + 1
    u_s = [u for u in range(1, v2) if {(u * d) % v2 for d in Dbar_orig} == D0_set][0]
    B_singer_base = {crt(d % v1, (u_s * (d % v2)) % v2) for d in B_singer_orig}
    y_to_x_singer = {d % v2: d % v1 for d in B_singer_base if d % v1 != 0}
    y_unit = [y for y, x in y_to_x_singer.items() if gcd(x, v1) == 1][0]
    x_s_unit = y_to_x_singer[y_unit]

    all_singer = True
    for si, fsol in enumerate(all_solutions):
        B0 = [crt(0, d) for d in D0] + [crt(x, fsol[x]) for x in range(1, v1)]
        assert len(B0) == q + 1
        seen = bytearray(V)
        for a in B0:
            for b in B0:
                if a != b:
                    d = (a - b) % V
                    assert not seen[d]
                    seen[d] = 1
        assert sum(seen) == V - 1 and seen[0] == 0

        xs_match = [x for x in range(1, v1) if fsol[x] == y_unit]
        assert len(xs_match) == 2
        x_sol_u = xs_match[0]
        a_dil = (x_s_unit * pow(x_sol_u, -1, v1)) % v1
        B0_dil = {crt((a_dil * (d % v1)) % v1, d % v2) for d in B0}
        if B0_dil != B_singer_base:
            all_singer = False
            print(f"  !!! NON-SINGER PDS FOUND AT q={q} (sol #{si+1}) !!!")

    exp_sols = 2 ** (len(facs) - 1)
    assert all_singer and len(all_solutions) == exp_sols, f"Mismatch: got {len(all_solutions)}, exp {exp_sols}, all_singer={all_singer}"
    print(f"  [STEP 5] ALL {len(all_solutions)} solution(s) independently verified as genuine PDSs in Z_{V:,} and 100% Singer PG(2,{q})!")
    print(f"  >>> RESULT q={q}={m}^2: UNIQUENESS CERTIFIED (Lin={t_lin1-t_lin0:.4f}s, BT={t_bt1-t_bt0:.4f}s, Nodes={total_nodes}, Sols={len(all_solutions)}, Total={time.time()-t0:.4f}s) <<<")


if __name__ == "__main__":
    # Primary target: q = 64 (m = 8 = 2^3)
    # Plus quick validation on q = 49 (m = 7) and q = 81 (m = 9)
    for p0, r0 in [(2, 3), (7, 1), (3, 2)]:
        certify_with_general_gf3(p0, r0)
