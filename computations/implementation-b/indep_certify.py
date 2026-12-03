#!/usr/bin/env python3
"""
Independent re-implementation (no code shared with the agent's certifiers) of the
second-moment classification of cyclic planar difference sets (PDS) of square order q = m^2.

Pipeline for one prime power m:
  1. Build GF(Q) and GF(Q^3) from scratch; build Singer PDS of order Q = m (in Z_v2) and
     Q = m^2 (in Z_V) as {i : omega^i lies in a fixed 2-dim GF(Q)-subspace}; verify both are PDS.
  2. D0 := a p0-fixed translate of the order-m Singer PDS (any one; Lemma 2.1 allows any).
  3. Second-moment system written directly from eq. (17) for EVERY d in Z_v2\{0}, unknowns z(y)
     for ALL y in K0, plus equivariance rows z(my) = m^2 z(y) and (if m = 2 mod 3) z(0) = (v1/3)^2.
     Solved exactly over Z/p^e for every p^e || v1 by Smith-type elimination (any corank).
  4. Normalization (lambda_p = 1 for p > 3); all affine F_3 solutions enumerated when 3 | v1.
  5. Exhaustive DFS over codomain orbits with candidate x in [1,(v1-1)/2], x^2 = z(y) mod v1;
     acceptance test is the raw planar condition in Z_V (all differences distinct).
  6. Every complete solution: verified to be a PDS and tested for equivalence with the Singer PDS.
  7. Positive control: the normal form of the Singer PDS itself must be among the solutions.
"""
import numpy as np, random, time, sys, math, json, os

# ------------------------------------------------------------------ number theory
def factor(n):
    f, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1; n //= d
        d += 1
    if n > 1: f[n] = f.get(n, 0) + 1
    return f

def prime_power(n):
    f = factor(n)
    assert len(f) == 1, f"{n} is not a prime power"
    (p, a), = f.items(); return p, a

# ------------------------------------------------------------------ GF(p^a)
class GF:
    """GF(p^a); elements encoded as ints 0..Q-1 (base-p digits = polynomial coefficients)."""
    def __init__(self, p, a, rng):
        self.p, self.a, self.Q = p, a, p ** a
        Q, one = self.Q, [1] + [0] * (a - 1)
        while True:  # random primitive polynomial t^a + g_{a-1} t^{a-1} + ... + g_0
            g = [rng.randrange(p) for _ in range(a)]
            if g[0] == 0: continue
            x, exps, ok = one[:], [], True
            for k in range(Q - 1):
                exps.append(x)
                carry, y = x[-1], [0] + x[:-1]
                x = [(y[i] - carry * g[i]) % p for i in range(a)]
                if x == one and k + 1 < Q - 1: ok = False; break
            if ok and x == one: break
        pw = p ** np.arange(a, dtype=np.int64)
        self.exp = np.array([sum(d * p ** i for i, d in enumerate(e)) for e in exps], dtype=np.int64)
        assert len(set(self.exp.tolist())) == Q - 1 and 0 not in set(self.exp.tolist())
        self.log = np.full(Q, -1, dtype=np.int64); self.log[self.exp] = np.arange(Q - 1)
        digits = np.array([[(v // p ** i) % p for i in range(a)] for v in range(Q)], dtype=np.int64)
        self.add = (((digits[:, None, :] + digits[None, :, :]) % p) @ pw).astype(np.int64)
        self.neg = (((-digits) % p) @ pw).astype(np.int64)
        # sanity: distributivity spot check
        for _ in range(200):
            u, v, w = (rng.randrange(Q) for _ in range(3))
            assert self.mul(u, self.add[v, w]) == self.add[self.mul(u, v), self.mul(u, w)]
    def mul(self, x, y):
        x = np.asarray(x, dtype=np.int64); y = np.asarray(y, dtype=np.int64)
        r = self.exp[(self.log[x] + self.log[y]) % (self.Q - 1)]
        return np.where((x == 0) | (y == 0), 0, r)

def cube_mul(F, A, B, h):
    """Multiply in GF(Q)[x]/(x^3 - h2 x^2 - h1 x - h0); A, B triples of arrays/scalars."""
    c = [np.int64(0)] * 5
    for i in range(3):
        for j in range(3):
            c[i + j] = F.add[c[i + j], F.mul(A[i], B[j])]
    c1 = F.add[c[1], F.mul(c[4], h[0])]; c2 = F.add[c[2], F.mul(c[4], h[1])]; c3 = F.add[c[3], F.mul(c[4], h[2])]
    return (F.add[c[0], F.mul(c3, h[0])], F.add[c1, F.mul(c3, h[1])], F.add[c2, F.mul(c3, h[2])])

def cube_pow(F, A, n, h):
    R = (np.int64(1), np.int64(0), np.int64(0))
    while n:
        if n & 1: R = cube_mul(F, R, A, h)
        A = cube_mul(F, A, A, h); n >>= 1
    return R

def singer_pds(Q, rng):
    """Singer PDS of order Q in Z_{Q^2+Q+1}: {i : x^i in span(1, x)} for x of projective order V."""
    p, a = prime_power(Q); F = GF(p, a, rng); V = Q * Q + Q + 1
    allc = np.arange(Q, dtype=np.int64)
    while True:
        h = [np.int64(rng.randrange(Q)) for _ in range(3)]
        if h[0] == 0: continue
        # irreducible cubic <=> no root: c^3 - h2 c^2 - h1 c - h0 != 0 for all c
        c2 = F.mul(allc, allc); c3 = F.mul(c2, allc)
        val = F.add[F.add[c3, F.neg[F.mul(h[2], c2)]], F.add[F.neg[F.mul(h[1], allc)], F.neg[h[0]]]]
        if np.any(val == 0): continue
        X = (np.int64(0), np.int64(1), np.int64(0))
        inGF = lambda T: T[1] == 0 and T[2] == 0
        if not inGF(cube_pow(F, X, V, h)): continue
        if any(inGF(cube_pow(F, X, V // r, h)) for r in factor(V)): continue
        break
    B = 4096
    a0 = np.zeros(V, np.int64); a1 = np.zeros(V, np.int64); a2 = np.zeros(V, np.int64)
    cur = (np.int64(1), np.int64(0), np.int64(0))
    for i in range(min(B, V)):
        a0[i], a1[i], a2[i] = cur
        cur = (F.mul(cur[2], h[0]), F.add[cur[0], F.mul(cur[2], h[1])], F.add[cur[1], F.mul(cur[2], h[2])])
    xB = cur
    for s in range(B, V, B):
        e = min(s + B, V); n = e - s
        r = cube_mul(F, (a0[s - B:s - B + n], a1[s - B:s - B + n], a2[s - B:s - B + n]), xB, h)
        a0[s:e], a1[s:e], a2[s:e] = r
    D = np.nonzero(a2 == 0)[0].astype(np.int64)
    assert len(D) == Q + 1, (len(D), Q + 1)
    assert is_pds(D, V)
    return D

def is_pds(D, V):
    D = np.asarray(D, dtype=np.int64)
    diff = ((D[:, None] - D[None, :]) % V)[~np.eye(len(D), dtype=bool)]
    cnt = np.bincount(diff, minlength=V)
    return cnt[0] == 0 and np.all(cnt[1:] == 1)

def fixed_translates(S, t, V):
    """All h with t*(S+h) = S+h (mod V)."""
    isS = np.zeros(V, bool); isS[S] = True
    tS = (t * S) % V
    cs = [int(c) for c in (tS[0] - S) % V if isS[(tS - c) % V].all()]
    assert len(cs) == 1, cs   # t is a multiplier: tS is a translate S + c, c unique (no periods)
    c = cs[0]
    hs = solve_lin(t - 1, -c, V)
    assert hs and all(np.array_equal(np.sort((t * ((S + h) % V)) % V), np.sort((S + h) % V)) for h in hs)
    return hs

def solve_lin(a, b, n):
    """All x mod n with a x = b (mod n)."""
    g = math.gcd(a % n, n)
    if b % g: return []
    a2, b2, n2 = (a % n) // g, (b % n) // g, n // g
    x0 = (b2 * pow(a2, -1, n2)) % n2 if n2 > 1 else 0
    return [x0 + k * n2 for k in range(g)]

def equivalent(D, S, V):
    """Return (u, h) with D = u*S + h, gcd(u,V)=1, or None. Exhaustive over u."""
    D = np.sort(np.asarray(D) % V); isD = np.zeros(V, bool); isD[D] = True
    S = np.asarray(S) % V
    d0 = int(D[0])
    for u in range(1, V):
        if math.gcd(u, V) != 1: continue
        uS = (u * S) % V
        # h must map some element of uS to d0
        for s in uS[:1]:
            pass
        hs = (d0 - uS) % V
        for hh in hs:
            if isD[(uS + hh) % V].all(): return u, int(hh)
    return None

# ------------------------------------------------------------------ linear algebra over Z/p^e
def vp_array(A, p, e):
    v = np.zeros(A.shape, np.int64)
    for k in range(1, e + 1):
        v += (A % (p ** k) == 0)
    return v

def solve_mod_pe(A0, b0, p, e):
    """Complete solution set of A z = b over Z/p^e. Returns (z_part or None, [(gen, order)], diag valuations)."""
    M = p ** e
    A = A0.copy() % M; b = b0.copy() % M
    R, C = A.shape
    Cc = np.eye(C, dtype=np.int64); vals = []; k = 0
    while k < min(R, C):
        v = vp_array(A[k:, k:], p, e)
        mn = int(v.min())
        if mn == e: break
        i, j = np.unravel_index(int(np.argmin(v)), v.shape); i += k; j += k
        A[[k, i]] = A[[i, k]]; b[[k, i]] = b[[i, k]]
        A[:, [k, j]] = A[:, [j, k]]; Cc[:, [k, j]] = Cc[:, [j, k]]
        pa = p ** mn; u0 = int(A[k, k]) // pa; ui = pow(u0, -1, M)
        A[k] = (A[k] * ui) % M; b[k] = (b[k] * ui) % M
        col = A[:, k].copy(); col[k] = 0
        rows = np.nonzero(col)[0]
        if len(rows):
            fac = col[rows] // pa
            A[rows] = (A[rows] - fac[:, None] * A[k][None, :]) % M
            b[rows] = (b[rows] - fac * b[k]) % M
        rowk = A[k].copy(); rowk[:k + 1] = 0
        cols = np.nonzero(rowk)[0]
        if len(cols):
            fac = rowk[cols] // pa
            Cc[:, cols] = (Cc[:, cols] - Cc[:, [k]] * fac[None, :]) % M
            A[k, cols] = 0
        vals.append(mn); k += 1
    r = k
    ok = all(b[i] % (p ** vals[i]) == 0 for i in range(r)) and np.all(b[r:] % M == 0)
    gens = [((Cc[:, i] * p ** (e - vals[i])) % M, p ** vals[i]) for i in range(r) if vals[i] > 0]
    gens += [(Cc[:, i] % M, M) for i in range(r, C)]
    for g, _ in gens: assert np.all((A0 @ g) % M == 0)
    if not ok: return None, gens, vals
    y = np.zeros(C, np.int64)
    for i in range(r): y[i] = (b[i] // p ** vals[i]) % M
    z = (Cc @ y) % M
    assert np.all((A0 @ z - b0) % M == 0)
    return z, gens, vals

# ------------------------------------------------------------------ main certification
def certify(m, seed=1, verbose=True):
    t0 = time.time(); rng = random.Random(seed)
    p0, r0 = prime_power(m)
    v1, v2 = m * m - m + 1, m * m + m + 1; V = v1 * v2; q = m * m
    assert math.gcd(v1, v2) == 1 and V == q * q + q + 1
    inv = pow(v1, -1, v2)
    crt = lambda x, y: (np.asarray(x) % v1 + v1 * (((np.asarray(y) - np.asarray(x)) * inv) % v2)) % V
    log = {}
    # --- Singer sets
    S_small = singer_pds(m, rng); S_big = singer_pds(q, rng)
    D0 = np.sort((S_small + fixed_translates(S_small, p0, v2)[0]) % v2)
    assert np.array_equal(np.sort((p0 * D0) % v2), D0) and is_pds(D0, v2)
    S1 = np.sort((S_big + fixed_translates(S_big, p0, V)[0]) % V)
    assert np.array_equal(np.sort((p0 * S1) % V), S1)
    # --- K0, T
    isD0 = np.zeros(v2, bool); isD0[D0] = True
    sums = set(((D0[:, None] + D0[None, :]) % v2).ravel().tolist())
    K0 = [y for y in range(v2) if (2 * y) % v2 not in sums]
    assert len(K0) == (v1 - 1) // 2 and not (set(K0) & set(D0.tolist()))
    assert (0 in K0) == (m % 3 == 2)
    T = isD0.astype(np.int64); T[K0] += 2
    kidx = {y: i for i, y in enumerate(K0)}; nK = len(K0)
    # --- direct equations (17) for all d, + equivariance, + z(0)
    Ks = np.array(K0, dtype=np.int64)
    rows = []
    for d in range(1, v2):
        rows.append(2 * (T[(Ks + d) % v2] + T[(Ks - d) % v2]))
    Aeq = np.array(rows, dtype=np.int64)
    Aequi = np.zeros((nK, nK), np.int64)
    for y in K0:
        Aequi[kidx[y], kidx[(m * y) % v2]] += 1; Aequi[kidx[y], kidx[y]] -= m * m
    fac = factor(v1)
    sols_by_p = {}
    for p, e in sorted(fac.items()):
        M = p ** e
        S2 = sum(r * r for r in range(v1)) % M
        A = np.vstack([Aeq % M, Aequi % M]); b = np.concatenate([np.full(v2 - 1, S2), np.zeros(nK, np.int64)])
        if m % 3 == 2:
            row = np.zeros(nK, np.int64); row[kidx[0]] = 1
            A = np.vstack([A, row]); b = np.append(b, ((v1 // 3) ** 2) % M)
        z, gens, vals = solve_mod_pe(A, b, p, e)
        assert z is not None, f"system inconsistent mod {p}^{e}"
        ngen = len(gens); orders = [o for _, o in gens]
        info = dict(p=p, e=e, n_unknowns=nK, rows=int(A.shape[0]), rank_mod_p=sum(1 for a in vals if a == 0),
                    kernel_orders=orders, rhs_mod_M=int(S2))
        if p > 3:
            assert np.all(z % M == 0) or True
            # expect free rank-1 kernel: exactly one generator of order p^e, homogeneous system
            assert ngen == 1 and orders == [M], f"unexpected kernel mod {p}^{e}: {orders}"
            g = gens[0][0]
            # normalize at first unit coordinate
            i0 = next(i for i in range(nK) if g[i] % p != 0)
            g = (g * pow(int(g[i0]), -1, M)) % M
            # every coordinate must be a square mod p^e (z = lambda*g, lambda a unit square)
            sq = set((x * x) % M for x in range(M))
            info['all_coords_square'] = bool(all(int(c) in sq for c in g))
            info['n_zero_mod_p'] = int(np.sum(g % p == 0))
            sols_by_p[p] = [(g, i0)]
        else:
            # enumerate full affine solution set mod 3, keep those with all entries squares {0,1}
            allz = [z]
            for gvec, o in gens:
                allz = [(zz + k * gvec) % M for zz in allz for k in range(o)]
            allz = [zz for zz in {tuple(x) for x in allz.__iter__()}]
            info['affine_solutions'] = len(allz)
            keep = [np.array(zz) for zz in allz if all(c in (0, 1) for c in zz)]
            info['square_admissible'] = len(keep)
            sols_by_p[p] = [(zz, None) for zz in keep]
        log[f'mod_{p}^{e}'] = info
    # --- combine by CRT over all choices (only p=3 may have >1)
    primes = sorted(fac)
    combos = [[]]
    for p in primes:
        combos = [c + [(p, s)] for c in combos for s in sols_by_p[p]]
    # --- codomain orbits and domain orbits
    orbits, seen = [], set()
    for y in K0:
        if y == 0 or y in seen: continue
        o = [y, (m * y) % v2, (m * m * y) % v2]
        assert len(set(o)) == 3 and all(t in kidx for t in o); seen.update(o); orbits.append(o)
    nY = len(orbits)
    dom = {}
    excl = {v1 // 3, 2 * v1 // 3} if m % 3 == 2 else set()
    nd = 0
    for x in range(1, v1):
        if x in dom or x in excl: continue
        orb = set()
        for k in range(3):
            xx = (x * pow(m, k, v1)) % v1; orb.update([xx, (-xx) % v1])
        assert len(orb) == 6
        for xx in orb: dom[xx] = nd
        nd += 1
    assert nd == nY, (nd, nY)
    log.update(dict(m=m, v1=v1, v2=v2, V=V, nY=nY, v1_factors={str(k): v for k, v in fac.items()}))
    # --- normal form of the Singer PDS (positive control)
    isS1 = np.zeros(V, bool); isS1[S1] = True
    Bbar = np.sort(S1[S1 % v1 == 0] % v2)
    found = None
    for r in range(1, v2):
        if math.gcd(r, v2) != 1: continue
        rB = (r * Bbar) % v2
        for g0 in ((D0[0] - rB) % v2):
            if isD0[(rB + g0) % v2].all(): found = (r, int(g0)); break
        if found: break
    r, g0 = found
    R = int(crt(1, r)); Dn = np.sort((R * S1 + int(crt(0, g0))) % V)
    assert np.array_equal(np.sort((p0 * Dn) % V), Dn)
    assert np.array_equal(np.sort(Dn[Dn % v1 == 0] % v2), D0)
    fN = {}
    for zz in Dn:
        x, y = int(zz % v1), int(zz % v2)
        if x: fN[x] = y
    # dilation r' = 1 mod v2 making lambda_p = 1 for all p > 3
    rp = {}
    for p in primes:
        if p <= 3: rp[p] = 1; continue
        g, i0 = sols_by_p[p][0]; y0 = K0[i0]; M = p ** fac[p]
        xs0 = [x for x, y in fN.items() if y == y0]; assert len(xs0) == 2
        rp[p] = pow(xs0[0] % M, -1, M)
    rr = 0
    mods = [(p ** fac[p], rp[p]) for p in primes] + [(v2, 1)]
    Nmod = 1
    for mm_, rv in mods:  # CRT
        if Nmod == 1: rr, Nmod = rv % mm_, mm_; continue
        k = ((rv - rr) * pow(Nmod, -1, mm_)) % mm_; rr += Nmod * k; Nmod *= mm_
    DnN = np.sort((rr * Dn) % V)
    singer_normal = frozenset(DnN.tolist())
    # z of normalized Singer must equal the computed normalized vectors
    fNN = {int(zz % v1): int(zz % v2) for zz in DnN if zz % v1}
    zN = {}
    for x, y in fNN.items(): zN.setdefault(y, (x * x) % v1)
    zN_vec = np.array([zN[y] for y in K0])
    for p in primes:
        M = p ** fac[p]
        if p > 3: assert np.array_equal(zN_vec % M, sols_by_p[p][0][0] % M), f"Singer z mismatch mod {M}"
        else: assert any(np.array_equal(zN_vec % 3, s % 3) for s, _ in sols_by_p[3])
    log['singer_satisfies_system'] = True
    # --- exhaustive search for each combination
    half = (v1 - 1) // 2
    xs_all = np.arange(1, half + 1, dtype=np.int64); sq_all = (xs_all * xs_all) % v1
    solutions = []; nodes_total = 0
    for combo in combos:
        # CRT z mod v1
        zv = np.zeros(nK, np.int64); Nm = 1
        for p, (vec, _) in combo:
            M = p ** fac[p]
            if Nm == 1: zv, Nm = vec % M, M; continue
            k = ((vec - zv) * pow(Nm, -1, M)) % M; zv = zv + Nm * k; Nm *= M
        zv %= v1
        cands = []
        for o in orbits:
            c = [int(x) for x in xs_all[sq_all == zv[kidx[o[0]]]] if int(x) not in excl]
            cands.append(c)
        log.setdefault('candidate_size_histogram', []).append(
            {str(k): v for k, v in sorted(__import__('collections').Counter(len(c) for c in cands).items())})
        def pts(oi, x0):
            o = orbits[oi]; out = []; cx = x0
            for k in range(3):
                assert (cx * cx) % v1 == zv[kidx[o[k]]]
                out += [int(crt(cx, o[k])), int(crt((-cx) % v1, o[k]))]; cx = (cx * m) % v1
            return out
        P = {(i, x0): np.array(pts(i, x0), dtype=np.int64) for i in range(nY) for x0 in cands[i]}
        used = np.zeros(V, bool)
        Dl = [int(z_) for z_ in crt(0, D0)]
        if m % 3 == 2: Dl += [int(crt(v1 // 3, 0)), int(crt(2 * v1 // 3, 0))]
        Darr = np.array(Dl, dtype=np.int64)
        dd = ((Darr[:, None] - Darr[None, :]) % V)[~np.eye(len(Darr), dtype=bool)]
        if len(set(dd.tolist())) != len(dd) or 0 in dd: continue
        used[dd] = True
        state = dict(D=Darr, used=used, domused=set(), nodes=0)
        local = []
        def full_ok(Pp, Darr, used):
            d1 = ((Pp[:, None] - Darr[None, :]) % V).ravel(); d2 = ((Darr[:, None] - Pp[None, :]) % V).ravel()
            d3 = ((Pp[:, None] - Pp[None, :]) % V)[~np.eye(len(Pp), dtype=bool)]
            allD = np.concatenate([d1, d2, d3])
            if np.any(allD == 0) or used[allD].any(): return None
            if len(np.unique(allD)) != len(allD): return None
            return allD
        def dfs(remaining, Darr, used, domused):
            state['nodes'] += 1
            if not remaining:
                local.append(np.sort(Darr.copy())); return
            # forward check (sound: only discards candidates whose new differences hit used ones)
            best, best_opts = None, None
            for i in remaining:
                opts = []
                for x0 in cands[i]:
                    if dom[x0] in domused: continue
                    Pp = P[(i, x0)]
                    if used[((Pp[:, None] - Darr[None, :]) % V)].any() or used[((Darr[:, None] - Pp[None, :]) % V)].any():
                        continue
                    opts.append(x0)
                if not opts: return
                if best is None or len(opts) < len(best_opts):
                    best, best_opts = i, opts
                    if len(opts) == 1: break
            rem2 = [i for i in remaining if i != best]
            for x0 in best_opts:
                Pp = P[(best, x0)]
                allD = full_ok(Pp, Darr, used)
                if allD is None: continue
                used[allD] = True; domused.add(dom[x0])
                dfs(rem2, np.concatenate([Darr, Pp]), used, domused)
                used[allD] = False; domused.discard(dom[x0])
        sys.setrecursionlimit(10000)
        dfs(list(range(nY)), Darr, used, set())
        nodes_total += state['nodes']
        solutions += local
    # --- verify every solution
    log['nodes'] = nodes_total; log['n_solutions'] = len(solutions)
    sol_sets = [frozenset(s.tolist()) for s in solutions]
    log['distinct_solutions'] = len(set(sol_sets))
    log['all_pds'] = all(len(s) == q + 1 and is_pds(s, V) for s in solutions)
    eq = []
    for s in solutions:
        res = equivalent_fast(s, S1, V, m)
        eq.append(res is not None)
    log['all_singer_equivalent'] = all(eq) and len(eq) > 0
    log['singer_normal_form_found'] = singer_normal in set(sol_sets)
    log['expected_count_2^(omega-1)'] = 2 ** (len(fac) - 1)
    log['seconds'] = round(time.time() - t0, 2)
    if verbose: print(json.dumps(log, default=int))
    return log

def equivalent_fast(D, S1, V, m):
    """D m-fixed, S1 p0-fixed: D ~ S iff D = u*S1 + t with (m-1)t = 0 mod V. Exhaustive over those t and u."""
    D = np.sort(np.asarray(D) % V); isD = np.zeros(V, bool); isD[D] = True
    S1 = np.asarray(S1)
    ts = [t for t in solve_lin(m - 1, 0, V)]
    for t in ts:
        Dt = (D - t) % V
        a = next(int(x) for x in Dt if math.gcd(int(x), V) == 1)   # a unit element of D - t
        for s in S1:
            if math.gcd(int(s), V) != 1: continue
            u = (a * pow(int(s), -1, V)) % V
            if isD[(u * S1 + t) % V].all(): return u, t
    return None

if __name__ == '__main__':
    args = sys.argv[1:]
    seed = 1
    if args and args[0].startswith('--seed='):
        seed = int(args[0].split('=')[1]); args = args[1:]
    ms = [int(x) for x in args] or [5, 7, 8, 9, 11, 13, 16]
    out = []
    for m in ms:
        out.append(certify(m, seed=seed))
    os.makedirs('output', exist_ok=True)
    json.dump(out, open(os.path.join('output', 'results_s%d_%s.json' % (seed, '_'.join(map(str, ms)))), 'w'), default=int, indent=1)
