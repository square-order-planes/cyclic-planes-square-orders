#!/usr/bin/env python3
"""Concrete check of the gap in the proof of Huang-Schmidt (2009), Lemma 12 (Remark 3.3 of the paper).
For q in {7, 13} (p = q prime, p = 1 mod 3) and, as controls, q in {4, 16} (p = 2): take a Singer PDS S of
order q^2 in Z_{s t}, s = q^2-q+1, t = q^2+q+1, list ALL p-fixed translates F1 = S + h, and for each F1 list
every g in Z_t for which some unit r has r*(F1 cap <tau>) + g = Dq, where Dq is a fixed p-fixed Singer PDS of order q.
The proof of Lemma 12 asserts g = 0 (written multiplicatively as g = 1)."""
import math, random, numpy as np
import indep_certify as ic
for q in [7, 13, 4, 16]:
    rng = random.Random(5)
    p, a = ic.prime_power(q); s, t = q*q - q + 1, q*q + q + 1; V = s * t
    Dq = ic.singer_pds(q, rng); Dq = np.sort((Dq + ic.fixed_translates(Dq, p, t)[0]) % t)
    S = ic.singer_pds(q * q, rng)
    isDq = np.zeros(t, bool); isDq[Dq] = True
    out = []
    for h in ic.fixed_translates(S, p, V):
        F1 = (S + h) % V; B = np.sort(F1[F1 % s == 0] % t); gs = set()
        for r in range(1, t):
            if math.gcd(r, t) != 1: continue
            rB = (r * B) % t
            gs.update(int(g) for g in (Dq[0] - rB) % t if isDq[(rB + g) % t].all())
        out.append(sorted(gs))
    print(f"q={q:2d} p={p:2d} gcd(p-1,t)={math.gcd(p-1,t)} t={t:3d}: admissible g for each p-fixed translate F1: {out}")
