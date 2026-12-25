# Double-Certification Report for the Eight Next Orders ($m \in \{361, 529, 625, 729, 841, 961, 1024, 1369\}$)

This report documents the complete, independently double-certified proof that every cyclic projective plane of order $q = m^2$ is Desarguesian for all eight values
\[
m \in \{361,\ 529,\ 625,\ 729,\ 841,\ 961,\ 1024,\ 1369\},
\]
resolving Open Question 3 of the earlier manuscript and extending the classification of cyclic projective planes to order $q = 1{,}874{,}161 = 37^4$ (with $V = q^2 + q + 1 = 3{,}512{,}481{,}328{,}083$).

---

## 1. Per-Order Summary Table

In all eight cases, $m \not\equiv 2 \pmod 3$, so $3 \nmid v_1(m)$ and no $\mathbb{F}_3$ system is needed. For all eight values, the base-case classification of cyclic projective planes of order $m$ is provided by Theorem 1.1 ($m_0 \in \{19, 23, 25, 27, 29, 31, 32, 37\}$, with $m = 1024$ also previously proved by Huang–Schmidt Theorem 28).

| $m$ | $p_0^{r_0}$ | $q = m^2$ | $V = q^2 + q + 1$ | $v_1 = m^2 - m + 1$ | $n_{Y,0}$ | $nd_0$ | $p^e \,\|\, v_1$ | Impl A | Impl B | Cross-Verify | Search (Seed A / B) | Outputs | Criterion |
|---:|---|---:|---:|---|---:|---:|---|---|---|---|---|---:|---|
| **361** | $19^2$ | 130,321 | 16,983,693,363 | $13^2 \cdot 769$ | 10,830 | 10,951 | $13^2,\ 769$ | co=1,1 (sgemm/dgemm) | co=1,1 (FLINT + Hensel $\mathbb{Z}/169\mathbb{Z}$) | FLINT vB ($10829^2$) + Hensel169 | 3,941 / 3,606 nodes | 2 / 2 (all Singer) | Thm 5.4 + Alg 5.3 |
| **529** | $23^2$ | 279,841 | 78,311,265,123 | $37 \cdot 7549$ | 23,276 | 23,453 | $37,\ 7549$ | co=1,1 (sgemm/dgemm) | co=1,1 (FLINT) | FLINT vB ($23275^2$) | *(search-free)* | — | Cor 6.4 (2 primes) |
| **625** | $5^4$ | 390,625 | 152,588,281,251 | $390001$ (prime) | 16,250 | 16,359 | $390001$ | co=1 (dgemm) | co=1 (FLINT) | FLINT vB ($16249^2$) | *(search-free)* | — | Cor 6.4 (prime $v_1$) |
| **729** | $3^6$ | 531,441 | 282,430,067,923 | $530713$ (prime) | 14,742 | 14,823 | $530713$ | co=1 (dgemm) | co=1 (FLINT) | FLINT vB ($14741^2$) | *(search-free)* | — | Cor 6.4 (prime $v_1$) |
| **841** | $29^2$ | 707,281 | 500,247,120,243 | $37 \cdot 61 \cdot 313$ | 58,870 | 59,151 | $37,\ 61,\ 313$ | co=1,1,1 (sgemm in-core) | co=1,1,1 (1-limb AVX2 in-core) | PureInt vB ($58869^2$) | 30,175 / 26,975 nodes | 4 / 4 (all Singer) | Thm 5.4 + Alg 5.3 |
| **961** | $31^2$ | 923,521 | 852,891,960,963 | $922561$ (prime) | 76,880 | 77,201 | $922561$ | co=1 (dgemm OOC) | co=1 (Karatsuba-1024 AVX2 OOC) | BLAS vA ($76879^2$) | *(search-free)* | — | Cor 6.4 (prime $v_1$) |
| **1024** | $2^{10}$ | 1,048,576 | 1,099,512,676,353 | $13 \cdot 61 \cdot 1321$ | 17,460* | 17,530 | $13,\ 61,\ 1321$ | co=1,1,1 (sgemm/dgemm) | co=1,1,1 (FLINT) | FLINT vB ($17459^2, 17458^2, 17458^2$) | 7,121 / 6,261 nodes | 4 / 4 (all Singer) | Thm 5.4 + Alg 5.3 |
| **1369** | $37^2$ | 1,874,161 | 3,512,481,328,083 | $13 \cdot 144061$ | 156,066 | 156,523 | $13,\ 144061$ | co=1,1 (sgemm/dgemm OOC) | co=1,1 (1-limb / Karatsuba AVX2 OOC) | BLAS vA ($156065^2$) | *(search-free)* | — | Cor 6.4 (2 primes) |

*\*Note on $m = 1024$:* Among the $17{,}460$ $\langle 2 \rangle$-orbits on $K(D_0)$, one short subfield orbit has length $L = 6$ (satisfying $2^6 y = y$ in $\mathbb{Z}_{v_2}$); since $(2^2)^6 = 4096 \equiv 1 \pmod{13}$ but $4096 \not\equiv 1 \pmod{61}$ and $4096 \not\equiv 1 \pmod{1321}$, that coordinate vanishes identically modulo $61$ and $1321$ by `zSq_eq_zero_of_orbit_length_unit`, leaving $17{,}460$ active columns mod $13$ and $17{,}459$ active columns mod $61$ and $1321$.

---

## 2. Exact Arithmetic & Overflow Guarantees (Source Line References)

Every matrix elimination and kernel verification uses exact arithmetic over $\mathbb{Z}/p\mathbb{Z}$ (and $\mathbb{Z}/169\mathbb{Z}$ for $m = 361$):

### Engine A — Exact Bounded OpenBLAS `sgemm`/`dgemm` (`computations/next-orders/blas_rank_solver.c`, `run_ultra9.c`, `run_ryzen7.c`)
Entries are maintained in the centered balanced range $[-H, H]$ where $H = (p - 1)/2$. Trailing Schur-complement updates $C \leftarrow (C - A B) \bmod p$ are chunked along the inner dimension into blocks of width $K_{\mathrm{chunk}}$ chosen so that every partial sum satisfies:
- **IEEE-754 `float32` (`cblas_sgemm`, $p \le 313$):**
  \[
  H + K_{\mathrm{chunk}} H^2 \le 8.30 \times 10^6 < 2^{23} < 2^{24} = 16{,}777{,}216
  \]
  (exactness limit constants & selection in `blas_rank_solver.c:656-663`, `run_ultra9.c:740-747`, `run_ryzen7.c:741-748`; runtime pre-GEMM assertion in `blas_rank_solver.c:707-710`, `run_ultra9.c:791-794`, `run_ryzen7.c:792-795`; per-entry post-GEMM check `fabsf(vf) > 8.388608e6f` in `blas_rank_solver.c:741-747`, `run_ultra9.c:825-831`, `run_ryzen7.c:826-832`).
- **IEEE-754 `float64` (`cblas_dgemm`, $p > 313$):**
  \[
  H + K_{\mathrm{chunk}} H^2 \le 4.50 \times 10^{15} < 2^{52} < 2^{53} = 9{,}007{,}199{,}254{,}740{,}992
  \]
  (limit constants in `blas_rank_solver.c:657,664-673`, `run_ultra9.c:741,748-757`, `run_ryzen7.c:742,749-758`; runtime pre-GEMM assertion in `blas_rank_solver.c:761-764`, `run_ultra9.c:845-848`, `run_ryzen7.c:846-849`; per-entry post-GEMM check `fabs(vd) > 4.503599627370496e15` in `blas_rank_solver.c:795-801`, `run_ultra9.c:879-885`, `run_ryzen7.c:880-886`).
- All observed `max_sum` values in the runs:
  - $p = 13$ ($H=6, K_{\mathrm{chunk}}=8192$): $2.949 \times 10^5 < 2^{23}$
  - $p = 37$ ($H=18, K_{\mathrm{chunk}}=8192$): $2.654 \times 10^6 < 2^{23}$
  - $p = 61$ ($H=30, K_{\mathrm{chunk}}=8192$): $7.373 \times 10^6 < 2^{23}$
  - $p = 313$ ($H=156, K_{\mathrm{chunk}}=341$): $8.299 \times 10^6 < 2^{23}$
  - $p = 769$ ($H=384, K_{\mathrm{chunk}}=8192$): $1.208 \times 10^9 < 2^{52}$
  - $p = 1321$ ($H=660, K_{\mathrm{chunk}}=8192$): $3.568 \times 10^9 < 2^{52}$
  - $p = 7549$ ($H=3774, K_{\mathrm{chunk}}=8192$): $1.167 \times 10^{11} < 2^{52}$
  - $p = 144061$ ($H=72030, K_{\mathrm{chunk}}=866$): $4.493 \times 10^{15} < 2^{52}$
  - $p = 390001$ ($H=195000, K_{\mathrm{chunk}}=8192$): $3.115 \times 10^{14} < 2^{52}$
  - $p = 530713$ ($H=265356, K_{\mathrm{chunk}}=8192$): $5.768 \times 10^{14} < 2^{52}$
  - $p = 922561$ ($H=461280, K_{\mathrm{chunk}}=8192$): $1.743 \times 10^{15} < 2^{52}$
- Exact `__int128` Barrett reduction (`shared_cmod_barrett`) reduces every exact integer sum back to $[-H, H]$.

### Engine B — 100% Pure-Integer FLINT `nmod_mat` & Pure-Integer AVX2 / Karatsuba-1024 (`impl_b_flint.c`, `impl_b_int_ooc.c`, `run_ultra9.c`, `run_ryzen7.c`)
- **Zero floating-point instructions in elimination:**
  - For $m \in \{361, 529, 625, 729, 1024\}$, `impl_b_flint.c` constructs $\mathbb{F}_{p_0^{3 r_0}}$ independently via FLINT `nmod_poly` with `splitmix64` (`seed_b = 100`), assembles the **undecomposed** $nd_0 \times n_{\mathrm{active}}$ matrix, and computes exact LU factorization via FLINT `nmod_mat_lu`.
  - For $m \in \{841, 961, 1369\}$, `impl_b_int_ooc.c` / `run_ultra9.c` / `run_ryzen7.c` uses a 100% pure-integer AVX2 `vpmaddwd` kernel (`int16 -> int32`):
    - For $p \le 313$ ($m = 841$ and $m = 1369, p = 13$): single-limb `vpmaddwd` with runtime assertion `KSUB * H^2 < 2^31 - 1` (`impl_b_int_ooc.c:411`, `run_ryzen7.c:2102`).
    - For $p > 313$ ($m = 961, p = 922{,}561$ and $m = 1369, p = 144{,}061$): 2-limb radix-1024 Karatsuba decomposition $x = \mathrm{lo} + 1024\,\mathrm{hi}$ with $\mathrm{lo} \in [-512, 511]$, $|\mathrm{hi}| \le \lfloor (H + 512)/1024 \rfloor$, and runtime assertion `KSUB * (512 + max_hi)^2 < 2^31 - 1` (`KSUB = 4096` for $p = 144{,}061$, max sum $1.387 \times 10^9 < 2^{31}-1$; `KSUB = 2048` for $p = 922{,}561$, max sum $1.895 \times 10^9 < 2^{31}-1$; `impl_b_int_ooc.c:433`, `run_ultra9.c:2151`, `run_ryzen7.c:2152`), recombined in `int64_t` and reduced via exact `__int128` Barrett reduction.

---

## 3. Two-Implementation Independence & Cross-Verification Matrix

For every order, Engine A (`xorshift64`, `seed = 0`, half-step square system, exact bounded BLAS) and Engine B (FLINT `nmod_poly` + `splitmix64`, `seed = 100`, **undecomposed** $nd_0 \times n_{\mathrm{active}}$ system, 100% pure integer) build **distinct** $p_0$-fixed Singer Baer subplanes $D_{0,A} \ne D_{0,B}$, explicitly verify the Baer isomorphism $D_{0,B} = r \cdot D_{0,A} + g \pmod{v_2}$, independently verify the normalized kernel against **all $nd_0$ rows**, and have the opposite engine independently factor the extracted $(n-1) \times (n-1)$ pivot submatrix to certify nonsingularity:

| $m$ | $D_{0,A}$ hash (`seed=0`) | $D_{0,B}$ hash (`seed=100`) | Baer Iso $(r, g)$ | Cross-Verification Certified | Log Reference |
|---:|---|---|---|---|---|
| **361** | `78be0c3459d7110b` | `a720b3e944de7fc5` | `(31064, 0)` | FLINT verified A's $10829^2$ ($p=13, 769$) + Hensel $\mathbb{Z}/169\mathbb{Z}$ (`all_nd0_rows_ok=1`) | `impl_b_flint_5orders.log:16-21` |
| **529** | `441dbe15494b8254` | `5add9bc05884c104` | `(143518, 0)` | FLINT verified A's $23275^2$ ($p=37, 7549$) | `impl_b_flint_5orders.log:74-77` |
| **625** | `20572f334331fcc0` | `47da38fbefe78748` | `(71170, 0)` | FLINT verified A's $16249^2$ ($p=390001$) | `impl_b_flint_5orders.log:36-37` |
| **729** | `26163343793081d2` | `5a64a43ec20cbeb9` | `(330285, 0)` | FLINT verified A's $14741^2$ ($p=530713$) | `impl_b_flint_5orders.log:28-29` |
| **841** | `3ea3cd37dc11e151` | `f3d134c96704d2a2` | `(454807, 0)` | PureInt AVX2 verified A's $58869^2$ ($p=37, 61, 313$) | `run_ryzen7_summary_and_log.txt` (`m841_p*_vB`) |
| **961** | `4637f96e7aa345fd` | `390946ecb05466d6` | `(565238, 0)` | BLAS Engine A verified B's $76879^2$ ($p=922561$) | `run_ultra9_summary_and_log.txt` (`m961_p922561_vA`) |
| **1024** | `9a1d6fc2017938df` | `1c5e97f638387b2e` | `(850582, 0)` | FLINT verified A's $17459^2, 17458^2, 17458^2$ ($p=13, 61, 1321$) | `impl_b_flint_5orders.log:56-61` |
| **1369** | `c0a2e0d6e33d25fa` | `7c267a5b199993d8` | `(1873685, 0)` | BLAS Engine A verified B's $156065^2$ ($p=13$ and $p=144061$) | `run_ryzen7_summary_and_log.txt` (`m1369_p*_vA`) |

---

## 4. Two-Seed Exhaustive Algorithm 5.4 Search ($m \in \{361, 841, 1024\}$)

For the three orders not covered by Corollary 6.4 ($v_1(361) = 13^2 \cdot 769$ non-squarefree; $v_1(841) = 37 \cdot 61 \cdot 313$ and $v_1(1024) = 13 \cdot 61 \cdot 1321$ with $\omega(v_1) = 3$), exhaustive Algorithm 5.4 search on $\langle p_0 \rangle$-orbits was executed independently on both Seed A (`seed=0`, Engine A certificates) and Seed B (`seed=100`, Engine B certificates), finding exactly $2^{\omega(v_1)-1}$ solutions in every run and exhibiting explicit $(M_{\mathrm{mult}}, T_{\mathrm{shift}}) \in \mathbb{Z}_V^\ast \times \mathbb{Z}_V$ mapping a genuine trace-hyperplane Singer PDS over $\mathbb{F}_{p_0^{6 r_0}}$ onto every output:

- **$m = 361$** (`search_m361_m1024.log:1-37`):
  - Seed A (`D0_A=78be0c3459d7110b`, `max|C_j|=13`, `nodes=3,941`, `108.00s` search, `458.13s` total): **2/2** solutions, both verified by **literal full $\mathbb{Z}_V$ bitset** (all $V - 1 = 16{,}983{,}693{,}362$ differences distinct), explicit equivalences `M_mult = 12333299297` & `5700614315`, `T_shift = 0`.
  - Seed B (`D0_B=a720b3e944de7fc5`, `max|C_j|=13`, `nodes=3,606`, `127.78s` search, `478.33s` total): **2/2** solutions, both verified by **literal full $\mathbb{Z}_V$ bitset**, explicit equivalences `M_mult = 11479501637` & `3219551939`, `T_shift = 0`.
- **$m = 841$** (`run_ryzen7_summary_and_log.txt`, `m841_search_seedA/B`):
  - Seed A (`D0_A=3ea3cd37dc11e151`, `max|C_j|=4`, `nodes=30,175`, `4656.98s`): **4/4** solutions, exact set equality in $\mathbb{Z}_V$ to genuine $\mathbb{F}_{29^{12}}$ trace-hyperplane Singer PDS with `M_mult ∈ {150712196270, 363932280308, 245353543343, 458573627381}`, `T_shift = 0`.
  - Seed B (`D0_B=f3d134c96704d2a2`, `max|C_j|=4`, `nodes=26,975`, `4923.98s`): **4/4** solutions, exact set equality in $\mathbb{Z}_V$ to genuine $\mathbb{F}_{29^{12}}$ Singer PDS with `M_mult ∈ {36130229861, 333574463519, 454369625474, 251566738889}`, `T_shift = 0`.
- **$m = 1024$** (`search_m361_m1024.log:39-91`):
  - Seed A (`D0_A=9a1d6fc2017938df`, `max|C_j|=4`, `nodes=7,121`, `3998.27s`): **4/4** solutions, exact set equality in $\mathbb{Z}_V$ to genuine $\mathbb{F}_{2^{60}}$ trace-hyperplane Singer PDS with `M_mult ∈ {985426987163, 356291949359, 769129411487, 572589525035}`, `T_shift = 0`.
  - Seed B (`D0_B=1c5e97f638387b2e`, `max|C_j|=4`, `nodes=6,261`, `4996.48s`): **4/4** solutions, exact set equality in $\mathbb{Z}_V$ to genuine $\mathbb{F}_{2^{60}}$ Singer PDS with `M_mult ∈ {756809121739, 41670827596, 901315038616, 66320707081}`, `T_shift = 0`.

---

## 5. Hypothesis-by-Hypothesis Theorem & Lean Verification

1. **Prime-$v_1$ search-free orders ($m \in \{625, 729, 961\}$) — Corollary 6.4 & Lean `prime_v₁_equiv_of_k_orbit_linear_system` (`SquareOrderPrimeEquiv.lean`):**
   - $m \ge 3$ and $v_1(m)$ prime (`390001`, `530713`, `922561` — all prime, coprime to $6$): verified.
   - Base case of order $m$ Desarguesian: proved by Theorem 1.1 ($m_0 = 25, 27, 31$).
   - `corank = 1` of the $\langle p_0 \rangle$-orbit homogeneous linear system modulo $v_1(m)$ with normalized Singer kernel satisfying all $nd_0$ rows: double-certified by Engine A + Engine B + pivot submatrix cross-verification (`impl_a_incore_5orders.log:16-47`, `impl_b_flint_5orders.log:23-37`, `run_ultra9_summary_and_log.txt`).
2. **Two-prime search-free orders ($m \in \{529, 1369\}$) — Corollary 6.4 & Lean `two_prime_v₁_equiv_of_k_orbit_linear_system` (`SquareOrderTwoPrimeEquiv.lean`):**
   - $m \ge 3$ and $v_1(m) = p_1 p_2$ with distinct odd primes $> 3$ (`37 * 7549` and `13 * 144061`, $3 \nmid v_1$): verified.
   - Base case of order $m$ Desarguesian: proved by Theorem 1.1 ($m_0 = 23, 37$).
   - `corank = 1` for both primes $p_1, p_2$ with normalized Singer kernels satisfying all $nd_0$ rows: double-certified by Engine A + Engine B + pivot submatrix cross-verification (`impl_a_incore_5orders.log:70-84`, `impl_b_flint_5orders.log:63-77`, `run_ultra9_summary_and_log.txt`, `run_ryzen7_summary_and_log.txt`).
3. **Search-assisted orders ($m \in \{361, 841, 1024\}$) — Theorem 5.4 (with Remark 5.6):**
   - Base case of order $m$ Desarguesian: proved by Theorem 1.1 ($m_0 = 19, 29, 32$; $m = 1024$ also by Huang–Schmidt Theorem 28).
   - $L_{p^e}^{(p_0)}$ free of rank one for every $p^e \,\|\, v_1$: double-certified mod $p$ for all primes (plus exact Hensel lift to $\mathbb{Z}/169\mathbb{Z}$ verified on all $10{,}951$ rows for both Seed A and Seed B of $m = 361$ in `impl_b_flint_5orders.log:8,18`).
   - Exhaustive Algorithm 5.4 search on two independent seeds outputs exclusively sets equivalent to a genuine Singer PDS of order $m^2$ (Section 4 above).

---

## 6. Compute Environment, Wall Times & Certificates

- **In-core orders ($m \in \{361, 529, 625, 729, 1024\}$):** 2-core Intel Xeon @ 2.30 GHz Linux VM (`gcc -O3 -march=native -fopenmp`, OpenBLAS + FLINT); total ~3.9 hours for all Engine A, Engine B (FLINT), cross-verifications, Hensel lifts, and 2-seed searches (`m = 361, 1024`).
- **Large prime-square orders ($m \in \{841, 961, 1369\}$):** Executed across two personal Linux/WSL2 machines with strict resource bounds and per-panel atomic out-of-core checkpointing:
  - **Machine 1 (Intel Core Ultra 9 386H, 13 threads, $\le 22$ GB RAM, $\le 150$ GB disk):** `m961_A` (10,652s), `m961_B` (4,031s), `m961_vA` (3,831s), `m1369_p144061_A` (70,185s; peak ~17.7 GB RAM, 54.8 GB temp disk).
  - **Machine 2 (AMD Ryzen 7 PRO 6850H, 6 threads, $\le 12$ GB RAM, $\le 150$ GB disk):** `m841` all 9 rank passes + 2-seed search (25,442s total; peak ~8.8 GB RAM in-core), `m1369_p13_A` (15,331s), `m1369_p13_B` (10,007s), `m1369_p13_vA` (14,354s elim), `m1369_p144061_B` (24,710s; peak ~8.8 GB RAM, 55.0 GB temp disk), `m1369_p144061_vA` (26,361s elim).
- All 32 binary rank/kernel certificates' SHA-256 checksums are recorded in `certificates_sha256.txt`.
