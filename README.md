# Uniqueness of cyclic projective planes of order m² for seventeen new values of m

Code, data and Lean formalization for the paper

Repository: https://github.com/square-order-planes/cyclic-planes-square-orders

> Shreyan Hande, *Uniqueness of cyclic projective planes of order m² for seventeen new values of m* (2026), [`paper/paper.pdf`](paper/paper.pdf).

**Result.** Every cyclic projective plane of order m² is Desarguesian (equivalently, every cyclic planar difference set of order m² is equivalent to a Singer difference set) for every prime power m ≤ 37 and for m ∈ {49, 64, 81, 121, 125, 128, 169, 256, 289}. Seventeen orders are new:

* **289, 361, 529, 625, 729, 841, 961, 1369** (m = 17, 19, 23, 25, 27, 29, 31, 37);
* **2401, 4096, 6561, 14641, 15625, 16384, 28561, 65536, 83521** (m = 49, 64, 81, 121, 125, 128, 169, 256, 289).

The cases m ≤ 16 and m = 32 were known (Hall, Bruck, Law–Wong, Huang–Schmidt).

The proof combines Bruck's Baer-subplane decomposition with the classification of cyclic planes of order m: by Huang and Schmidt for m ≤ 37 and m ∈ {125, 128}, by Bruck for m ∈ {49, 64, 81}, and by the case m ≤ 37 of the theorem itself for m ∈ {121, 169, 256, 289}. Two new ingredients reduce the problem to computation:

* a *second-moment identity* that turns the difference-set equations into linear equations over ℤ/p^eℤ for the squared coordinates (in every case computed, the solutions form a free module of rank one);
* a *sign-rigidity theorem* (Theorem 6.1): if v₁ = m² − m + 1 is a prime or a product of two distinct primes, two such planes with the same Baer subplane and the same squared coordinates differ by a dilation. In these cases the classification follows from a rank computation alone (Corollary 6.4).

For the remaining cases (m = 8, 17, 19, 23, 31) a short exhaustive search finishes the proof.

## Repository layout

```
paper/                      paper.tex, paper.pdf
lean/                       Lean 4 formalization of the reduction lemmas and of sign rigidity
  FormalConjectures/ErdosProblems/
    SquareOrderPlanes.lean          main file (4,289 lines; 33 theorems, 77 lemmas, 18 defs)
    SquareOrderSignRigidity.lean    sign rigidity for v₁ = p₁p₂ (1,139 lines)
    SquareOrderTwoPrimeEquiv.lean   rank one ⇒ equivalence for v₁ = p₁p₂ (498 lines)
    ScratchSize4.lean               auxiliary: Hall's multiplier theorem, fixed translates
    Scratch329.lean                 auxiliary: planar difference sets in ZMod
  AxiomCheckSquares.lean    prints the axioms of 145 named theorems/lemmas
  AxiomAudit.lean           enumerates EVERY constant of the five modules and collects their axioms
  BASE_COMMIT.txt           formal-conjectures commit the files are built against
  build.sh, build.ps1       clone formal-conjectures at that commit, add the files, build, audit
computations/
  implementation-a/         the original certifiers (pure Python, standard library only)
    certify_squares.py      all prime powers 5 ≤ m ≤ 37 except m = 8 (also run for m = 49, 64, 81)
    certify_q64.py          m = 8 (where the F₃ system has corank 1), plus m = 7, 9
    certify_289.py          stand-alone certificate for q = 289, incl. the base case m = 17
    rank_survey.py          helper module (Singer sets, factorization) imported by the above
    singer_289.txt          a Singer difference set of order 289 (read by certify_289.py)
    archived-logs/          outputs from the original runs
  implementation-b/         independent re-implementation (no shared code; needs numpy)
    indep_certify.py        python indep_certify.py [--seed=N] m [m ...]
    hs_lemma12_check.py     the computation behind Remark 3.3 (gap in Huang–Schmidt Lemma 12)
  implementation-c/         C programs for the larger orders (⟨p₀⟩-reduced system)
    certify_next_layer.c    rank, search and Singer-equivalence check for m = 49, …, 169
    probe_large_powers.c    ranks only, for m = 243, 256, 289, 361, 512
    rank_survey_200.c       ranks for all prime powers 3 ≤ m ≤ 200
  requirements.txt
results/                    outputs of the runs reported in the paper
  results_table.csv         Table 1 of the paper (m ≤ 37)
  results_table_large.csv   Table 2 of the paper (m ≥ 49)
  implementation-a/         re-run outputs of the three certifiers
  implementation-b/         one JSON record per (order, seed); Lemma 12 check
  implementation-c/         logs of the three C programs (two seeds for certify_next_layer)
  next-layer-crosschecks/   Implementations A and B on m = 49, 64, 81
  lean/                     build and axiom-audit log
```

## Results for m ≤ 37 (Table 1 of the paper)

| m | q = m² | V | v₁ | orbits n_Y | search nodes (A / B) | solutions found | all Singer |
|---:|---:|---:|---|---:|---:|---:|:---:|
| 5 | 25 | 651 | 3·7 | 3 | 6 / 6 | 2 | yes |
| 7 | 49 | 2,451 | 43 | 7 | 8 / 8 | 1 | yes |
| 8 | 64 | 4,161 | 3·19 | 9 | 18 / 18 | 2 | yes |
| 9 | 81 | 6,643 | 73 | 12 | 13 / 13 | 1 | yes |
| 11 | 121 | 14,763 | 3·37 | 18 | 31 / 31 | 2 | yes |
| 13 | 169 | 28,731 | 157 | 26 | 27 / 27 | 1 | yes |
| 16 | 256 | 65,793 | 241 | 40 | 41 / 41 | 1 | yes |
| **17** | 289 | 83,811 | 3·7·13 | 45 | 158 / 148 | 4 | yes |
| **19** | 361 | 130,683 | 7^3 | 57 | 58 / 58 | 1 | yes |
| **23** | 529 | 280,371 | 3·13^2 | 84 | 143 / 141 | 2 | yes |
| **25** | 625 | 391,251 | 601 | 100 | 101 / 101 | 1 | yes |
| **27** | 729 | 532,171 | 19·37 | 117 | 234 / 226 | 2 | yes |
| **29** | 841 | 708,123 | 3·271 | 135 | 226 / 226 | 2 | yes |
| **31** | 961 | 924,483 | 7^2·19 | 155 | 332 / 303 | 2 | yes |
| 32 | 1,024 | 1,049,601 | 3·331 | 165 | 276 / 276 | 2 | yes |
| **37** | 1,369 | 1,875,531 | 31·43 | 222 | 533 / 433 | 2 | yes |

New orders in bold. "Solutions found" equals 2^(ω(v₁)−1) in every case. These are the copies of the normalized Singer set under the dilations u with u² = 1 (Remark 5.5 of the paper). Implementation B was run with two random seeds per new order (different finite-field models, Singer sets and Baer subplanes), with identical outcomes. In each run, the normal form of the Singer set was recovered as a positive control.

## Results for larger m (Table 2 of the paper)

| m | q = m² | v₁ | unknowns n_Y,0 | corank 1 mod | F₃ | search nodes (C) | solutions found |
|---:|---:|---|---:|---|:---:|---:|---:|
| 49 | 2,401 | 13·181 | 196 | 13, 181 | – | 377 | 2 |
| 64 | 4,096 | 37·109 | 112 | 37, 109 | – | 221 | 2 |
| 81 | 6,561 | 6481 | 270 | 6481 | – | 1 | 1 |
| 121 | 14,641 | 13·1117 | 1,210 | 13, 1117 | – | 2,327 | 2 |
| 125 | 15,625 | 3·5167 | 861 | 5167 | unique | 1,436 | 2 |
| 128 | 16,384 | 3·5419 | 387 | 5419 | unique | 646 | 2 |
| 169 | 28,561 | 28393 | 2,366 | 28393 | – | 1 | 1 |
| 256 | 65,536 | 97·673 | 1,360 | 97, 673 | – | (not needed) | – |
| 289 | 83,521 | 83233 | 6,936 | 83233 | – | (not needed) | – |

All nine orders are new. In every case v₁ is a prime or a product of two distinct primes, so the rank computations alone prove the result (Corollary 6.4). For m ≤ 169 the search was run as well, with two seeds (identical node counts); every set found is a planar difference set equivalent to the Singer set. Implementation A (m = 49, 64, 81) and Implementation B (m = 49, 64) give the same results; see `results/next-layer-crosschecks/`.

## Reproducing the computations

Python ≥ 3.9. Implementation A uses only the standard library; Implementation B needs `numpy`. Implementation C needs a C compiler with OpenMP and 128-bit integers (gcc or clang).

```bash
cd computations/implementation-a
python certify_squares.py          # ~20 s
python certify_q64.py
python certify_289.py

cd ../implementation-b
pip install -r ../requirements.txt
python indep_certify.py 17 19 23 25 27 29 31 37                 # ~1 min; writes output/
python indep_certify.py --seed=2 17 19 23 25 27 29 31 37
python hs_lemma12_check.py

cd ../implementation-c
gcc -O3 -march=native -fopenmp -o certify_next_layer certify_next_layer.c -lm
./certify_next_layer --validate      # m = 8, 9, 16, 25, 27, 32 against Table 1
./certify_next_layer --next          # m = 49, ..., 169, seed 0 (about 3 minutes)
./certify_next_layer --next 42       # second seed
gcc -O3 -march=native -fopenmp -o probe_large_powers probe_large_powers.c -lm
./probe_large_powers                 # m = 243, 256, 512, 289, 361 within minutes; then m = 1024, by far the slowest
gcc -O3 -march=native -fopenmp -o rank_survey_200 rank_survey_200.c -lm
./rank_survey_200                    # all prime powers 3 ≤ m ≤ 200, ~10 minutes
```

## Building and auditing the Lean files

The Lean files import utilities of [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures). They are written to be placed in `FormalConjectures/ErdosProblems/` of a checkout at the commit in `lean/BASE_COMMIT.txt` (Lean 4.33.1, Mathlib v4.33.1). They are **not** part of that repository. With [elan](https://github.com/leanprover/elan) installed:

```bash
cd lean && ./build.sh            # Linux/macOS
```
```powershell
cd lean; .\build.ps1 -Work C:\fc   # Windows: use a short path (Mathlib build paths can exceed 260 characters)
```

The script runs `lake exe cache get`, then `lake --wfail build` on `SquareOrderPlanes`, `SquareOrderSignRigidity` and `SquareOrderTwoPrimeEquiv`, then both axiom scripts. Expected results (see `results/lean/`):

* The build succeeds.
* Every constant of the five modules depends only on `propext`, `Classical.choice` and `Quot.sound`, and nothing is flagged.

## What is and is not verified

* **Formalized in Lean:**
  * Hall's multiplier theorem with a fixed translate, and the CRT transfer.
  * Bruck's decomposition (Huang–Schmidt Results 6–10 and Lemma 14) and the corrected normalization lemma.
  * The second-moment identity and its consequences mod p^e and mod 3, also for the orbits of an arbitrary multiplier such as p₀.
  * The normalization of the squared coordinates and the planarity criterion used by the search.
  * Sign rigidity for v₁ prime and for v₁ = p₁p₂, and the resulting statements "rank one ⇒ equivalence by a dilation".
* **Not formalized:**
  * The equivalence "Desarguesian ⇔ Singer" (Huang–Schmidt Proposition 5; Jungnickel 2008).
  * The classification of the planes of order m (Huang–Schmidt Theorem 28, itself computer-assisted, and Bruck 1960).
  * The Singer constructions and the per-order computations. These are checked by the implementations above.
  * There is no end-to-end Lean theorem for any single order.
* **On `sorry`:** formal-conjectures sets `warn.sorry = false`, so a `--wfail` build alone does not rule out `sorry`; `AxiomAudit.lean` does. The repository contains no `sorry`. The two auxiliary files were written by the same AI agent during earlier work on Erdős Problems 329 and 707.

## AI use

This work was carried out with AI assistance; see the title-page footnote of the paper. Implementations A and C and the Lean files were produced by the AI agent described there. Implementation B, the Lean axiom audit and the manuscript were written with Claude (Anthropic) through Claude Science.

## License

Apache License 2.0 (see `LICENSE`). The Lean files keep the Apache-2.0 header required by the formal-conjectures linters, followed by a second header naming the author.
