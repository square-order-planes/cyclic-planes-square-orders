/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
/-
Copyright 2026 Shreyan Hande.

This file is not part of the formal-conjectures repository; it was written for and builds on it.
-/
module

public import FormalConjectures.ErdosProblems.SquareOrderSignRigidity
public import FormalConjecturesUtil

/-!
# End-to-End Two-Prime Equivalence Theorem for Square-Order Cyclic Projective Planes

This module closes the CRT and mod-3 gap between `simultaneous_crt_dilation_normalization`
(in `SquareOrderPlanes.lean`) and `two_prime_v₁_sign_rigidity` (in `SquareOrderSignRigidity.lean`),
providing the two-prime counterpart of `prime_v₁_equiv_of_rank_one` for every order `m ≥ 3` whose
companion modulus `v₁(m) = m² - m + 1 = p₁ * p₂` is a product of two distinct primes (for arbitrary
`v₂(m)` and regardless of whether `3 ∣ v₁(m)`):

1. **Modulus-Change, CRT, Zero-Fiber, and Dilation Helpers (Section 1)**:
   - `zSq_eq_castHom_zSq_self` and `zSq_eq_castHom_zSq`: functorial projection of `zSq` along
     `ZMod.castHom` between divisors of `v₁(m)`.
   - `zmod_eq_of_castHom_two_primes`: CRT equality in `ZMod (p₁ * p₂)` from equality modulo
     distinct primes `p₁` and `p₂`.
   - `zSq_zero_eq`: unconditional equality of `zSq` at `y = 0` for any two `m`-fixed product PDSs
     with the same Baer subplane (both preimages of `0`, when `0 ∈ K(D₀)`, are forced to be
     `±(v₁(m) / 3)`).
   - `dilateFst_mul` and `dilateFst_one`: monoid action laws for `dilateFst`.
2. **End-to-End Two-Prime Equivalence Theorem (Section 2, Part A)**:
   - `two_prime_v₁_equiv_of_rank_one`: combines `simultaneous_crt_dilation_normalization`, mod-3
     agreement (when `3 ∣ v₁(m)`), CRT assembly on `K(D₀) \ {0}`, `zSq_zero_eq` at `y = 0`, and
     `two_prime_v₁_sign_rigidity` to yield `∃ u : (ZMod (v₁ m))ˣ, dilateFst u D₂ = D₁`.
3. **Pure Linear-System Reduction (Section 3, Part B)**:
   - `two_prime_v₁_equiv_of_k_orbit_linear_system`: replaces the per-set hypotheses (`hspan₁`,
     `hspan₂`, `h3`) of `two_prime_v₁_equiv_of_rank_one` with purely linear-algebraic hypotheses on
     the `⟨k⟩`-orbit-reduced second-moment systems (via `second_moment_k_orbit_homogeneous` and
     `second_moment_k_orbit_mod_three`), so the sole non-formal input for any two-prime order
     (e.g. `m ∈ {49, 64, 121, 125, 128, 256}` as well as `m ∈ {5, 11, 27, 29, 32, 37}`) is the
     computed rank-1 / mod-3 uniqueness property of the matrices built from `D₀`.
-/

@[expose] public section

namespace SquareOrderPlanes

open Finset

/-! ## Section 1: Modulus-Change, CRT, Zero-Fiber, and Dilation Helpers -/

/-- Functoriality of `zSq` from modulus `v₁ m` down to any divisor `M ∣ v₁ m`. -/
@[category API, AMS 5 11]
lemma zSq_eq_castHom_zSq_self {m M : ℕ} (hm : 1 ≤ m) (hM : M ∣ v₁ m)
    {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))} (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
    (y : ZMod (v₂ m)) :
    zSq hm hM hD hcard hm_fix y =
      ZMod.castHom hM (ZMod M) (zSq hm (dvd_refl (v₁ m)) hD hcard hm_fix y) := by
  unfold zSq
  split_ifs with hy
  · rw [map_pow, ZMod.castHom_self, RingHom.id_apply]
  · simp

/-- Functoriality of `zSq` along any chain of divisors `M₁ ∣ M₂ ∣ v₁ m`. -/
@[category API, AMS 5 11]
lemma zSq_eq_castHom_zSq {m M₁ M₂ : ℕ} (hm : 1 ≤ m) (h12 : M₁ ∣ M₂) (h2 : M₂ ∣ v₁ m)
    {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))} (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
    (y : ZMod (v₂ m)) :
    zSq hm (dvd_trans h12 h2) hD hcard hm_fix y =
      ZMod.castHom h12 (ZMod M₁) (zSq hm h2 hD hcard hm_fix y) := by
  rw [zSq_eq_castHom_zSq_self hm (dvd_trans h12 h2), zSq_eq_castHom_zSq_self hm h2,
    zmod_castHom_comp h12 h2]

/-- Two-prime CRT equality: if `n = p₁ * p₂` for distinct primes `p₁ ≠ p₂`, then elements of
`ZMod n` are equal as soon as their projections to `ZMod p₁` and `ZMod p₂` agree. -/
@[category API, AMS 5 11]
lemma zmod_eq_of_castHom_two_primes {n p₁ p₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) (hn : n = p₁ * p₂)
    (hp₁_dvd : p₁ ∣ n) (hp₂_dvd : p₂ ∣ n)
    {a b : ZMod n}
    (h1 : ZMod.castHom hp₁_dvd (ZMod p₁) a = ZMod.castHom hp₁_dvd (ZMod p₁) b)
    (h2 : ZMod.castHom hp₂_dvd (ZMod p₂) a = ZMod.castHom hp₂_dvd (ZMod p₂) b) :
    a = b := by
  have hne0 : n ≠ 0 := by rw [hn]; exact mul_ne_zero hp₁.ne_zero hp₂.ne_zero
  have : NeZero n := ⟨hne0⟩
  have hcop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hne
  have hsub1 : ZMod.castHom hp₁_dvd (ZMod p₁) (a - b) = 0 := by rw [map_sub, h1, sub_self]
  have hsub2 : ZMod.castHom hp₂_dvd (ZMod p₂) (a - b) = 0 := by rw [map_sub, h2, sub_self]
  have hd1 : p₁ ∣ (a - b).val := by
    rw [← ZMod.natCast_eq_zero_iff]
    rwa [← map_natCast (ZMod.castHom hp₁_dvd (ZMod p₁)), ZMod.natCast_zmod_val]
  have hd2 : p₂ ∣ (a - b).val := by
    rw [← ZMod.natCast_eq_zero_iff]
    rwa [← map_natCast (ZMod.castHom hp₂_dvd (ZMod p₂)), ZMod.natCast_zmod_val]
  have hd12 : n ∣ (a - b).val := by
    have hp12 : p₁ * p₂ ∣ (a - b).val := hcop.mul_dvd_of_dvd_of_dvd hd1 hd2
    generalize (a - b).val = zv at hp12 ⊢
    rwa [hn]
  exact sub_eq_zero.mp ((ZMod.val_eq_zero (a - b)).mp
    (Nat.eq_zero_of_dvd_of_lt hd12 (ZMod.val_lt (a - b))))

/-- Unconditional value of `zSq` at `y = 0`: whenever `0 ∈ K(baerSubplane D)`, both preimages of
`0` under `graphFun` are `±(v₁ m / 3)`, so `zSq` at `0` equals `(castHom (v₁ m / 3))²` in `ZMod M`,
and therefore agrees for any two `m`-fixed product PDSs with the same Baer subplane. -/
@[category API, AMS 5 11]
lemma zSq_zero_eq {m M : ℕ} (hm : 1 ≤ m) (hM : M ∣ v₁ m)
    {D₁ D₂ : Finset (ZMod (v₁ m) × ZMod (v₂ m))}
    (hD₁ : IsProdPDS D₁) (hcard₁ : D₁.card = m ^ 2 + 1)
    (hm₁ : ∀ x y, (x, y) ∈ D₁ → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D₁)
    (hD₂ : IsProdPDS D₂) (hcard₂ : D₂.card = m ^ 2 + 1)
    (hm₂ : ∀ x y, (x, y) ∈ D₂ → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D₂)
    (hBaer : baerSubplane D₂ = baerSubplane D₁) :
    zSq hm hM hD₂ hcard₂ hm₂ 0 = zSq hm hM hD₁ hcard₁ hm₁ 0 := by
  have hz0_val : ∀ (D : Finset (ZMod (v₁ m) × ZMod (v₂ m))) (hD : IsProdPDS D)
      (hcard : D.card = m ^ 2 + 1)
      (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D),
      (0 : ZMod (v₂ m)) ∈ KSet (baerSubplane D) →
      zSq hm hM hD hcard hm_fix 0 =
        (ZMod.castHom hM (ZMod M) ((v₁ m / 3 : ℕ) : ZMod (v₁ m))) ^ 2 := by
    intro D hD hcard hm_fix h0K
    obtain ⟨x, hx0, hfx⟩ := bruck_result10_surj hm hD hcard hm_fix 0 h0K
    have hmx0 : (m : ZMod (v₁ m)) * x ≠ 0 := fun h0 =>
      hx0 (SidonSize4.mul_left_injective_zmod (coprime_m_v₁ m hm) (by simpa using h0))
    have hmx_eq : graphFun hm hD hcard hm_fix ((m : ZMod (v₁ m)) * x) =
        graphFun hm hD hcard hm_fix x := by
      rw [bruck_result8_mul_m hm hD hcard hm_fix hx0, hfx, mul_zero]
    have hmx_neg : (m : ZMod (v₁ m)) * x = -x := by
      rcases (bruck_result10_two_to_one hm hD hcard hm_fix hx0 hmx0).mp hmx_eq.symm with h | h
      · exact (domain_mul_m_ne_self hm hx0 h).elim
      · exact h
    obtain ⟨_, hx_eq⟩ := (domain_mul_m_eq_neg_iff hm hx0).mp hmx_neg
    rw [← hfx, zSq_graphFun hm hM hD hcard hm_fix hx0]
    rcases hx_eq with rfl | rfl
    · rfl
    · rw [map_neg, neg_sq]
  by_cases h0K : (0 : ZMod (v₂ m)) ∈ KSet (baerSubplane D₁)
  · rw [hz0_val D₂ hD₂ hcard₂ hm₂ (hBaer.symm ▸ h0K), hz0_val D₁ hD₁ hcard₁ hm₁ h0K]
  · unfold zSq
    rw [dif_neg (hBaer.symm ▸ h0K), dif_neg h0K]

/-- Multiplicativity of first-coordinate dilation `dilateFst`. -/
@[category API, AMS 5 11]
lemma dilateFst_mul {m : ℕ} (u₁ u₂ : (ZMod (v₁ m))ˣ)
    (D : Finset (ZMod (v₁ m) × ZMod (v₂ m))) :
    dilateFst (u₁ * u₂) D = dilateFst u₁ (dilateFst u₂ D) := by
  apply Finset.ext; intro p
  simp only [dilateFst, mem_image, Units.val_mul, mul_assoc]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨((u₂ : ZMod (v₁ m)) * q.1, q.2), ⟨q, hq, rfl⟩, rfl⟩
  · rintro ⟨r, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨q, hq, rfl⟩

/-- Identity law for first-coordinate dilation `dilateFst`. -/
@[category API, AMS 5 11]
lemma dilateFst_one {m : ℕ} (D : Finset (ZMod (v₁ m) × ZMod (v₂ m))) :
    dilateFst (1 : (ZMod (v₁ m))ˣ) D = D := by
  apply Finset.ext; intro p
  simp [dilateFst]

/-! ## Section 2: End-to-End Two-Prime Equivalence Theorem (Part A) -/

/-- **End-to-End Two-Prime Classification Criterion (Zero Backtracking)**:
When `m ≥ 3` and `v₁(m) = p₁ * p₂` is a product of two distinct primes (for any `v₂(m)`, prime or
composite, and whether or not `3 ∣ v₁(m)`), suppose that:
1. for every prime `p ∣ v₁(m)` with `p ≠ 3`, the squared coordinates `zSq` of `D₁` and `D₂` on
   `K(D₀) \ {0}` mod `p ^ (v₁ m).factorization p` are scalar multiples of a common normalized
   vector `v p` (with `v p (y₀ p) = 1`); and
2. whenever `3 ∣ v₁(m)`, `zSq` of `D₁` and `D₂` agree mod `3` on `K(D₀)`.

Then there exists a first-coordinate unit dilation `u ∈ (ZMod (v₁ m))ˣ` such that
`dilateFst u D₂ = D₁`. -/
@[category API, AMS 5 11]
theorem two_prime_v₁_equiv_of_rank_one {m p₁ p₂ : ℕ} (hm3 : 3 ≤ m)
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) (hv₁_eq : v₁ m = p₁ * p₂)
    {D₁ D₂ : Finset (ZMod (v₁ m) × ZMod (v₂ m))}
    (hD₁ : IsProdPDS D₁) (hcard₁ : D₁.card = m ^ 2 + 1)
    (hm₁ : ∀ x y, (x, y) ∈ D₁ → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D₁)
    (hD₂ : IsProdPDS D₂) (hcard₂ : D₂.card = m ^ 2 + 1)
    (hm₂ : ∀ x y, (x, y) ∈ D₂ → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D₂)
    (hBaer : baerSubplane D₂ = baerSubplane D₁)
    (v : ∀ p ∈ (v₁ m).primeFactors, p ≠ 3 → ZMod (v₂ m) → ZMod (p ^ (v₁ m).factorization p))
    (y₀ : ∀ p ∈ (v₁ m).primeFactors, p ≠ 3 → ZMod (v₂ m))
    (hy₀ : ∀ p (hp : p ∈ (v₁ m).primeFactors) (hp3 : p ≠ 3),
      y₀ p hp hp3 ∈ (KSet (baerSubplane D₁)).erase 0)
    (hv_norm : ∀ p (hp : p ∈ (v₁ m).primeFactors) (hp3 : p ≠ 3), v p hp hp3 (y₀ p hp hp3) = 1)
    (lam₁ lam₂ : ∀ p ∈ (v₁ m).primeFactors, p ≠ 3 → ZMod (p ^ (v₁ m).factorization p))
    (hspan₁ : ∀ p (hp : p ∈ (v₁ m).primeFactors) (hp3 : p ≠ 3)
      (hdvd : p ^ (v₁ m).factorization p ∣ v₁ m), ∀ y ∈ (KSet (baerSubplane D₁)).erase 0,
        zSq (by omega : 1 ≤ m) hdvd hD₁ hcard₁ hm₁ y = lam₁ p hp hp3 * v p hp hp3 y)
    (hspan₂ : ∀ p (hp : p ∈ (v₁ m).primeFactors) (hp3 : p ≠ 3)
      (hdvd : p ^ (v₁ m).factorization p ∣ v₁ m), ∀ y ∈ (KSet (baerSubplane D₁)).erase 0,
        zSq (by omega : 1 ≤ m) hdvd hD₂ hcard₂ hm₂ y = lam₂ p hp hp3 * v p hp hp3 y)
    (h3 : ∀ (h3 : 3 ∣ v₁ m), ∀ y ∈ KSet (baerSubplane D₁),
      zSq (by omega : 1 ≤ m) h3 hD₂ hcard₂ hm₂ y = zSq (by omega : 1 ≤ m) h3 hD₁ hcard₁ hm₁ y) :
    ∃ u : (ZMod (v₁ m))ˣ, dilateFst u D₂ = D₁ := by
  have hm : 1 ≤ m := by omega
  have hv₁_ne : v₁ m ≠ 0 := Nat.ne_of_gt (v₁_pos m)
  -- Step 1: Simultaneously normalize D₁ and D₂ via CRT unit dilations u₁, u₂
  obtain ⟨u₁, hD₁', hcard₁', hBaer₁', _, hz₁_p, hz₁_3⟩ :=
    simultaneous_crt_dilation_normalization hm3 hD₁ hcard₁ hm₁ v y₀ hy₀ hv_norm lam₁ hspan₁
  have hy₀₂ : ∀ p (hp : p ∈ (v₁ m).primeFactors) (hp3 : p ≠ 3),
      y₀ p hp hp3 ∈ (KSet (baerSubplane D₂)).erase 0 :=
    fun p hp hp3 => hBaer.symm ▸ hy₀ p hp hp3
  have hspan₂' : ∀ p (hp : p ∈ (v₁ m).primeFactors) (hp3 : p ≠ 3)
      (hdvd : p ^ (v₁ m).factorization p ∣ v₁ m), ∀ y ∈ (KSet (baerSubplane D₂)).erase 0,
        zSq hm hdvd hD₂ hcard₂ hm₂ y = lam₂ p hp hp3 * v p hp hp3 y :=
    fun p hp hp3 hdvd y hy => hspan₂ p hp hp3 hdvd y (hBaer ▸ hy)
  obtain ⟨u₂, hD₂', hcard₂', hBaer₂', _, hz₂_p, hz₂_3⟩ :=
    simultaneous_crt_dilation_normalization hm3 hD₂ hcard₂ hm₂ v y₀ hy₀₂ hv_norm lam₂ hspan₂'
  let D₁' := dilateFst u₁ D₁
  let D₂' := dilateFst u₂ D₂
  have hm₁' : ∀ x y, (x, y) ∈ D₁' → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D₁' :=
    dilateFst_mul_fixed u₁ hm₁
  have hm₂' : ∀ x y, (x, y) ∈ D₂' → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D₂' :=
    dilateFst_mul_fixed u₂ hm₂
  have hBaer' : baerSubplane D₂' = baerSubplane D₁' :=
    hBaer₂'.trans (hBaer.trans hBaer₁'.symm)
  -- Step 2: For any prime p ∣ v₁ m, zSq of D₂' and D₁' agree mod p on K(D₀) \ {0}
  have hz_prime : ∀ {p : ℕ} (hp : p.Prime) (hp_dvd : p ∣ v₁ m),
      ∀ y ∈ (KSet (baerSubplane D₁)).erase 0,
        zSq hm hp_dvd hD₂' hcard₂' hm₂' y = zSq hm hp_dvd hD₁' hcard₁' hm₁' y := by
    intro p hp hp_dvd y hy
    by_cases hp3 : p = 3
    · subst hp3
      rw [hz₂_3 hp_dvd y, hz₁_3 hp_dvd y]
      exact h3 hp_dvd y (mem_erase.mp hy).2
    · have hp_mem : p ∈ (v₁ m).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, hv₁_ne⟩
      have hfac_pos : 0 < (v₁ m).factorization p := hp.factorization_pos_of_dvd hv₁_ne hp_dvd
      have hpp : p ∣ p ^ (v₁ m).factorization p := dvd_pow_self p hfac_pos.ne'
      have hq_dvd : p ^ (v₁ m).factorization p ∣ v₁ m := Nat.ordProj_dvd (v₁ m) p
      rw [zSq_eq_castHom_zSq hm hpp hq_dvd hD₂' hcard₂' hm₂' y,
        zSq_eq_castHom_zSq hm hpp hq_dvd hD₁' hcard₁' hm₁' y,
        hz₂_p p hp_mem hp3 hq_dvd y (hBaer.symm ▸ hy),
        hz₁_p p hp_mem hp3 hq_dvd y hy]
  -- Step 3 & 4: Assemble zSq mod v₁ m on all of KSet (baerSubplane D₁') via CRT + y = 0
  have hp₁_dvd : p₁ ∣ v₁ m := hv₁_eq ▸ dvd_mul_right p₁ p₂
  have hp₂_dvd : p₂ ∣ v₁ m := hv₁_eq ▸ dvd_mul_left p₂ p₁
  have hz_all : ∀ y ∈ KSet (baerSubplane D₁'),
      zSq hm (dvd_refl (v₁ m)) hD₂' hcard₂' hm₂' y =
        zSq hm (dvd_refl (v₁ m)) hD₁' hcard₁' hm₁' y := by
    intro y hy
    by_cases hy0 : y = 0
    · subst hy0
      exact zSq_zero_eq hm (dvd_refl (v₁ m)) hD₁' hcard₁' hm₁' hD₂' hcard₂' hm₂' hBaer'
    · have hy_er : y ∈ (KSet (baerSubplane D₁)).erase 0 :=
        mem_erase.mpr ⟨hy0, hBaer₁' ▸ hy⟩
      apply zmod_eq_of_castHom_two_primes hp₁ hp₂ hne hv₁_eq hp₁_dvd hp₂_dvd
      · rw [← zSq_eq_castHom_zSq_self hm hp₁_dvd hD₂' hcard₂' hm₂' y,
          ← zSq_eq_castHom_zSq_self hm hp₁_dvd hD₁' hcard₁' hm₁' y]
        exact hz_prime hp₁ hp₁_dvd y hy_er
      · rw [← zSq_eq_castHom_zSq_self hm hp₂_dvd hD₂' hcard₂' hm₂' y,
          ← zSq_eq_castHom_zSq_self hm hp₂_dvd hD₁' hcard₁' hm₁' y]
        exact hz_prime hp₂ hp₂_dvd y hy_er
  -- Step 5: Apply unconditional two-prime squarefree sign rigidity to (D₁', D₂')
  obtain ⟨s, _, hs_eq⟩ := two_prime_v₁_sign_rigidity hm hp₁ hp₂ hne hv₁_eq
    hD₁' hcard₁' hm₁' hD₂' hcard₂' hm₂' hBaer' hz_all
  -- Step 6: Compose the dilations to obtain dilateFst u D₂ = D₁
  refine ⟨(s * u₁)⁻¹ * u₂, ?_⟩
  rw [dilateFst_mul, ← hs_eq, ← dilateFst_mul, ← dilateFst_mul, mul_assoc,
    inv_mul_cancel, dilateFst_one]

/-! ## Section 3: Pure Linear-System Reduction (Part B) -/

/-- **End-to-End Two-Prime Equivalence Directly from the `⟨k⟩`-Orbit Linear System**:
Derives the per-set hypotheses of `two_prime_v₁_equiv_of_rank_one` directly from
`second_moment_k_orbit_homogeneous` and `second_moment_k_orbit_mod_three`, taking only purely
linear-algebraic facts about the `⟨k⟩`-orbit second-moment matrices built from `D₀ = baerSubplane D₁`:
- For every prime `p ∣ v₁(m)` with `p ≠ 3`, every equivariant solution (satisfying period closure
  `((k²)^(L y_r)) * x y_r = x y_r` on `Y_reps`) of the `⟨k⟩`-orbit homogeneous linear system mod
  `p ^ (v₁ m).factorization p` is a scalar multiple of a fixed normalized vector `v_rep p` with
  `v_rep p (y₀ p) = 1`;
- Whenever `3 ∣ v₁(m)`, the `⟨k⟩`-orbit inhomogeneous mod-3 linear system has at most one solution
  on `Y_reps`.

Works uniformly for `k = p₀` on prime powers `m = p₀^r₀` (matching `certify_next_layer.c` and
`probe_large_powers.c`) as well as for `k = m` (matching `rank_survey_200.c`). -/
@[category API, AMS 5 11]
theorem two_prime_v₁_equiv_of_k_orbit_linear_system {m p₁ p₂ k : ℕ} (hm3 : 3 ≤ m)
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) (hv₁_eq : v₁ m = p₁ * p₂)
    {D₁ D₂ : Finset (ZMod (v₁ m) × ZMod (v₂ m))}
    (hD₁ : IsProdPDS D₁) (hcard₁ : D₁.card = m ^ 2 + 1)
    (hm₁ : ∀ x y, (x, y) ∈ D₁ → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D₁)
    (hD₂ : IsProdPDS D₂) (hcard₂ : D₂.card = m ^ 2 + 1)
    (hm₂ : ∀ x y, (x, y) ∈ D₂ → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D₂)
    (hBaer : baerSubplane D₂ = baerSubplane D₁)
    (hk₁ : Nat.Coprime k (v₁ m)) (hk₂ : Nat.Coprime k (v₂ m))
    (hk₁_fix : ∀ x y, (x, y) ∈ D₁ → ((k : ZMod (v₁ m)) * x, (k : ZMod (v₂ m)) * y) ∈ D₁)
    (hk₂_fix : ∀ x y, (x, y) ∈ D₂ → ((k : ZMod (v₁ m)) * x, (k : ZMod (v₂ m)) * y) ∈ D₂)
    {Y_reps : Finset (ZMod (v₂ m))} {L : ZMod (v₂ m) → ℕ}
    (hreps : IsGeneralOrbitReps k ((KSet (baerSubplane D₁)).erase 0) Y_reps L)
    (hL_period : ∀ y_r ∈ Y_reps, (k : ZMod (v₂ m)) ^ (L y_r) * y_r = y_r)
    (v_rep : ∀ p ∈ (v₁ m).primeFactors, p ≠ 3 → ZMod (v₂ m) → ZMod (p ^ (v₁ m).factorization p))
    (y₀ : ∀ p ∈ (v₁ m).primeFactors, p ≠ 3 → ZMod (v₂ m))
    (hy₀_mem : ∀ p (hp : p ∈ (v₁ m).primeFactors) (hp3 : p ≠ 3), y₀ p hp hp3 ∈ Y_reps)
    (hy₀_pos : ∀ p (hp : p ∈ (v₁ m).primeFactors) (hp3 : p ≠ 3), 0 < L (y₀ p hp hp3))
    (hv_norm : ∀ p (hp : p ∈ (v₁ m).primeFactors) (hp3 : p ≠ 3), v_rep p hp hp3 (y₀ p hp hp3) = 1)
    (hrank1 : ∀ p (hp : p ∈ (v₁ m).primeFactors) (hp3 : p ≠ 3),
      ∀ x : ZMod (v₂ m) → ZMod (p ^ (v₁ m).factorization p),
        (∀ y_r ∈ Y_reps,
          ((k : ZMod (p ^ (v₁ m).factorization p)) ^ 2) ^ (L y_r) * x y_r = x y_r) →
        (∀ d : ZMod (v₂ m), d ≠ 0 →
          ∑ y_r ∈ Y_reps,
            x y_r *
              (∑ t ∈ Finset.range (L y_r),
                ((k : ZMod (p ^ (v₁ m).factorization p)) ^ 2) ^ t *
                  ((fiberWeight (baerSubplane D₁) ((k : ZMod (v₂ m)) ^ t * y_r + d) +
                    fiberWeight (baerSubplane D₁) ((k : ZMod (v₂ m)) ^ t * y_r - d) : ℕ) :
                    ZMod (p ^ (v₁ m).factorization p))) = 0) →
        ∃ lam : ZMod (p ^ (v₁ m).factorization p),
          ∀ y_r ∈ Y_reps, x y_r = lam * v_rep p hp hp3 y_r)
    (hmod3_uniq : 3 ∣ v₁ m →
      ∀ x₁ x₂ : ZMod (v₂ m) → ZMod 3,
        (∀ d : ZMod (v₂ m), d ≠ 0 →
          ∑ y_r ∈ Y_reps,
            x₁ y_r *
              (∑ t ∈ Finset.range (L y_r),
                ((fiberWeight (baerSubplane D₁) ((k : ZMod (v₂ m)) ^ t * y_r + d) +
                  fiberWeight (baerSubplane D₁) ((k : ZMod (v₂ m)) ^ t * y_r - d) : ℕ) : ZMod 3)) =
            1 - ((fiberWeight (baerSubplane D₁) d + fiberWeight (baerSubplane D₁) (-d) : ℕ) :
              ZMod 3)) →
        (∀ d : ZMod (v₂ m), d ≠ 0 →
          ∑ y_r ∈ Y_reps,
            x₂ y_r *
              (∑ t ∈ Finset.range (L y_r),
                ((fiberWeight (baerSubplane D₁) ((k : ZMod (v₂ m)) ^ t * y_r + d) +
                  fiberWeight (baerSubplane D₁) ((k : ZMod (v₂ m)) ^ t * y_r - d) : ℕ) : ZMod 3)) =
            1 - ((fiberWeight (baerSubplane D₁) d + fiberWeight (baerSubplane D₁) (-d) : ℕ) :
              ZMod 3)) →
        ∀ y_r ∈ Y_reps, x₂ y_r = x₁ y_r) :
    ∃ u : (ZMod (v₁ m))ˣ, dilateFst u D₂ = D₁ := by
  have hm : 1 ≤ m := by omega
  -- Extend each orbit-representative generator v_rep p to all of K(D₀) \ {0} via k²-equivariance
  let v : ∀ p ∈ (v₁ m).primeFactors, p ≠ 3 → ZMod (v₂ m) → ZMod (p ^ (v₁ m).factorization p) :=
    fun p hp hp3 y =>
      if hy : y ∈ (KSet (baerSubplane D₁)).erase 0 then
        let pt := Classical.choose (hreps.2 y hy)
        ((k : ZMod (p ^ (v₁ m).factorization p)) ^ 2) ^ pt.2 * v_rep p hp hp3 pt.1
      else 0
  have hy₀ : ∀ p (hp : p ∈ (v₁ m).primeFactors) (hp3 : p ≠ 3),
      y₀ p hp hp3 ∈ (KSet (baerSubplane D₁)).erase 0 := by
    intro p hp hp3
    simpa [pow_zero, one_mul] using
      hreps.1 (y₀ p hp hp3) (hy₀_mem p hp hp3) 0 (hy₀_pos p hp hp3)
  have hv_norm_ext : ∀ p (hp : p ∈ (v₁ m).primeFactors) (hp3 : p ≠ 3),
      v p hp hp3 (y₀ p hp hp3) = 1 := by
    intro p hp hp3
    have hy := hy₀ p hp hp3
    have hpt : Classical.choose (hreps.2 (y₀ p hp hp3) hy) = (y₀ p hp hp3, 0) :=
      ((Classical.choose_spec (hreps.2 (y₀ p hp hp3) hy)).2 (y₀ p hp hp3, 0)
        ⟨hy₀_mem p hp hp3, hy₀_pos p hp hp3, by simp⟩).symm
    simp only [v, dif_pos hy, hpt, pow_zero, one_mul, hv_norm p hp hp3]
  -- Helper: derive the per-set span property from second_moment_k_orbit_homogeneous + hrank1
  have hderive_span : ∀ (D : Finset (ZMod (v₁ m) × ZMod (v₂ m))) (hD : IsProdPDS D)
      (hcard : D.card = m ^ 2 + 1)
      (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
      (hk_fix : ∀ x y, (x, y) ∈ D → ((k : ZMod (v₁ m)) * x, (k : ZMod (v₂ m)) * y) ∈ D)
      (hB : baerSubplane D = baerSubplane D₁),
      ∀ p (hp : p ∈ (v₁ m).primeFactors) (hp3 : p ≠ 3),
        ∃ lam : ZMod (p ^ (v₁ m).factorization p),
          ∀ (hdvd : p ^ (v₁ m).factorization p ∣ v₁ m),
            ∀ y ∈ (KSet (baerSubplane D₁)).erase 0,
              zSq hm hdvd hD hcard hm_fix y = lam * v p hp hp3 y := by
    intro D hD hcard hm_fix hk_fix hB p hp hp3
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ v₁ m := Nat.dvd_of_mem_primeFactors hp
    have hq_dvd : p ^ (v₁ m).factorization p ∣ v₁ m := Nat.ordProj_dvd (v₁ m) p
    have hp_odd : Odd p := Odd.of_dvd_nat (odd_v₁ m) hp_dvd
    have hp_ne2 : p ≠ 2 := by intro h2; subst h2; exact (Nat.not_odd_iff_even.mpr even_two) hp_odd
    have hcop6 : Nat.Coprime 6 (p ^ (v₁ m).factorization p) := by
      have hc2 : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp_prime).mpr hp_ne2.symm
      have hc3 : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp_prime).mpr hp3.symm
      have hc6 : Nat.Coprime 6 p := by
        simpa [show (6 : ℕ) = 2 * 3 by decide] using hc2.mul_left hc3
      exact hc6.pow_right _
    have hper : ∀ y_r ∈ Y_reps,
        ((k : ZMod (p ^ (v₁ m).factorization p)) ^ 2) ^ (L y_r) *
          zSq hm hq_dvd hD hcard hm_fix y_r = zSq hm hq_dvd hD hcard hm_fix y_r := by
      intro y_r hy_r
      rw [← zSq_mul_k_pow hm hq_dvd hD hcard hm_fix hk₁ hk₂ hk_fix (L y_r) y_r,
        hL_period y_r hy_r]
    have hsys : ∀ d : ZMod (v₂ m), d ≠ 0 →
        ∑ y_r ∈ Y_reps,
          zSq hm hq_dvd hD hcard hm_fix y_r *
            (∑ t ∈ Finset.range (L y_r),
              ((k : ZMod (p ^ (v₁ m).factorization p)) ^ 2) ^ t *
                ((fiberWeight (baerSubplane D₁) ((k : ZMod (v₂ m)) ^ t * y_r + d) +
                  fiberWeight (baerSubplane D₁) ((k : ZMod (v₂ m)) ^ t * y_r - d) : ℕ) :
                  ZMod (p ^ (v₁ m).factorization p))) = 0 := by
      intro d hd
      have hhom := second_moment_k_orbit_homogeneous hm hq_dvd hcop6 hD hcard hm_fix
        hk₁ hk₂ hk_fix (hB.symm ▸ hreps) hd
      simpa only [hB] using hhom
    obtain ⟨lam, hlam⟩ := hrank1 p hp hp3 (zSq hm hq_dvd hD hcard hm_fix) hper hsys
    refine ⟨lam, fun hdvd y hy => ?_⟩
    set pt := Classical.choose (hreps.2 y hy)
    have hpt_spec := (Classical.choose_spec (hreps.2 y hy)).1
    have hpt_mem : pt.1 ∈ Y_reps := hpt_spec.1
    have hpt_eq : (k : ZMod (v₂ m)) ^ pt.2 * pt.1 = y := hpt_spec.2.2
    calc zSq hm hdvd hD hcard hm_fix y
        = zSq hm hq_dvd hD hcard hm_fix ((k : ZMod (v₂ m)) ^ pt.2 * pt.1) := by rw [hpt_eq]
      _ = ((k : ZMod (p ^ (v₁ m).factorization p)) ^ 2) ^ pt.2 *
            zSq hm hq_dvd hD hcard hm_fix pt.1 :=
          zSq_mul_k_pow hm hq_dvd hD hcard hm_fix hk₁ hk₂ hk_fix pt.2 pt.1
      _ = ((k : ZMod (p ^ (v₁ m).factorization p)) ^ 2) ^ pt.2 *
            (lam * v_rep p hp hp3 pt.1) := by rw [hlam pt.1 hpt_mem]
      _ = lam * (((k : ZMod (p ^ (v₁ m).factorization p)) ^ 2) ^ pt.2 *
            v_rep p hp hp3 pt.1) := by ring
      _ = lam * v p hp hp3 y := by simp only [v, dif_pos hy, pt]
  -- Extract lam₁, lam₂ and span proofs for D₁ and D₂
  let lam₁ : ∀ p ∈ (v₁ m).primeFactors, p ≠ 3 → ZMod (p ^ (v₁ m).factorization p) :=
    fun p hp hp3 => Classical.choose (hderive_span D₁ hD₁ hcard₁ hm₁ hk₁_fix rfl p hp hp3)
  let lam₂ : ∀ p ∈ (v₁ m).primeFactors, p ≠ 3 → ZMod (p ^ (v₁ m).factorization p) :=
    fun p hp hp3 => Classical.choose (hderive_span D₂ hD₂ hcard₂ hm₂ hk₂_fix hBaer p hp hp3)
  have hspan₁ : ∀ p (hp : p ∈ (v₁ m).primeFactors) (hp3 : p ≠ 3)
      (hdvd : p ^ (v₁ m).factorization p ∣ v₁ m), ∀ y ∈ (KSet (baerSubplane D₁)).erase 0,
        zSq hm hdvd hD₁ hcard₁ hm₁ y = lam₁ p hp hp3 * v p hp hp3 y :=
    fun p hp hp3 hdvd y hy =>
      Classical.choose_spec (hderive_span D₁ hD₁ hcard₁ hm₁ hk₁_fix rfl p hp hp3) hdvd y hy
  have hspan₂ : ∀ p (hp : p ∈ (v₁ m).primeFactors) (hp3 : p ≠ 3)
      (hdvd : p ^ (v₁ m).factorization p ∣ v₁ m), ∀ y ∈ (KSet (baerSubplane D₁)).erase 0,
        zSq hm hdvd hD₂ hcard₂ hm₂ y = lam₂ p hp hp3 * v p hp hp3 y :=
    fun p hp hp3 hdvd y hy =>
      Classical.choose_spec (hderive_span D₂ hD₂ hcard₂ hm₂ hk₂_fix hBaer p hp hp3) hdvd y hy
  -- Derive mod-3 agreement on all of KSet (baerSubplane D₁) from second_moment_k_orbit_mod_three
  have h3 : ∀ (h3_dvd : 3 ∣ v₁ m), ∀ y ∈ KSet (baerSubplane D₁),
      zSq hm h3_dvd hD₂ hcard₂ hm₂ y = zSq hm h3_dvd hD₁ hcard₁ hm₁ y := by
    intro h3_dvd y hy
    by_cases hy0 : y = 0
    · subst hy0
      exact zSq_zero_eq hm h3_dvd hD₁ hcard₁ hm₁ hD₂ hcard₂ hm₂ hBaer
    · have hm_mod3 : m % 3 = 2 := (three_dvd_v₁_iff m hm).mp h3_dvd
      have hk_cop3 : Nat.Coprime k 3 := hk₁.coprime_dvd_right h3_dvd
      have hk3 : (k : ZMod 3) ^ 2 = 1 := by
        have hk_ne0 : (k : ZMod 3) ≠ 0 := by
          intro h0
          have h3k : 3 ∣ k := (ZMod.natCast_eq_zero_iff k 3).mp h0
          have h31 : 3 ∣ 1 := hk_cop3.gcd_eq_one ▸ Nat.dvd_gcd h3k (dvd_refl 3)
          exact (by decide : ¬ (3 ∣ 1)) h31
        generalize (k : ZMod 3) = z at hk_ne0 ⊢
        fin_cases z
        · exact (hk_ne0 rfl).elim
        · decide
        · decide
      have hsys₁ : ∀ d : ZMod (v₂ m), d ≠ 0 →
          ∑ y_r ∈ Y_reps,
            zSq hm h3_dvd hD₁ hcard₁ hm₁ y_r *
              (∑ t ∈ Finset.range (L y_r),
                ((fiberWeight (baerSubplane D₁) ((k : ZMod (v₂ m)) ^ t * y_r + d) +
                  fiberWeight (baerSubplane D₁) ((k : ZMod (v₂ m)) ^ t * y_r - d) : ℕ) :
                  ZMod 3)) =
            1 - ((fiberWeight (baerSubplane D₁) d + fiberWeight (baerSubplane D₁) (-d) : ℕ) :
              ZMod 3) :=
        fun d hd => second_moment_k_orbit_mod_three hm hm_mod3 hk3 hD₁ hcard₁ hm₁
          hk₁ hk₂ hk₁_fix hreps hd
      have hsys₂ : ∀ d : ZMod (v₂ m), d ≠ 0 →
          ∑ y_r ∈ Y_reps,
            zSq hm h3_dvd hD₂ hcard₂ hm₂ y_r *
              (∑ t ∈ Finset.range (L y_r),
                ((fiberWeight (baerSubplane D₁) ((k : ZMod (v₂ m)) ^ t * y_r + d) +
                  fiberWeight (baerSubplane D₁) ((k : ZMod (v₂ m)) ^ t * y_r - d) : ℕ) :
                  ZMod 3)) =
            1 - ((fiberWeight (baerSubplane D₁) d + fiberWeight (baerSubplane D₁) (-d) : ℕ) :
              ZMod 3) := by
        intro d hd
        have h := second_moment_k_orbit_mod_three hm hm_mod3 hk3 hD₂ hcard₂ hm₂
          hk₁ hk₂ hk₂_fix (hBaer.symm ▸ hreps) hd
        simpa only [hBaer] using h
      have hreps_eq := hmod3_uniq h3_dvd (zSq hm h3_dvd hD₁ hcard₁ hm₁)
        (zSq hm h3_dvd hD₂ hcard₂ hm₂) hsys₁ hsys₂
      have hy_er : y ∈ (KSet (baerSubplane D₁)).erase 0 := mem_erase.mpr ⟨hy0, hy⟩
      set pt := Classical.choose (hreps.2 y hy_er)
      have hpt_spec := (Classical.choose_spec (hreps.2 y hy_er)).1
      have hpt_mem : pt.1 ∈ Y_reps := hpt_spec.1
      have hpt_eq : (k : ZMod (v₂ m)) ^ pt.2 * pt.1 = y := hpt_spec.2.2
      rw [← hpt_eq, zSq_mul_k_pow hm h3_dvd hD₂ hcard₂ hm₂ hk₁ hk₂ hk₂_fix pt.2 pt.1,
        zSq_mul_k_pow hm h3_dvd hD₁ hcard₁ hm₁ hk₁ hk₂ hk₁_fix pt.2 pt.1,
        hk3, one_pow, one_mul, one_mul, hreps_eq pt.1 hpt_mem]
  -- Conclude via Part A (`two_prime_v₁_equiv_of_rank_one`)
  exact two_prime_v₁_equiv_of_rank_one hm3 hp₁ hp₂ hne hv₁_eq
    hD₁ hcard₁ hm₁ hD₂ hcard₂ hm₂ hBaer v y₀ hy₀ hv_norm_ext lam₁ lam₂ hspan₁ hspan₂ h3

end SquareOrderPlanes
