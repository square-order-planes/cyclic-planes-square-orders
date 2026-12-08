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

public import FormalConjectures.ErdosProblems.SquareOrderPlanes
public import FormalConjecturesUtil

/-!
# End-to-End Prime-`v₁` Equivalence from the `⟨k⟩`-Orbit Linear System

This module provides the prime-`v₁` counterpart of `two_prime_v₁_equiv_of_k_orbit_linear_system`
(in `SquareOrderTwoPrimeEquiv.lean`): when `m ≥ 3` and `v₁(m) = m² - m + 1` is prime (as in
`m ∈ {625, 729, 961}`, as well as `m ∈ {4, 7, 9, 13, 16, 25, 81, 169, 289, 343}`), any two
`k`-fixed `m`-fixed cyclic product planar difference sets `D₁, D₂` of order `m²` sharing the same
Baer subplane `D₀ = baerSubplane D₁` are equivalent by an explicit first-coordinate dilation
`dilateFst u D₂ = D₁`, assuming only that the `⟨k⟩`-orbit homogeneous second-moment linear system
modulo `v₁(m)` on `D₀` has a 1-dimensional solution space (`corank = 1`).
-/

@[expose] public section

namespace SquareOrderPlanes

open Finset

/-- **End-to-End Prime-`v₁` Equivalence Directly from the `⟨k⟩`-Orbit Linear System**:
Derives the per-set span hypotheses of `prime_v₁_equiv_of_rank_one` directly from
`second_moment_k_orbit_homogeneous`, taking only the pure linear-algebraic rank-1 condition
on the `⟨k⟩`-orbit homogeneous second-moment system modulo the prime `v₁(m)` built from
`D₀ = baerSubplane D₁`.

Works uniformly for `k = p₀` on prime powers `m = p₀ ^ r₀` (Remark 5.6 / Corollary 6.4 of the
paper) as well as for `k = m`. -/
@[category API, AMS 5 11]
theorem prime_v₁_equiv_of_k_orbit_linear_system {m k : ℕ} (hm3 : 3 ≤ m)
    (hprime : (v₁ m).Prime)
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
    (v_rep : ZMod (v₂ m) → ZMod (v₁ m)) (y₀ : ZMod (v₂ m))
    (hy₀_mem : y₀ ∈ Y_reps) (hy₀_pos : 0 < L y₀) (hv_norm : v_rep y₀ = 1)
    (hrank1 : ∀ x : ZMod (v₂ m) → ZMod (v₁ m),
      (∀ y_r ∈ Y_reps, ((k : ZMod (v₁ m)) ^ 2) ^ (L y_r) * x y_r = x y_r) →
      (∀ d : ZMod (v₂ m), d ≠ 0 →
        ∑ y_r ∈ Y_reps,
          x y_r *
            (∑ t ∈ Finset.range (L y_r),
              ((k : ZMod (v₁ m)) ^ 2) ^ t *
                ((fiberWeight (baerSubplane D₁) ((k : ZMod (v₂ m)) ^ t * y_r + d) +
                  fiberWeight (baerSubplane D₁) ((k : ZMod (v₂ m)) ^ t * y_r - d) : ℕ) :
                  ZMod (v₁ m))) = 0) →
      ∃ lam : ZMod (v₁ m), ∀ y_r ∈ Y_reps, x y_r = lam * v_rep y_r) :
    ∃ u : (ZMod (v₁ m))ˣ, dilateFst u D₂ = D₁ := by
  have hm : 1 ≤ m := by omega
  have hv₁_gt3 : 3 < v₁ m := by
    unfold v₁
    have hsq : m ^ 2 = m * m := sq m
    have h3m : 3 * m ≤ m * m := Nat.mul_le_mul_right m hm3
    omega
  have hv₁_ne2 : v₁ m ≠ 2 := by omega
  have hv₁_ne3 : v₁ m ≠ 3 := by omega
  have hcop6 : Nat.Coprime 6 (v₁ m) := by
    have hc2 : Nat.Coprime 2 (v₁ m) := (Nat.coprime_primes Nat.prime_two hprime).mpr hv₁_ne2.symm
    have hc3 : Nat.Coprime 3 (v₁ m) := (Nat.coprime_primes Nat.prime_three hprime).mpr hv₁_ne3.symm
    simpa [show (6 : ℕ) = 2 * 3 by decide] using hc2.mul_left hc3
  let v : ZMod (v₂ m) → ZMod (v₁ m) := fun y =>
    if hy : y ∈ (KSet (baerSubplane D₁)).erase 0 then
      let pt := Classical.choose (hreps.2 y hy)
      ((k : ZMod (v₁ m)) ^ 2) ^ pt.2 * v_rep pt.1
    else 0
  have hy₀ : y₀ ∈ (KSet (baerSubplane D₁)).erase 0 := by
    simpa [pow_zero, one_mul] using hreps.1 y₀ hy₀_mem 0 hy₀_pos
  have hv_norm_ext : v y₀ = 1 := by
    have hpt : Classical.choose (hreps.2 y₀ hy₀) = (y₀, 0) :=
      ((Classical.choose_spec (hreps.2 y₀ hy₀)).2 (y₀, 0) ⟨hy₀_mem, hy₀_pos, by simp⟩).symm
    simp only [v, dif_pos hy₀, hpt, pow_zero, one_mul, hv_norm]
  have hderive : ∀ (D : Finset (ZMod (v₁ m) × ZMod (v₂ m))) (hD : IsProdPDS D)
      (hcard : D.card = m ^ 2 + 1)
      (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
      (hk_fix : ∀ x y, (x, y) ∈ D → ((k : ZMod (v₁ m)) * x, (k : ZMod (v₂ m)) * y) ∈ D)
      (hB : baerSubplane D = baerSubplane D₁),
      ∃ lam : ZMod (v₁ m), ∀ y ∈ (KSet (baerSubplane D₁)).erase 0,
        zSq hm (dvd_refl (v₁ m)) hD hcard hm_fix y = lam * v y := by
    intro D hD hcard hm_fix hk_fix hB
    have hper : ∀ y_r ∈ Y_reps,
        ((k : ZMod (v₁ m)) ^ 2) ^ (L y_r) * zSq hm (dvd_refl (v₁ m)) hD hcard hm_fix y_r =
          zSq hm (dvd_refl (v₁ m)) hD hcard hm_fix y_r := by
      intro y_r hy_r
      rw [← zSq_mul_k_pow hm (dvd_refl (v₁ m)) hD hcard hm_fix hk₁ hk₂ hk_fix (L y_r) y_r,
        hL_period y_r hy_r]
    have hsys : ∀ d : ZMod (v₂ m), d ≠ 0 →
        ∑ y_r ∈ Y_reps,
          zSq hm (dvd_refl (v₁ m)) hD hcard hm_fix y_r *
            (∑ t ∈ Finset.range (L y_r),
              ((k : ZMod (v₁ m)) ^ 2) ^ t *
                ((fiberWeight (baerSubplane D₁) ((k : ZMod (v₂ m)) ^ t * y_r + d) +
                  fiberWeight (baerSubplane D₁) ((k : ZMod (v₂ m)) ^ t * y_r - d) : ℕ) :
                  ZMod (v₁ m))) = 0 := by
      intro d hd
      have hhom := second_moment_k_orbit_homogeneous hm (dvd_refl (v₁ m)) hcop6 hD hcard hm_fix
        hk₁ hk₂ hk_fix (hB.symm ▸ hreps) hd
      simpa only [hB] using hhom
    obtain ⟨lam, hlam⟩ := hrank1 (zSq hm (dvd_refl (v₁ m)) hD hcard hm_fix) hper hsys
    refine ⟨lam, fun y hy => ?_⟩
    set pt := Classical.choose (hreps.2 y hy)
    have hpt_spec := (Classical.choose_spec (hreps.2 y hy)).1
    have hpt_mem : pt.1 ∈ Y_reps := hpt_spec.1
    have hpt_eq : (k : ZMod (v₂ m)) ^ pt.2 * pt.1 = y := hpt_spec.2.2
    calc zSq hm (dvd_refl (v₁ m)) hD hcard hm_fix y
        = zSq hm (dvd_refl (v₁ m)) hD hcard hm_fix ((k : ZMod (v₂ m)) ^ pt.2 * pt.1) := by
          rw [hpt_eq]
      _ = ((k : ZMod (v₁ m)) ^ 2) ^ pt.2 *
            zSq hm (dvd_refl (v₁ m)) hD hcard hm_fix pt.1 :=
          zSq_mul_k_pow hm (dvd_refl (v₁ m)) hD hcard hm_fix hk₁ hk₂ hk_fix pt.2 pt.1
      _ = ((k : ZMod (v₁ m)) ^ 2) ^ pt.2 * (lam * v_rep pt.1) := by rw [hlam pt.1 hpt_mem]
      _ = lam * (((k : ZMod (v₁ m)) ^ 2) ^ pt.2 * v_rep pt.1) := by ring
      _ = lam * v y := by simp only [v, dif_pos hy, pt]
  obtain ⟨lam₁, hspan₁⟩ := hderive D₁ hD₁ hcard₁ hm₁ hk₁_fix rfl
  obtain ⟨lam₂, hspan₂⟩ := hderive D₂ hD₂ hcard₂ hm₂ hk₂_fix hBaer
  exact prime_v₁_equiv_of_rank_one hm3 hprime hD₁ hcard₁ hm₁ hD₂ hcard₂ hm₂ hBaer
    v y₀ hy₀ hv_norm_ext lam₁ lam₂ hspan₁ hspan₂

end SquareOrderPlanes
