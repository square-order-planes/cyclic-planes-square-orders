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

public import FormalConjectures.ErdosProblems.ScratchSize4
public import FormalConjecturesUtil

/-!
# Mathematical Core of the Second-Moment Classification for Square-Order Cyclic Projective Planes

This module formalizes the mathematical core of `research/SQUARES_PROOF.md` in Lean 4,
unconditionally from the definition of a cyclic planar difference set `Scratch329.IsZModPDS`:

1. **Arithmetic & CRT Decomposition**: For any `m ≥ 1`, `V m = (m^2)^2 + m^2 + 1 = v₁ m * v₂ m`
   with `v₁ m = m^2 - m + 1`, `v₂ m = m^2 + m + 1`, `Nat.Coprime (v₁ m) (v₂ m)`, `m^3 ≡ -1 [MOD v₁]`,
   `m^3 ≡ 1 [MOD v₂]`, `3 ∣ v₁ m ↔ m % 3 = 2` (and `v₁ m % 9 = 3`), and the ring isomorphism
   `ZMod (V m) ≃+* ZMod (v₁ m) × ZMod (v₂ m)`.
2. **Multiplier Theorem & Fixed-Translate Pinning (Corrected Huang–Schmidt Lemma 12)**:
   Every cyclic PDS of order `m^2` admits a translate fixed by every divisor of `m^2` (via
   `SidonSize4.zmodPDS_canonical_translate`). Whenever its Baer subplane is equivalent to a
   `p₀`-fixed PDS `D₀`, we prove `p₀ * g = g` (correcting the `g = 0` slip in Huang–Schmidt
   Lemma 12 when `p₀ ≡ 1 [MOD 3]`) and construct an equivalent `p₀`-fixed PDS with Baer subplane
   equal to `D₀`.
3. **Bruck's Baer-Subplane Decomposition (Huang–Schmidt Results 6–10, Lemma 14, & Orbit Lemma)**:
   Baer subplane `IsZModPDS (baerSubplane D)` of size `m + 1` (Result 6), graph function `f_D`
   (Result 7), equivariance and evenness `f_D (-x) = f_D x` (Result 8), necessary and sufficient
   difference characterization (Result 9), range `K(D̄)` of size `(v₁ - 1)/2` and 2-to-1 property
   (Result 10), special orbit `f_D (±v₁/3) = 0` when `m % 3 = 2` (Lemma 14), and exact orbit
   sizes under `⟨m⟩` (Lemma 2.2).
4. **Second-Moment Linear System (Master Equation, Mod `p^e` Homogeneous, Mod `3` Inhomogeneous,
   and Orbit Reduction)**: Exact cross-term cancellation from `f_D (-x) = f_D x`, exact RHS
   evaluation via `∑ r^2`, homogeneous system mod any `M ∣ v₁ m` with `Nat.Coprime 6 M`,
   inhomogeneous system mod `3` when `m % 3 = 2`, and `⟨m⟩`-orbit reduction.
5. **Exact Kernel Elimination over `ZMod (p^e)`, Lossless CRT Dilation Normalization, and
   Residual Sign Symmetry**: Exactness of unit-pivot elimination over `ZMod (p^e)` (Lemma 4.1),
   lossless simultaneous normalization `λ_p = 1` for all `p > 3` via CRT (Theorem 4.2(1)), and
   exact residual stabilizer count `2 ^ (ω(v₁) - 1)` (Theorem 4.2(2)).
6. **Exact Soundness & Completeness of Backtracking Pruning**: Every pruning check in
   `certify_squares.py` / `certify_q64.py` (`check_and_add`) is strictly necessary for a valid PDS.
7. **Generalization Theory (`p₀`-Invariant Reduction, Even-Power Square-Matrix Collapse, and
   Prime-`v₁` Rigidity)**: General `⟨k⟩`-orbit reduction of the second-moment linear system,
   unconditional Baer-subplane avoidance `H ∩ K(D₀) = ∅` and identical zero-row collapse for even
   prime powers `m = p₀^(2k)`, and prime-`v₁` zero-backtracking uniqueness.
-/

@[expose] public section

namespace SquareOrderPlanes

open Finset

/-! ## Section 1: Elementary Arithmetic and CRT Decomposition -/

/-- The first Bruck factor `v₁(m) = m² - m + 1`. -/
def v₁ (m : ℕ) : ℕ := m ^ 2 - m + 1

/-- The second Bruck factor `v₂(m) = m² + m + 1` (modulus of the order-`m` Baer subplane). -/
def v₂ (m : ℕ) : ℕ := m ^ 2 + m + 1

/-- The full group order `V(m) = (m²)² + m² + 1 = m⁴ + m² + 1` for a plane of order `q = m²`. -/
def V (m : ℕ) : ℕ := (m ^ 2) ^ 2 + m ^ 2 + 1

@[category API, AMS 5 11]
lemma v₁_pos (m : ℕ) : 0 < v₁ m := by
  unfold v₁; omega

@[category API, AMS 5 11]
lemma v₂_pos (m : ℕ) : 0 < v₂ m := by
  unfold v₂; omega

@[category API, AMS 5 11]
lemma V_pos (m : ℕ) : 0 < V m := by
  unfold V; omega

instance instNeZeroV₁ (m : ℕ) : NeZero (v₁ m) := ⟨Nat.ne_of_gt (v₁_pos m)⟩
instance instNeZeroV₂ (m : ℕ) : NeZero (v₂ m) := ⟨Nat.ne_of_gt (v₂_pos m)⟩
instance instNeZeroV (m : ℕ) : NeZero (V m) := ⟨Nat.ne_of_gt (V_pos m)⟩

/-- Factorization `V(m) = v₁(m) * v₂(m)` for all `m ≥ 1`. -/
@[category API, AMS 5 11]
lemma V_eq_v₁_mul_v₂ (m : ℕ) (hm : 1 ≤ m) : V m = v₁ m * v₂ m := by
  unfold V v₁ v₂
  have hle : m ≤ m ^ 2 := by nlinarith
  zify [hle]
  ring

/-- `v₁(m) = m² - m + 1` is always odd. -/
@[category API, AMS 5 11]
lemma odd_v₁ (m : ℕ) : Odd (v₁ m) := by
  unfold v₁
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨2 * k ^ 2 - k, ?_⟩
    have hle1 : k + k ≤ (k + k) ^ 2 := by nlinarith
    have hle2 : k ≤ 2 * k ^ 2 := by nlinarith
    zify [hle1, hle2]
    ring
  · refine ⟨2 * k ^ 2 + k, ?_⟩
    have hle : 2 * k + 1 ≤ (2 * k + 1) ^ 2 := by nlinarith
    zify [hle]
    ring

/-- `v₂(m) = m² + m + 1` is always odd. -/
@[category API, AMS 5 11]
lemma odd_v₂ (m : ℕ) : Odd (v₂ m) := by
  unfold v₂
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨2 * k ^ 2 + k, by ring⟩
  · exact ⟨2 * k ^ 2 + 3 * k + 1, by ring⟩

/-- `Nat.Coprime 2 (v₁ m)` since `v₁ m` is odd. -/
@[category API, AMS 5 11]
lemma coprime_two_v₁ (m : ℕ) : Nat.Coprime 2 (v₁ m) :=
  Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro h
    rcases odd_v₁ m with ⟨k, hk⟩
    omega)

/-- `Nat.Coprime 2 (v₂ m)` since `v₂ m` is odd. -/
@[category API, AMS 5 11]
lemma coprime_two_v₂ (m : ℕ) : Nat.Coprime 2 (v₂ m) :=
  Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro h
    rcases odd_v₂ m with ⟨k, hk⟩
    omega)

/-- In `ZMod n` for odd `n`, `2 * x = 0` implies `x = 0`. -/
@[category API, AMS 5 11]
lemma eq_zero_of_two_mul_eq_zero {n : ℕ} (hodd : Odd n) {x : ZMod n} (hx : 2 * x = 0) :
    x = 0 := by
  have hcop : Nat.Coprime 2 n := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro h; rcases hodd with ⟨k, hk⟩; omega)
  have hinj := SidonSize4.mul_left_injective_zmod hcop
  apply hinj
  simpa using hx

/-- `m` is coprime to `v₁(m) = m² - m + 1` for `m ≥ 1`. -/
@[category API, AMS 5 11]
lemma coprime_m_v₁ (m : ℕ) (hm : 1 ≤ m) : Nat.Coprime m (v₁ m) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd m (v₁ m)
  have hgm : g ∣ m := Nat.gcd_dvd_left m (v₁ m)
  have hgv : g ∣ v₁ m := Nat.gcd_dvd_right m (v₁ m)
  have hle : m ≤ m ^ 2 := by nlinarith
  have h1 : g ∣ m ^ 2 - m := by
    have hmul : m ^ 2 - m = m * (m - 1) := by
      zify [hle, hm]; ring
    rw [hmul]
    exact dvd_mul_of_dvd_left hgm (m - 1)
  have h2 : g ∣ 1 := (Nat.dvd_add_right h1).mp hgv
  exact Nat.eq_one_of_dvd_one h2

/-- `m` is coprime to `v₂(m) = m² + m + 1`. -/
@[category API, AMS 5 11]
lemma coprime_m_v₂ (m : ℕ) : Nat.Coprime m (v₂ m) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd m (v₂ m)
  have hgm : g ∣ m := Nat.gcd_dvd_left m (v₂ m)
  have hgv : g ∣ v₂ m := Nat.gcd_dvd_right m (v₂ m)
  have h1 : g ∣ m ^ 2 + m := by
    have hmul : m ^ 2 + m = m * (m + 1) := by ring
    rw [hmul]
    exact dvd_mul_of_dvd_left hgm (m + 1)
  have h2 : g ∣ 1 := (Nat.dvd_add_right h1).mp hgv
  exact Nat.eq_one_of_dvd_one h2

/-- `v₁(m)` and `v₂(m)` are always coprime for `m ≥ 1`. -/
@[category API, AMS 5 11]
lemma coprime_v₁_v₂ (m : ℕ) (hm : 1 ≤ m) : Nat.Coprime (v₁ m) (v₂ m) := by
  have hdiff : v₂ m = 2 * m + v₁ m := by
    unfold v₁ v₂
    have hle : m ≤ m ^ 2 := by nlinarith
    omega
  rw [hdiff, Nat.coprime_add_self_right]
  exact ((coprime_two_v₁ m).symm.mul_right (coprime_m_v₁ m hm).symm)

/-- `m³ ≡ -1 [MOD v₁(m)]` in `ZMod (v₁ m)`. -/
@[category API, AMS 5 11]
lemma m_cube_mod_v₁ (m : ℕ) (hm : 1 ≤ m) : (m : ZMod (v₁ m)) ^ 3 = -1 := by
  have hle : m ≤ m ^ 2 := by nlinarith
  have hdvd : v₁ m ∣ m ^ 3 + 1 := by
    refine ⟨m + 1, ?_⟩
    unfold v₁
    zify [hle]
    ring
  have h0 : ((m ^ 3 + 1 : ℕ) : ZMod (v₁ m)) = 0 :=
    (ZMod.natCast_eq_zero_iff (m ^ 3 + 1) (v₁ m)).mpr hdvd
  push_cast at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- `m³ ≡ 1 [MOD v₂(m)]` in `ZMod (v₂ m)`. -/
@[category API, AMS 5 11]
lemma m_cube_mod_v₂ (m : ℕ) : (m : ZMod (v₂ m)) ^ 3 = 1 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · change ((0 : ZMod 1) ^ 3) = 1
    exact Subsingleton.elim _ _
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have h1 : 1 ≤ m ^ 3 := one_le_pow₀ hm
    have hdvd : v₂ m ∣ m ^ 3 - 1 := by
      refine ⟨m - 1, ?_⟩
      unfold v₂
      zify [hm, h1]
      ring
    have h0 : ((m ^ 3 - 1 : ℕ) : ZMod (v₂ m)) = 0 :=
      (ZMod.natCast_eq_zero_iff (m ^ 3 - 1) (v₂ m)).mpr hdvd
    rw [Nat.cast_sub h1] at h0
    push_cast at h0
    exact sub_eq_zero.mp h0

/-- `3 ∣ v₁(m) ↔ m % 3 = 2` for `m ≥ 1`. -/
@[category API, AMS 5 11]
lemma three_dvd_v₁_iff (m : ℕ) (hm : 1 ≤ m) : 3 ∣ v₁ m ↔ m % 3 = 2 := by
  unfold v₁
  set q := m / 3
  set r := m % 3
  have hq : m = 3 * q + r := (Nat.div_add_mod m 3).symm
  have hr : r < 3 := Nat.mod_lt m (by omega)
  rw [Nat.dvd_iff_mod_eq_zero, hq]
  interval_cases r
  · have h1 : (3 * q + 0) ^ 2 - (3 * q + 0) + 1 = 3 * (3 * q ^ 2 - q) + 1 := by
      have hle1 : 3 * q + 0 ≤ (3 * q + 0) ^ 2 := by nlinarith
      have hle2 : q ≤ 3 * q ^ 2 := by nlinarith
      zify [hle1, hle2]; ring
    rw [h1]; omega
  · have h1 : (3 * q + 1) ^ 2 - (3 * q + 1) + 1 = 3 * (3 * q ^ 2 + q) + 1 := by
      have hle1 : 3 * q + 1 ≤ (3 * q + 1) ^ 2 := by nlinarith
      zify [hle1]; ring
    rw [h1]; omega
  · have h1 : (3 * q + 2) ^ 2 - (3 * q + 2) + 1 = 3 * (3 * q ^ 2 + 3 * q + 1) := by
      have hle1 : 3 * q + 2 ≤ (3 * q + 2) ^ 2 := by nlinarith
      zify [hle1]; ring
    rw [h1]; omega

/-- Whenever `m % 3 = 2`, we have `v₁(m) % 9 = 3` (so `3 ∥ v₁(m)` and `(v₁(m)/3) % 3 = 1`). -/
@[category API, AMS 5 11]
lemma v₁_mod_nine_of_mod_three_eq_two (m : ℕ) (hm : m % 3 = 2) : v₁ m % 9 = 3 := by
  unfold v₁
  set k := m / 3
  have hm_eq : m = 3 * k + 2 := by omega
  rw [hm_eq]
  have h1 : (3 * k + 2) ^ 2 - (3 * k + 2) + 1 = 9 * (k ^ 2 + k) + 3 := by
    have hle : 3 * k + 2 ≤ (3 * k + 2) ^ 2 := by nlinarith
    zify [hle]; ring
  rw [h1]
  omega

/-- Whenever `m % 3 = 2`, `v₁(m) / 3 ≡ 1 [MOD 3]`. -/
@[category API, AMS 5 11]
lemma v₁_div_three_mod_three (m : ℕ) (hm : m % 3 = 2) : (v₁ m / 3) % 3 = 1 := by
  have h9 := v₁_mod_nine_of_mod_three_eq_two m hm
  omega

/-- For any divisor `M ∣ v₁(m)`, `w = m²` satisfies `w² + w + 1 = 0` in `ZMod M`. -/
@[category API, AMS 5 11]
lemma w_sq_add_w_add_one (m : ℕ) (hm : 1 ≤ m) {M : ℕ} (hM : M ∣ v₁ m) :
    ((m : ZMod M) ^ 2) ^ 2 + (m : ZMod M) ^ 2 + 1 = 0 := by
  have hdvd : M ∣ V m := hM.trans ⟨v₂ m, V_eq_v₁_mul_v₂ m hm⟩
  have h0 : ((V m : ℕ) : ZMod M) = 0 := (ZMod.natCast_eq_zero_iff (V m) M).mpr hdvd
  unfold V at h0
  push_cast at h0
  exact h0

/-- The Chinese Remainder Theorem ring isomorphism `ZMod (V m) ≃+* ZMod (v₁ m) × ZMod (v₂ m)`. -/
noncomputable def crtEquiv (m : ℕ) (hm : 1 ≤ m) :
    ZMod (V m) ≃+* ZMod (v₁ m) × ZMod (v₂ m) :=
  (ZMod.ringEquivCongr (V_eq_v₁_mul_v₂ m hm)).trans (ZMod.chineseRemainder (coprime_v₁_v₂ m hm))

/-- A finite subset `D` of a product `ZMod a × ZMod b` is a planar difference set if every
nonzero element is uniquely represented as `p - q` with distinct `p, q ∈ D`. -/
def IsProdPDS {a b : ℕ} (D : Finset (ZMod a × ZMod b)) : Prop :=
  ∀ d : ZMod a × ZMod b, d ≠ 0 →
    ∃! pq : (ZMod a × ZMod b) × (ZMod a × ZMod b),
      pq.1 ∈ D ∧ pq.2 ∈ D ∧ pq.1 ≠ pq.2 ∧ pq.1 - pq.2 = d

/-- Transferring a PDS along the CRT ring isomorphism preserves `IsZModPDS ↔ IsProdPDS`. -/
@[category API, AMS 5 11]
lemma isZModPDS_iff_crt_isProdPDS {m : ℕ} (hm : 1 ≤ m) (B : Finset (ZMod (V m))) :
    Scratch329.IsZModPDS B ↔ IsProdPDS (B.image (crtEquiv m hm)) := by
  let e := crtEquiv m hm
  constructor
  · intro hB d hd
    have hd' : e.symm d ≠ 0 := by
      intro h0
      exact hd (by simpa [e] using congrArg e h0)
    obtain ⟨⟨a, b⟩, ⟨ha, hb, hab, hdiff⟩, huniq⟩ := hB (e.symm d) hd'
    refine ⟨(e a, e b), ⟨mem_image_of_mem e ha, mem_image_of_mem e hb,
      fun h => hab (e.injective h), ?_⟩, ?_⟩
    · rw [← map_sub, hdiff, e.apply_symm_apply]
    · rintro ⟨x, y⟩ ⟨hx, hy, hxy, hsub⟩
      obtain ⟨a', ha', rfl⟩ := mem_image.mp hx
      obtain ⟨b', hb', rfl⟩ := mem_image.mp hy
      have hab' : a' ≠ b' := fun h => hxy (congrArg e h)
      have hdiff' : a' - b' = e.symm d := by
        apply e.injective
        rw [map_sub, e.apply_symm_apply, hsub]
      have hpair := huniq (a', b') ⟨ha', hb', hab', hdiff'⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      rfl
  · intro hD d hd
    have hd' : e d ≠ 0 := by
      intro h0
      exact hd (e.injective (by simpa using h0))
    obtain ⟨⟨x, y⟩, ⟨hx, hy, hxy, hdiff⟩, huniq⟩ := hD (e d) hd'
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    refine ⟨(a, b), ⟨ha, hb, fun h => hxy (congrArg e h), ?_⟩, ?_⟩
    · apply e.injective; rw [map_sub, hdiff]
    · rintro ⟨a', b'⟩ ⟨ha', hb', hab', hsub⟩
      have hpair := huniq (e a', e b') ⟨mem_image_of_mem e ha', mem_image_of_mem e hb',
        fun h => hab' (e.injective h), by rw [← map_sub, hsub]⟩
      rcases Prod.mk.inj hpair with ⟨h1, h2⟩
      exact Prod.ext (e.injective h1) (e.injective h2)

/-- Scaling a `ZMod` PDS by a coprime residue preserves `IsZModPDS`. -/
@[category API, AMS 5 11]
lemma isZModPDS_dilate {n r : ℕ} (hcop : Nat.Coprime r n) {B : Finset (ZMod n)}
    (hB : Scratch329.IsZModPDS B) :
    Scratch329.IsZModPDS (B.image (fun x => (r : ZMod n) * x)) := by
  have hinj := SidonSize4.mul_left_injective_zmod hcop
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime r n).mpr hcop
  intro d hd
  have hd' : (u⁻¹ : (ZMod n)ˣ) * d ≠ 0 := by
    intro h0
    have h1 := congrArg (fun z => (u : ZMod n) * z) h0
    simp only [mul_zero, ← mul_assoc, Units.mul_inv, one_mul] at h1
    exact hd h1
  obtain ⟨⟨a, b⟩, ⟨ha, hb, hab, hdiff⟩, huniq⟩ := hB ((u⁻¹ : (ZMod n)ˣ) * d) hd'
  refine ⟨((r : ZMod n) * a, (r : ZMod n) * b),
    ⟨mem_image_of_mem _ ha, mem_image_of_mem _ hb, fun h => hab (hinj h), ?_⟩, ?_⟩
  · rw [← mul_sub, hdiff, ← hu, ← mul_assoc, Units.mul_inv, one_mul]
  · rintro ⟨x, y⟩ ⟨hx, hy, hxy, hsub⟩
    obtain ⟨a', ha', rfl⟩ := mem_image.mp hx
    obtain ⟨b', hb', rfl⟩ := mem_image.mp hy
    have hab' : a' ≠ b' := fun h => hxy (by rw [h])
    have hdiff' : a' - b' = (u⁻¹ : (ZMod n)ˣ) * d := by
      have h1 : (u : ZMod n) * (a' - b') = d := by rw [hu, mul_sub, hsub]
      calc a' - b' = (u⁻¹ : (ZMod n)ˣ) * ((u : ZMod n) * (a' - b')) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = (u⁻¹ : (ZMod n)ˣ) * d := by rw [h1]
    have hpair := huniq (a', b') ⟨ha', hb', hab', hdiff'⟩
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    rfl

/-- Applying a unit dilation `(u₁, u₂)` and translation `(g₁, g₂)` to a product PDS preserves
`IsProdPDS`. -/
@[category API, AMS 5 11]
lemma isProdPDS_affine {a b : ℕ} {D : Finset (ZMod a × ZMod b)} (hD : IsProdPDS D)
    (u₁ : (ZMod a)ˣ) (u₂ : (ZMod b)ˣ) (g₁ : ZMod a) (g₂ : ZMod b) :
    IsProdPDS (D.image (fun p => ((u₁ : ZMod a) * p.1 + g₁, (u₂ : ZMod b) * p.2 + g₂))) := by
  let f : ZMod a × ZMod b → ZMod a × ZMod b :=
    fun p => ((u₁ : ZMod a) * p.1 + g₁, (u₂ : ZMod b) * p.2 + g₂)
  have hfinj : Function.Injective f := by
    intro p q h
    have h1 : (u₁ : ZMod a) * p.1 = (u₁ : ZMod a) * q.1 := add_right_cancel (congrArg Prod.fst h)
    have h2 : (u₂ : ZMod b) * p.2 = (u₂ : ZMod b) * q.2 := add_right_cancel (congrArg Prod.snd h)
    have hp1 : p.1 = q.1 := by
      calc p.1 = (u₁⁻¹ : (ZMod a)ˣ) * ((u₁ : ZMod a) * p.1) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = (u₁⁻¹ : (ZMod a)ˣ) * ((u₁ : ZMod a) * q.1) := by rw [h1]
        _ = q.1 := by rw [← mul_assoc, Units.inv_mul, one_mul]
    have hp2 : p.2 = q.2 := by
      calc p.2 = (u₂⁻¹ : (ZMod b)ˣ) * ((u₂ : ZMod b) * p.2) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = (u₂⁻¹ : (ZMod b)ˣ) * ((u₂ : ZMod b) * q.2) := by rw [h2]
        _ = q.2 := by rw [← mul_assoc, Units.inv_mul, one_mul]
    exact Prod.ext hp1 hp2
  intro d hd
  let d' : ZMod a × ZMod b := ((u₁⁻¹ : (ZMod a)ˣ) * d.1, (u₂⁻¹ : (ZMod b)ˣ) * d.2)
  have hd' : d' ≠ 0 := by
    intro h0
    apply hd
    have h1 := congrArg (fun z => (u₁ : ZMod a) * z) (congrArg Prod.fst h0)
    have h2 := congrArg (fun z => (u₂ : ZMod b) * z) (congrArg Prod.snd h0)
    simp only [d', Prod.fst_zero, Prod.snd_zero, mul_zero, ← mul_assoc, Units.mul_inv, one_mul] at h1 h2
    exact Prod.ext h1 h2
  obtain ⟨⟨p, q⟩, ⟨hp, hq, hpq, hdiff⟩, huniq⟩ := hD d' hd'
  refine ⟨(f p, f q), ⟨mem_image_of_mem f hp, mem_image_of_mem f hq,
    fun h => hpq (hfinj h), ?_⟩, ?_⟩
  · apply Prod.ext
    · change ((u₁ : ZMod a) * p.1 + g₁) - ((u₁ : ZMod a) * q.1 + g₁) = d.1
      have h1 : p.1 - q.1 = (u₁⁻¹ : (ZMod a)ˣ) * d.1 := congrArg Prod.fst hdiff
      calc ((u₁ : ZMod a) * p.1 + g₁) - ((u₁ : ZMod a) * q.1 + g₁)
          = (u₁ : ZMod a) * (p.1 - q.1) := by ring
        _ = (u₁ : ZMod a) * ((u₁⁻¹ : (ZMod a)ˣ) * d.1) := by rw [h1]
        _ = d.1 := by rw [← mul_assoc, Units.mul_inv, one_mul]
    · change ((u₂ : ZMod b) * p.2 + g₂) - ((u₂ : ZMod b) * q.2 + g₂) = d.2
      have h2 : p.2 - q.2 = (u₂⁻¹ : (ZMod b)ˣ) * d.2 := congrArg Prod.snd hdiff
      calc ((u₂ : ZMod b) * p.2 + g₂) - ((u₂ : ZMod b) * q.2 + g₂)
          = (u₂ : ZMod b) * (p.2 - q.2) := by ring
        _ = (u₂ : ZMod b) * ((u₂⁻¹ : (ZMod b)ˣ) * d.2) := by rw [h2]
        _ = d.2 := by rw [← mul_assoc, Units.mul_inv, one_mul]
  · rintro ⟨x, y⟩ ⟨hx, hy, hxy, hsub⟩
    obtain ⟨p', hp', rfl⟩ := mem_image.mp hx
    obtain ⟨q', hq', rfl⟩ := mem_image.mp hy
    have hpq' : p' ≠ q' := fun h => hxy (congrArg f h)
    have hdiff' : p' - q' = d' := by
      apply Prod.ext
      · have h1 : (u₁ : ZMod a) * (p'.1 - q'.1) = d.1 := by
          have := congrArg Prod.fst hsub
          dsimp [f] at this
          linear_combination this
        calc p'.1 - q'.1 = (u₁⁻¹ : (ZMod a)ˣ) * ((u₁ : ZMod a) * (p'.1 - q'.1)) := by
              rw [← mul_assoc, Units.inv_mul, one_mul]
          _ = (u₁⁻¹ : (ZMod a)ˣ) * d.1 := by rw [h1]
      · have h2 : (u₂ : ZMod b) * (p'.2 - q'.2) = d.2 := by
          have := congrArg Prod.snd hsub
          dsimp [f] at this
          linear_combination this
        calc p'.2 - q'.2 = (u₂⁻¹ : (ZMod b)ˣ) * ((u₂ : ZMod b) * (p'.2 - q'.2)) := by
              rw [← mul_assoc, Units.inv_mul, one_mul]
          _ = (u₂⁻¹ : (ZMod b)ˣ) * d.2 := by rw [h2]
    have hpair := huniq (p', q') ⟨hp', hq', hpq', hdiff'⟩
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    rfl

/-! ## Section 2: Hall's Multiplier Theorem, Canonical Translate & Corrected Lemma 12 -/

/-- From Hall's First Multiplier Theorem (`SidonSize4.zmodPDS_canonical_translate`), every cyclic
planar difference set of square order `q = m²` (`m ≥ 1`) in `ZMod (V m)` admits a translate whose
CRT image `D ⊆ ZMod (v₁ m) × ZMod (v₂ m)` is fixed by every prime dividing `m` and by `m` itself. -/
@[category API, AMS 5 11]
theorem square_order_canonical_m_fixed {m : ℕ} (hm : 1 ≤ m) {B : Finset (ZMod (V m))}
    (hB : Scratch329.IsZModPDS B) (hcard : B.card = m ^ 2 + 1) :
    ∃ c : ZMod (V m),
      let D := (B.image (· + c)).image (crtEquiv m hm)
      IsProdPDS D ∧
      D.card = m ^ 2 + 1 ∧
      (∀ p : ℕ, p.Prime → p ∣ m →
        ∀ x y, (x, y) ∈ D → ((p : ZMod (v₁ m)) * x, (p : ZMod (v₂ m)) * y) ∈ D) ∧
      (∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D) := by
  have hq : 0 < m ^ 2 := by nlinarith
  obtain ⟨c0, hB₀, hB₀card, hprime, _⟩ :=
    SidonSize4.zmodPDS_canonical_translate (q := m ^ 2) hq (B := B) hB hcard
  let c : ZMod (V m) := c0
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · exact (isZModPDS_iff_crt_isProdPDS hm (B.image (· + c))).mp hB₀
  · rw [Finset.card_image_of_injective _ (crtEquiv m hm).injective]
    exact hB₀card
  · intro p hp hpm x y hxy
    obtain ⟨z, hz, heq⟩ := mem_image.mp hxy
    have hpq : p ∣ m ^ 2 := hpm.trans (dvd_pow_self m (by decide : 2 ≠ 0))
    have hpz : (p : ZMod (V m)) * z ∈ B.image (· + c) := hprime p hp hpq z hz
    have himg : crtEquiv m hm ((p : ZMod (V m)) * z) =
        ((p : ZMod (v₁ m)) * x, (p : ZMod (v₂ m)) * y) := by
      rw [map_mul, map_natCast, heq]
      rfl
    rw [← himg]
    exact mem_image_of_mem _ hpz
  · intro x y hxy
    obtain ⟨z, hz, heq⟩ := mem_image.mp hxy
    have hmz : (m : ZMod (V m)) * z ∈ B.image (· + c) :=
      SidonSize4.zmodPDS_canonical_dvd_mul hprime (by omega : 0 < m)
        (dvd_pow_self m (by decide : 2 ≠ 0)) z hz
    have himg : crtEquiv m hm ((m : ZMod (V m)) * z) =
        ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) := by
      rw [map_mul, map_natCast, heq]
      rfl
    rw [← himg]
    exact mem_image_of_mem _ hmz

/-- A planar difference set of cardinality at least `2` has no nontrivial additive period. -/
@[category API, AMS 5 11]
lemma isZModPDS_no_nontrivial_period {n : ℕ} {D₀ : Finset (ZMod n)}
    (hD₀ : Scratch329.IsZModPDS D₀) (hcard : 2 ≤ D₀.card) {h : ZMod n}
    (hper : D₀.image (· + h) = D₀) : h = 0 := by
  by_contra hne
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < D₀.card)
  have ha' : a + h ∈ D₀ := by rw [← hper]; exact mem_image_of_mem _ ha
  have hb' : b + h ∈ D₀ := by rw [← hper]; exact mem_image_of_mem _ hb
  have h1 : (a + h) - a = h := by ring
  have h2 : (b + h) - b = h := by ring
  have hneq : a + h ≠ b + h := fun heq => hab (add_right_cancel heq)
  exact SidonSize4.isZModPDS_no_collision hD₀ ha' ha hb' hb (h1.trans h2.symm)
    (by rw [h1]; exact hne) hneq

/-- The Baer subplane slice `D ∩ ({0} × ZMod (v₂ m))` projected to `ZMod (v₂ m)`. -/
def baerSubplane {m : ℕ} (D : Finset (ZMod (v₁ m) × ZMod (v₂ m))) : Finset (ZMod (v₂ m)) :=
  (D.filter (fun p => p.1 = 0)).image Prod.snd

@[category API, AMS 5 11]
lemma mem_baerSubplane {m : ℕ} {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))} {y : ZMod (v₂ m)} :
    y ∈ baerSubplane D ↔ (0, y) ∈ D := by
  unfold baerSubplane
  simp only [mem_image, mem_filter, Prod.exists]
  constructor
  · rintro ⟨x, y', ⟨hmem, rfl⟩, rfl⟩; exact hmem
  · intro h; exact ⟨0, y, ⟨h, rfl⟩, rfl⟩

/-- **Corrected Huang–Schmidt Lemma 12 (`SQUARES_PROOF.md`, Lemma 2.1)**:
Suppose `D` is a `p₀`-fixed product PDS whose Baer subplane `D̄` is equivalent to a `p₀`-fixed
PDS `D₀` of size `≥ 2` in `ZMod (v₂ m)` via `(r, g)`. Then `p₀ * g = g` (without falsely assuming
`g = 0` when `p₀ ≡ 1 [MOD 3]`), and the equivalent PDS `D' = {(x, r * y + g) | (x, y) ∈ D}` is
still `p₀`-fixed and satisfies `baerSubplane D' = D₀`. -/
@[category API, AMS 5 11]
theorem pin_baer_subplane {m p₀ r : ℕ}
    {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))} {D₀ : Finset (ZMod (v₂ m))}
    (hD : IsProdPDS D)
    (hDp : ∀ x y, (x, y) ∈ D → ((p₀ : ZMod (v₁ m)) * x, (p₀ : ZMod (v₂ m)) * y) ∈ D)
    (hp₀_cop : Nat.Coprime p₀ (v₂ m))
    (hD₀ : Scratch329.IsZModPDS D₀) (hD₀_card : 2 ≤ D₀.card)
    (hD₀p : ∀ y ∈ D₀, (p₀ : ZMod (v₂ m)) * y ∈ D₀)
    (hr : Nat.Coprime r (v₂ m)) {g : ZMod (v₂ m)}
    (heq : (baerSubplane D).image (fun y => (r : ZMod (v₂ m)) * y + g) = D₀) :
    (p₀ : ZMod (v₂ m)) * g = g ∧
    (let D' := D.image (fun p => (p.1, (r : ZMod (v₂ m)) * p.2 + g))
     IsProdPDS D' ∧
     D'.card = D.card ∧
     (∀ x y, (x, y) ∈ D' → ((p₀ : ZMod (v₁ m)) * x, (p₀ : ZMod (v₂ m)) * y) ∈ D') ∧
     baerSubplane D' = D₀) := by
  have hp₀_inj : Function.Injective (fun y : ZMod (v₂ m) => (p₀ : ZMod (v₂ m)) * y) :=
    SidonSize4.mul_left_injective_zmod hp₀_cop
  have hDbp : ∀ y ∈ baerSubplane D, (p₀ : ZMod (v₂ m)) * y ∈ baerSubplane D := by
    intro y hy
    rw [mem_baerSubplane] at hy ⊢
    have := hDp 0 y hy
    simpa using this
  have hDb_img : (baerSubplane D).image (fun y => (p₀ : ZMod (v₂ m)) * y) = baerSubplane D := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      exact hDbp y hy
    · rw [Finset.card_image_of_injective _ hp₀_inj]
  have hD₀_img : D₀.image (fun y => (p₀ : ZMod (v₂ m)) * y) = D₀ := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      exact hD₀p y hy
    · rw [Finset.card_image_of_injective _ hp₀_inj]
  have hper : D₀.image (· + ((p₀ : ZMod (v₂ m)) * g - g)) = D₀ := by
    apply Finset.ext
    intro z
    constructor
    · intro hz
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
      rw [← heq] at hw
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hw
      have hy_pre : y ∈ (baerSubplane D).image (fun u => (p₀ : ZMod (v₂ m)) * u) := by
        rwa [hDb_img]
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hy_pre
      have hu_mem : (r : ZMod (v₂ m)) * u + g ∈ D₀ := by
        rw [← heq]; exact mem_image_of_mem _ hu
      have hpu := hD₀p _ hu_mem
      have hcalc : (r : ZMod (v₂ m)) * ((p₀ : ZMod (v₂ m)) * u) + g +
          ((p₀ : ZMod (v₂ m)) * g - g) =
          (p₀ : ZMod (v₂ m)) * ((r : ZMod (v₂ m)) * u + g) := by ring
      rw [hcalc]
      exact hpu
    · intro hz
      have hz' : z ∈ D₀.image (fun w => (p₀ : ZMod (v₂ m)) * w) := by rwa [hD₀_img]
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hz'
      rw [← heq] at hw
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hw
      have hpu_mem : (p₀ : ZMod (v₂ m)) * u ∈ baerSubplane D := hDbp u hu
      have hw2 : (r : ZMod (v₂ m)) * ((p₀ : ZMod (v₂ m)) * u) + g ∈ D₀ := by
        rw [← heq]; exact mem_image_of_mem _ hpu_mem
      refine mem_image.mpr ⟨(r : ZMod (v₂ m)) * ((p₀ : ZMod (v₂ m)) * u) + g, hw2, ?_⟩
      ring
  have hpg_sub : (p₀ : ZMod (v₂ m)) * g - g = 0 :=
    isZModPDS_no_nontrivial_period hD₀ hD₀_card hper
  have hpg : (p₀ : ZMod (v₂ m)) * g = g := sub_eq_zero.mp hpg_sub
  obtain ⟨u₂, hu₂⟩ := (ZMod.isUnit_iff_coprime r (v₂ m)).mpr hr
  have hr_inj : Function.Injective (fun p : ZMod (v₁ m) × ZMod (v₂ m) =>
      (p.1, (r : ZMod (v₂ m)) * p.2 + g)) := by
    intro p q h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext h1 (SidonSize4.mul_left_injective_zmod hr (add_right_cancel h2))
  refine ⟨hpg, ?_, ?_, ?_, ?_⟩
  · have haff := isProdPDS_affine hD 1 u₂ 0 g
    simpa [hu₂] using haff
  · exact Finset.card_image_of_injective _ hr_inj
  · intro x y hxy
    obtain ⟨⟨x₀, y₀⟩, hmem, heq'⟩ := mem_image.mp hxy
    rcases Prod.mk.inj heq' with ⟨rfl, rfl⟩
    have hpmem := hDp x₀ y₀ hmem
    refine mem_image.mpr ⟨((p₀ : ZMod (v₁ m)) * x₀, (p₀ : ZMod (v₂ m)) * y₀), hpmem, ?_⟩
    dsimp only
    refine Prod.ext rfl ?_
    calc (r : ZMod (v₂ m)) * ((p₀ : ZMod (v₂ m)) * y₀) + g
        = (r : ZMod (v₂ m)) * ((p₀ : ZMod (v₂ m)) * y₀) + (p₀ : ZMod (v₂ m)) * g := by rw [hpg]
      _ = (p₀ : ZMod (v₂ m)) * ((r : ZMod (v₂ m)) * y₀ + g) := by ring
  · apply Finset.ext
    intro y
    rw [mem_baerSubplane, mem_image, ← heq, mem_image]
    constructor
    · rintro ⟨⟨x₀, y₀⟩, hmem, hxy⟩
      rcases Prod.mk.inj hxy with ⟨hx0, hy0⟩
      subst hx0
      exact ⟨y₀, mem_baerSubplane.mpr hmem, hy0⟩
    · rintro ⟨y₀, hy₀, rfl⟩
      exact ⟨(0, y₀), mem_baerSubplane.mp hy₀, rfl⟩

/-! ## Section 3: Bruck's Baer-Subplane Decomposition (Huang–Schmidt Results 6–10 & Lemma 14) -/

/-- If `D` is `m`-fixed in `ZMod (v₁ m) × ZMod (v₂ m)`, then `D` is fixed by the involution
`(x, y) ↦ (-x, y)` (coming from the multiplier `m³`). -/
@[category API, AMS 5 11]
lemma mem_neg_fst_of_mul_m {m : ℕ} (hm : 1 ≤ m) {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))}
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
    {x : ZMod (v₁ m)} {y : ZMod (v₂ m)} (hxy : (x, y) ∈ D) :
    (-x, y) ∈ D := by
  have h1 := hm_fix x y hxy
  have h2 := hm_fix _ _ h1
  have h3 := hm_fix _ _ h2
  have hx : (m : ZMod (v₁ m)) * ((m : ZMod (v₁ m)) * ((m : ZMod (v₁ m)) * x)) = -x := by
    have : (m : ZMod (v₁ m)) * ((m : ZMod (v₁ m)) * ((m : ZMod (v₁ m)) * x)) =
        (m : ZMod (v₁ m)) ^ 3 * x := by ring
    rw [this, m_cube_mod_v₁ m hm, neg_one_mul]
  have hy : (m : ZMod (v₂ m)) * ((m : ZMod (v₂ m)) * ((m : ZMod (v₂ m)) * y)) = y := by
    have : (m : ZMod (v₂ m)) * ((m : ZMod (v₂ m)) * ((m : ZMod (v₂ m)) * y)) =
        (m : ZMod (v₂ m)) ^ 3 * y := by ring
    rw [this, m_cube_mod_v₂ m, one_mul]
  rwa [hx, hy] at h3

/-- **Bruck's Result 6 (Huang–Schmidt Result 6)**: For any `m`-fixed product PDS `D` in
`ZMod (v₁ m) × ZMod (v₂ m)` (`m ≥ 1`), the Baer subplane `baerSubplane D` is a cyclic planar
difference set of order `m` in `ZMod (v₂ m)` of cardinality `m + 1`. -/
@[category API, AMS 5 11]
theorem bruck_result6 {m : ℕ} (hm : 1 ≤ m) {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))}
    (hD : IsProdPDS D)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D) :
    Scratch329.IsZModPDS (baerSubplane D) ∧ (baerSubplane D).card = m + 1 := by
  have hPDS : Scratch329.IsZModPDS (baerSubplane D) := by
    intro d hd
    have hd0 : ((0 : ZMod (v₁ m)), d) ≠ 0 := fun h => hd (congrArg Prod.snd h)
    obtain ⟨⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩, ⟨hp, hq, hpq, hdiff⟩, huniq⟩ := hD (0, d) hd0
    dsimp only at hp hq hpq hdiff
    have hp' : (-p1, p2) ∈ D := mem_neg_fst_of_mul_m hm hm_fix hp
    have hq' : (-q1, q2) ∈ D := mem_neg_fst_of_mul_m hm hm_fix hq
    have hpq' : (-p1, p2) ≠ (-q1, q2) := by
      intro h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact hpq (Prod.ext (neg_inj.mp h1) h2)
    have hdiff1 : p1 - q1 = 0 := congrArg Prod.fst hdiff
    have hdiff2 : p2 - q2 = d := congrArg Prod.snd hdiff
    have hdiff' : (-p1, p2) - (-q1, q2) = (0, d) := by
      apply Prod.ext
      · change -p1 - (-q1) = 0; linear_combination -hdiff1
      · exact hdiff2
    have hsame := huniq ((-p1, p2), (-q1, q2)) ⟨hp', hq', hpq', hdiff'⟩
    have hp1_neg : -p1 = p1 := congrArg (fun z => z.1.1) hsame
    have hq1_neg : -q1 = q1 := congrArg (fun z => z.2.1) hsame
    have hp1 : p1 = 0 := eq_zero_of_two_mul_eq_zero (odd_v₁ m) (by linear_combination -hp1_neg)
    have hq1 : q1 = 0 := eq_zero_of_two_mul_eq_zero (odd_v₁ m) (by linear_combination -hq1_neg)
    have hp_mem : p2 ∈ baerSubplane D := mem_baerSubplane.mpr (by rw [← hp1]; exact hp)
    have hq_mem : q2 ∈ baerSubplane D := mem_baerSubplane.mpr (by rw [← hq1]; exact hq)
    have hpq2 : p2 ≠ q2 := fun h => hpq (Prod.ext (hp1.trans hq1.symm) h)
    refine ⟨(p2, q2), ⟨hp_mem, hq_mem, hpq2, hdiff2⟩, ?_⟩
    rintro ⟨y₁, y₂⟩ ⟨hy₁, hy₂, hy12, hydiff⟩
    have hpair := huniq ((0, y₁), (0, y₂))
      ⟨mem_baerSubplane.mp hy₁, mem_baerSubplane.mp hy₂,
        fun h => hy12 (congrArg Prod.snd h), Prod.ext (sub_self 0) hydiff⟩
    exact Prod.ext (congrArg (fun z => z.1.2) hpair) (congrArg (fun z => z.2.2) hpair)
  have hv₂_gt1 : 1 < v₂ m := by unfold v₂; nlinarith
  have h1ne0 : (1 : ZMod (v₂ m)) ≠ 0 := by
    intro h
    have := congrArg ZMod.val h
    rw [ZMod.val_one'' (by omega), ZMod.val_zero] at this
    omega
  obtain ⟨⟨y₁, _⟩, ⟨hy₁, _, _, _⟩, _⟩ := hPDS 1 h1ne0
  have hpos : 1 ≤ (baerSubplane D).card := Finset.card_pos.mpr ⟨y₁, hy₁⟩
  exact ⟨hPDS, SidonSize4.zmodPDS_card_eq_succ (q := m) hPDS hpos⟩

/-- **Bruck's Result 7 (Huang–Schmidt Result 7)**: Every nonzero coset `{x} × ZMod (v₂ m)`
(`x ≠ 0`) meets an `m`-fixed product PDS `D` of size `m² + 1` in a **unique** point `(x, y)`. -/
@[category API, AMS 5 11]
theorem bruck_result7_unique {m : ℕ} (hm : 1 ≤ m) {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))}
    (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D) :
    ∀ x : ZMod (v₁ m), x ≠ 0 → ∃! y : ZMod (v₂ m), (x, y) ∈ D := by
  obtain ⟨hBaer, hBaerCard⟩ := bruck_result6 hm hD hm_fix
  have huniq : ∀ x : ZMod (v₁ m), x ≠ 0 → ∀ y₁ y₂ : ZMod (v₂ m),
      (x, y₁) ∈ D → (x, y₂) ∈ D → y₁ = y₂ := by
    intro x hx y₁ y₂ h1 h2
    by_contra hne
    have hdiff_ne : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨⟨a, b⟩, ⟨ha, hb, hab, hab_diff⟩, _⟩ := hBaer (y₁ - y₂) hdiff_ne
    have haD : (0, a) ∈ D := mem_baerSubplane.mp ha
    have hbD : (0, b) ∈ D := mem_baerSubplane.mp hb
    have hcoll_ne : ((0 : ZMod (v₁ m)), y₁ - y₂) ≠ 0 := fun h => hdiff_ne (congrArg Prod.snd h)
    obtain ⟨_, _, hu⟩ := hD (0, y₁ - y₂) hcoll_ne
    have hp1 := hu ((x, y₁), (x, y₂))
      ⟨h1, h2, fun h => hne (congrArg Prod.snd h), Prod.ext (sub_self x) rfl⟩
    have hp2 := hu ((0, a), (0, b))
      ⟨haD, hbD, fun h => hab (congrArg Prod.snd h), Prod.ext (sub_self 0) hab_diff⟩
    exact hx (congrArg (fun z => z.1.1) (hp1.trans hp2.symm))
  set D_zero := D.filter (fun p => p.1 = 0)
  set D_off := D.filter (fun p => p.1 ≠ 0)
  have hD_zero_card : D_zero.card = m + 1 := by
    have hinj : Set.InjOn Prod.snd (D_zero : Set (ZMod (v₁ m) × ZMod (v₂ m))) := by
      intro p hp q hq heq
      have hp0 : p.1 = 0 := (mem_filter.mp hp).2
      have hq0 : q.1 = 0 := (mem_filter.mp hq).2
      exact Prod.ext (hp0.trans hq0.symm) heq
    rw [← Finset.card_image_of_injOn hinj]
    exact hBaerCard
  have hsplit : D_zero.card + D_off.card = D.card := by
    have hdisj : Disjoint D_zero D_off := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact (mem_filter.mp hp2).2 (mem_filter.mp hp1).2
    have hunion : D_zero ∪ D_off = D := by
      apply Finset.ext; intro p
      simp only [D_zero, D_off, mem_union, mem_filter]
      by_cases hp : p.1 = 0 <;> simp [hp]
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hD_off_card : D_off.card = v₁ m - 1 := by
    rw [hD_zero_card, hcard] at hsplit
    have hv₁ : v₁ m - 1 = m ^ 2 - m := by unfold v₁; omega
    rw [hv₁]
    have hle : m ≤ m ^ 2 := by nlinarith
    omega
  have hfst_inj : Set.InjOn Prod.fst (D_off : Set (ZMod (v₁ m) × ZMod (v₂ m))) := by
    rintro ⟨px, py⟩ hp ⟨qx, qy⟩ hq heq
    dsimp only at heq
    subst heq
    have hp_mem : (px, py) ∈ D := (mem_filter.mp hp).1
    have hp_nz : px ≠ 0 := (mem_filter.mp hp).2
    have hq_mem : (px, qy) ∈ D := (mem_filter.mp hq).1
    exact Prod.ext rfl (huniq px hp_nz py qy hp_mem hq_mem)
  have hsub : D_off.image Prod.fst ⊆ (Finset.univ : Finset (ZMod (v₁ m))).erase 0 := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact mem_erase.mpr ⟨(mem_filter.mp hp).2, mem_univ _⟩
  have htarget_card : ((Finset.univ : Finset (ZMod (v₁ m))).erase 0).card = v₁ m - 1 := by
    rw [Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ, ZMod.card]
  have himg_eq : D_off.image Prod.fst = (Finset.univ : Finset (ZMod (v₁ m))).erase 0 := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injOn hfst_inj, hD_off_card, htarget_card]
  intro x hx
  have hx_mem : x ∈ D_off.image Prod.fst := by
    rw [himg_eq]; exact mem_erase.mpr ⟨hx, mem_univ x⟩
  obtain ⟨⟨x', y⟩, hmem, hfst⟩ := mem_image.mp hx_mem
  dsimp only at hfst
  subst hfst
  exact ⟨y, (mem_filter.mp hmem).1, fun y' hy' => huniq x' hx y' y hy' (mem_filter.mp hmem).1⟩

/-- The Bruck graph function `f_D : ZMod (v₁ m) → ZMod (v₂ m)` for an `m`-fixed product PDS `D`
(returning the unique `y` with `(x, y) ∈ D` for `x ≠ 0`, and `0` for `x = 0`). -/
noncomputable def graphFun {m : ℕ} (hm : 1 ≤ m) {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))}
    (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
    (x : ZMod (v₁ m)) : ZMod (v₂ m) :=
  if hx : x = 0 then 0 else Classical.choose (bruck_result7_unique hm hD hcard hm_fix x hx)

@[category API, AMS 5 11]
lemma graphFun_mem {m : ℕ} (hm : 1 ≤ m) {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))}
    (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
    {x : ZMod (v₁ m)} (hx : x ≠ 0) :
    (x, graphFun hm hD hcard hm_fix x) ∈ D := by
  unfold graphFun
  rw [dif_neg hx]
  exact (Classical.choose_spec (bruck_result7_unique hm hD hcard hm_fix x hx)).1

@[category API, AMS 5 11]
lemma mem_iff_eq_graphFun {m : ℕ} (hm : 1 ≤ m) {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))}
    (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
    {x : ZMod (v₁ m)} (hx : x ≠ 0) (y : ZMod (v₂ m)) :
    (x, y) ∈ D ↔ y = graphFun hm hD hcard hm_fix x := by
  constructor
  · intro hxy
    unfold graphFun
    rw [dif_neg hx]
    exact (Classical.choose_spec (bruck_result7_unique hm hD hcard hm_fix x hx)).2 y hxy
  · rintro rfl
    exact graphFun_mem hm hD hcard hm_fix hx

/-- **Bruck's Result 8 (Multiplier Equivariance)**: If `k` fixes `D` and `Nat.Coprime k (v₁ m)`,
then `f_D (k * x) = k * f_D x` for all `x ≠ 0`. -/
@[category API, AMS 5 11]
theorem bruck_result8_mul {m k : ℕ} (hm : 1 ≤ m) {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))}
    (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
    (hk_cop : Nat.Coprime k (v₁ m))
    (hk_fix : ∀ x y, (x, y) ∈ D → ((k : ZMod (v₁ m)) * x, (k : ZMod (v₂ m)) * y) ∈ D)
    {x : ZMod (v₁ m)} (hx : x ≠ 0) :
    graphFun hm hD hcard hm_fix ((k : ZMod (v₁ m)) * x) =
      (k : ZMod (v₂ m)) * graphFun hm hD hcard hm_fix x := by
  have hkx : (k : ZMod (v₁ m)) * x ≠ 0 := by
    intro h0
    exact hx (SidonSize4.mul_left_injective_zmod hk_cop (by simpa using h0))
  have hmem := hk_fix x (graphFun hm hD hcard hm_fix x) (graphFun_mem hm hD hcard hm_fix hx)
  exact ((mem_iff_eq_graphFun hm hD hcard hm_fix hkx _).mp hmem).symm

/-- **Bruck's Result 8 (Specialization to `k = m`)**: `f_D (m * x) = m * f_D x` for all `x ≠ 0`. -/
@[category API, AMS 5 11]
theorem bruck_result8_mul_m {m : ℕ} (hm : 1 ≤ m) {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))}
    (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
    {x : ZMod (v₁ m)} (hx : x ≠ 0) :
    graphFun hm hD hcard hm_fix ((m : ZMod (v₁ m)) * x) =
      (m : ZMod (v₂ m)) * graphFun hm hD hcard hm_fix x :=
  bruck_result8_mul hm hD hcard hm_fix (coprime_m_v₁ m hm) hm_fix hx

/-- **Bruck's Result 8 (Evenness `f_D (-x) = f_D x`)**: Because `D` is `m`-fixed (hence
`m³`-fixed, and `m³ ≡ -1 [MOD v₁]`, `m³ ≡ 1 [MOD v₂]`), `f_D (-x) = f_D x` for all `x ≠ 0`. -/
@[category API, AMS 5 11]
theorem bruck_result8_neg {m : ℕ} (hm : 1 ≤ m) {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))}
    (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
    {x : ZMod (v₁ m)} (hx : x ≠ 0) :
    graphFun hm hD hcard hm_fix (-x) = graphFun hm hD hcard hm_fix x := by
  have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
  have hmem := mem_neg_fst_of_mul_m hm hm_fix (graphFun_mem hm hD hcard hm_fix hx)
  exact ((mem_iff_eq_graphFun hm hD hcard hm_fix hnx _).mp hmem).symm

/-- Reconstructs the Bruck graph set `({0} × D₀) ∪ {(x, f x) | x ≠ 0}` from a Baer subplane `D₀`
and a function `f : ZMod (v₁ m) → ZMod (v₂ m)`. -/
def mkBruckSet {m : ℕ} (D₀ : Finset (ZMod (v₂ m))) (f : ZMod (v₁ m) → ZMod (v₂ m)) :
    Finset (ZMod (v₁ m) × ZMod (v₂ m)) :=
  D₀.image (fun y => ((0 : ZMod (v₁ m)), y)) ∪
    ((Finset.univ : Finset (ZMod (v₁ m))).erase 0).image (fun x => (x, f x))

@[category API, AMS 5 11]
lemma mem_mkBruckSet {m : ℕ} {D₀ : Finset (ZMod (v₂ m))} {f : ZMod (v₁ m) → ZMod (v₂ m)}
    {p : ZMod (v₁ m) × ZMod (v₂ m)} :
    p ∈ mkBruckSet D₀ f ↔ (p.1 = 0 ∧ p.2 ∈ D₀) ∨ (p.1 ≠ 0 ∧ p.2 = f p.1) := by
  rcases p with ⟨x, y⟩
  unfold mkBruckSet
  simp only [mem_union, mem_image, mem_erase, mem_univ, and_true, Prod.mk.injEq]
  constructor
  · rintro (⟨y', hy', h0, rfl⟩ | ⟨x', hx', rfl, rfl⟩)
    · exact Or.inl ⟨h0.symm, hy'⟩
    · exact Or.inr ⟨hx', rfl⟩
  · rintro (⟨rfl, hy⟩ | ⟨hx, rfl⟩)
    · exact Or.inl ⟨y, hy, rfl, rfl⟩
    · exact Or.inr ⟨x, hx, rfl, rfl⟩

/-- Every `m`-fixed product PDS `D` equals `mkBruckSet (baerSubplane D) (graphFun ...)`. -/
@[category API, AMS 5 11]
lemma eq_mkBruckSet {m : ℕ} (hm : 1 ≤ m) {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))}
    (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D) :
    D = mkBruckSet (baerSubplane D) (graphFun hm hD hcard hm_fix) := by
  apply Finset.ext
  rintro ⟨x, y⟩
  rw [mem_mkBruckSet]
  by_cases hx : x = 0
  · subst hx
    simp [mem_baerSubplane]
  · simp [hx, mem_iff_eq_graphFun hm hD hcard hm_fix hx]

/-- **Bruck's Result 9 (Necessary and Sufficient Characterization)**:
Given a planar difference set `D₀` of order `m` in `ZMod (v₂ m)` (`|D₀| = m + 1`) and a function
`f : ZMod (v₁ m) → ZMod (v₂ m)`, the set `D = mkBruckSet D₀ f` is a product PDS in
`ZMod (v₁ m) × ZMod (v₂ m)` **if and only if** for every `d₁ ≠ 0` in `ZMod (v₁ m)`:
1. (Type A vs. Type B) `∀ a ∈ D₀, ∀ b ∈ D₀, f d₁ - a ≠ b - f (-d₁)`;
2. (Type C distinctness) `∀ u₁ u₂ ≠ 0, u₁ ≠ -d₁ → u₂ ≠ -d₁ → f (u₁ + d₁) - f u₁ = f (u₂ + d₁) - f u₂ → u₁ = u₂`;
3. (Type C vs. Type A) `∀ u ≠ 0, u ≠ -d₁ → ∀ a ∈ D₀, f (u + d₁) - f u ≠ f d₁ - a`;
4. (Type C vs. Type B) `∀ u ≠ 0, u ≠ -d₁ → ∀ a ∈ D₀, f (u + d₁) - f u ≠ a - f (-d₁)`. -/
@[category API, AMS 5 11]
theorem bruck_result9_iff {m : ℕ} (hm : 1 ≤ m)
    {D₀ : Finset (ZMod (v₂ m))} (hD₀ : Scratch329.IsZModPDS D₀) (hD₀_card : D₀.card = m + 1)
    (f : ZMod (v₁ m) → ZMod (v₂ m)) :
    IsProdPDS (mkBruckSet D₀ f) ↔
      ∀ d₁ : ZMod (v₁ m), d₁ ≠ 0 →
        (∀ a ∈ D₀, ∀ b ∈ D₀, f d₁ - a ≠ b - f (-d₁)) ∧
        (∀ u₁ u₂ : ZMod (v₁ m), u₁ ≠ 0 → u₁ ≠ -d₁ → u₂ ≠ 0 → u₂ ≠ -d₁ →
          f (u₁ + d₁) - f u₁ = f (u₂ + d₁) - f u₂ → u₁ = u₂) ∧
        (∀ u : ZMod (v₁ m), u ≠ 0 → u ≠ -d₁ → ∀ a ∈ D₀, f (u + d₁) - f u ≠ f d₁ - a) ∧
        (∀ u : ZMod (v₁ m), u ≠ 0 → u ≠ -d₁ → ∀ a ∈ D₀, f (u + d₁) - f u ≠ a - f (-d₁)) := by
  let D := mkBruckSet D₀ f
  constructor
  · intro hD d₁ hd₁
    have hnd₁ : -d₁ ≠ 0 := neg_ne_zero.mpr hd₁
    have hmem_d₁ : (d₁, f d₁) ∈ D := mem_mkBruckSet.mpr (Or.inr ⟨hd₁, rfl⟩)
    have hmem_nd₁ : (-d₁, f (-d₁)) ∈ D := mem_mkBruckSet.mpr (Or.inr ⟨hnd₁, rfl⟩)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha b hb heq
      have hnz : (d₁, f d₁ - a) ≠ 0 := fun h => hd₁ (congrArg Prod.fst h)
      obtain ⟨_, _, hu⟩ := hD (d₁, f d₁ - a) hnz
      have h1 := hu ((d₁, f d₁), (0, a))
        ⟨hmem_d₁, mem_mkBruckSet.mpr (Or.inl ⟨rfl, ha⟩),
          fun h => hd₁ (congrArg Prod.fst h), Prod.ext (sub_zero d₁) rfl⟩
      have h2 := hu ((0, b), (-d₁, f (-d₁)))
        ⟨mem_mkBruckSet.mpr (Or.inl ⟨rfl, hb⟩), hmem_nd₁,
          fun h => hnd₁ (congrArg Prod.fst h).symm,
          Prod.ext (show (0 : ZMod (v₁ m)) - (-d₁) = d₁ by ring) heq.symm⟩
      exact hd₁ (congrArg (fun z => z.1.1) (h1.trans h2.symm))
    · intro u₁ u₂ hu₁ hu₁' hu₂ hu₂' heq
      have hu₁d : u₁ + d₁ ≠ 0 := fun h => hu₁' (eq_neg_of_add_eq_zero_left h)
      have hu₂d : u₂ + d₁ ≠ 0 := fun h => hu₂' (eq_neg_of_add_eq_zero_left h)
      have hnz : (d₁, f (u₁ + d₁) - f u₁) ≠ 0 := fun h => hd₁ (congrArg Prod.fst h)
      obtain ⟨_, _, hu⟩ := hD (d₁, f (u₁ + d₁) - f u₁) hnz
      have h1 := hu ((u₁ + d₁, f (u₁ + d₁)), (u₁, f u₁))
        ⟨mem_mkBruckSet.mpr (Or.inr ⟨hu₁d, rfl⟩), mem_mkBruckSet.mpr (Or.inr ⟨hu₁, rfl⟩),
          fun h => hd₁ (by have := congrArg Prod.fst h; linear_combination this),
          Prod.ext (show u₁ + d₁ - u₁ = d₁ by ring) rfl⟩
      have h2 := hu ((u₂ + d₁, f (u₂ + d₁)), (u₂, f u₂))
        ⟨mem_mkBruckSet.mpr (Or.inr ⟨hu₂d, rfl⟩), mem_mkBruckSet.mpr (Or.inr ⟨hu₂, rfl⟩),
          fun h => hd₁ (by have := congrArg Prod.fst h; linear_combination this),
          Prod.ext (show u₂ + d₁ - u₂ = d₁ by ring) heq.symm⟩
      exact congrArg (fun z => z.2.1) (h1.trans h2.symm)
    · intro u hu hu' a ha heq
      have hud : u + d₁ ≠ 0 := fun h => hu' (eq_neg_of_add_eq_zero_left h)
      have hnz : (d₁, f d₁ - a) ≠ 0 := fun h => hd₁ (congrArg Prod.fst h)
      obtain ⟨_, _, huniq⟩ := hD (d₁, f d₁ - a) hnz
      have h1 := huniq ((u + d₁, f (u + d₁)), (u, f u))
        ⟨mem_mkBruckSet.mpr (Or.inr ⟨hud, rfl⟩), mem_mkBruckSet.mpr (Or.inr ⟨hu, rfl⟩),
          fun h => hd₁ (by have := congrArg Prod.fst h; linear_combination this),
          Prod.ext (show u + d₁ - u = d₁ by ring) heq⟩
      have h2 := huniq ((d₁, f d₁), (0, a))
        ⟨hmem_d₁, mem_mkBruckSet.mpr (Or.inl ⟨rfl, ha⟩),
          fun h => hd₁ (congrArg Prod.fst h), Prod.ext (sub_zero d₁) rfl⟩
      exact hu (congrArg (fun z => z.2.1) (h1.trans h2.symm))
    · intro u hu hu' a ha heq
      have hud : u + d₁ ≠ 0 := fun h => hu' (eq_neg_of_add_eq_zero_left h)
      have hnz : (d₁, a - f (-d₁)) ≠ 0 := fun h => hd₁ (congrArg Prod.fst h)
      obtain ⟨_, _, huniq⟩ := hD (d₁, a - f (-d₁)) hnz
      have h1 := huniq ((u + d₁, f (u + d₁)), (u, f u))
        ⟨mem_mkBruckSet.mpr (Or.inr ⟨hud, rfl⟩), mem_mkBruckSet.mpr (Or.inr ⟨hu, rfl⟩),
          fun h => hd₁ (by have := congrArg Prod.fst h; linear_combination this),
          Prod.ext (show u + d₁ - u = d₁ by ring) heq⟩
      have h2 := huniq ((0, a), (-d₁, f (-d₁)))
        ⟨mem_mkBruckSet.mpr (Or.inl ⟨rfl, ha⟩), hmem_nd₁,
          fun h => hnd₁ (congrArg Prod.fst h).symm,
          Prod.ext (show (0 : ZMod (v₁ m)) - (-d₁) = d₁ by ring) rfl⟩
      exact hud (congrArg (fun z => z.1.1) (h1.trans h2.symm))
  · intro hcond d hd
    rcases d with ⟨d₁, d₂⟩
    by_cases hd₁ : d₁ = 0
    · subst hd₁
      have hd₂ : d₂ ≠ 0 := fun h => hd (Prod.ext rfl h)
      obtain ⟨⟨a, b⟩, ⟨ha, hb, hab, hab_diff⟩, huniq⟩ := hD₀ d₂ hd₂
      refine ⟨((0, a), (0, b)),
        ⟨mem_mkBruckSet.mpr (Or.inl ⟨rfl, ha⟩), mem_mkBruckSet.mpr (Or.inl ⟨rfl, hb⟩),
          fun h => hab (congrArg Prod.snd h), Prod.ext (sub_self 0) hab_diff⟩, ?_⟩
      rintro ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ ⟨h1, h2, h12, hsub⟩
      dsimp only at h1 h2 h12 hsub
      have hx12 : x₁ = x₂ := sub_eq_zero.mp (congrArg Prod.fst hsub)
      subst hx12
      rcases mem_mkBruckSet.mp h1 with ⟨rfl, hy₁⟩ | ⟨hx₁, hy₁f⟩
      · rcases mem_mkBruckSet.mp h2 with ⟨_, hy₂⟩ | ⟨hx0, _⟩
        · have hy12 : y₁ ≠ y₂ := fun h => h12 (Prod.ext rfl h)
          have hpair := huniq (y₁, y₂) ⟨hy₁, hy₂, hy12, congrArg Prod.snd hsub⟩
          rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          rfl
        · exact (hx0 rfl).elim
      · rcases mem_mkBruckSet.mp h2 with ⟨hx0, _⟩ | ⟨_, hy₂f⟩
        · exact (hx₁ hx0).elim
        · exfalso; exact h12 (Prod.ext rfl (hy₁f.trans hy₂f.symm))
    · -- Since d₁ ≠ 0 in ZMod (v₁ m), we must have m ≥ 2 (if m = 1 then v₁ 1 = 1 so ZMod 1 is subsingleton).
      have hm2 : 2 ≤ m := by
        by_contra hlt
        have hm1 : m = 1 := by omega
        subst hm1
        have hsub1 : Subsingleton (ZMod (v₁ 1)) := by change Subsingleton (ZMod 1); infer_instance
        exact hd₁ (Subsingleton.elim d₁ 0)
      obtain ⟨hAB, hCC, hCA, hCB⟩ := hcond d₁ hd₁
      have hnd₁ : -d₁ ≠ 0 := neg_ne_zero.mpr hd₁
      set S_A : Finset (ZMod (v₂ m)) := D₀.image (fun a => f d₁ - a)
      set S_B : Finset (ZMod (v₂ m)) := D₀.image (fun b => b - f (-d₁))
      set U_C : Finset (ZMod (v₁ m)) :=
        ((Finset.univ : Finset (ZMod (v₁ m))).erase 0).erase (-d₁)
      set S_C : Finset (ZMod (v₂ m)) := U_C.image (fun u => f (u + d₁) - f u)
      have hA_card : S_A.card = m + 1 := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => sub_right_inj.mp h), hD₀_card]
      have hB_card : S_B.card = m + 1 := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h), hD₀_card]
      have hUC_card : U_C.card = v₁ m - 2 := by
        have hmem_nd₁ : -d₁ ∈ (Finset.univ : Finset (ZMod (v₁ m))).erase 0 :=
          mem_erase.mpr ⟨hnd₁, mem_univ _⟩
        dsimp only [U_C]
        rw [Finset.card_erase_of_mem hmem_nd₁, Finset.card_erase_of_mem (mem_univ 0),
          Finset.card_univ, ZMod.card]
        omega
      have hC_inj : Set.InjOn (fun u => f (u + d₁) - f u) (U_C : Set (ZMod (v₁ m))) := by
        intro u₁ hu₁ u₂ hu₂ heq
        have h1' := mem_erase.mp hu₁
        have h1'' := mem_erase.mp h1'.2
        have h2' := mem_erase.mp hu₂
        have h2'' := mem_erase.mp h2'.2
        exact hCC u₁ u₂ h1''.1 h1'.1 h2''.1 h2'.1 heq
      have hC_card : S_C.card = v₁ m - 2 := by
        rw [Finset.card_image_of_injOn hC_inj, hUC_card]
      have hdisj_AB : Disjoint S_A S_B := by
        rw [Finset.disjoint_left]
        intro z hzA hzB
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hzA
        obtain ⟨b, hb, heq⟩ := mem_image.mp hzB
        exact hAB a ha b hb heq.symm
      have hdisj_CA : Disjoint S_C S_A := by
        rw [Finset.disjoint_left]
        intro z hzC hzA
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hzC
        obtain ⟨a, ha, heq⟩ := mem_image.mp hzA
        have hu1 := mem_erase.mp hu
        have hu2 := mem_erase.mp hu1.2
        exact hCA u hu2.1 hu1.1 a ha heq.symm
      have hdisj_CB : Disjoint S_C S_B := by
        rw [Finset.disjoint_left]
        intro z hzC hzB
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hzC
        obtain ⟨b, hb, heq⟩ := mem_image.mp hzB
        have hu1 := mem_erase.mp hu
        have hu2 := mem_erase.mp hu1.2
        exact hCB u hu2.1 hu1.1 b hb heq.symm
      have hunion_card : (S_A ∪ S_B ∪ S_C).card = v₂ m := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_CA.symm, hdisj_CB.symm⟩),
          Finset.card_union_of_disjoint hdisj_AB, hA_card, hB_card, hC_card]
        unfold v₁ v₂
        have hle : m ≤ m ^ 2 := by nlinarith
        have hge2 : 2 ≤ m ^ 2 - m + 1 := by
          have : 2 ≤ m ^ 2 - m := by
            have : m + 2 ≤ m ^ 2 := by nlinarith
            omega
          omega
        omega
      have hunion_eq : S_A ∪ S_B ∪ S_C = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [hunion_card, ZMod.card]
      have hrep_uniq : ∀ pq₁ pq₂ : (ZMod (v₁ m) × ZMod (v₂ m)) × (ZMod (v₁ m) × ZMod (v₂ m)),
          (pq₁.1 ∈ D ∧ pq₁.2 ∈ D ∧ pq₁.1 ≠ pq₁.2 ∧ pq₁.1 - pq₁.2 = (d₁, d₂)) →
          (pq₂.1 ∈ D ∧ pq₂.2 ∈ D ∧ pq₂.1 ≠ pq₂.2 ∧ pq₂.1 - pq₂.2 = (d₁, d₂)) →
          pq₁ = pq₂ := by
        rintro ⟨⟨x₁, y₁⟩, ⟨u₁, w₁⟩⟩ ⟨⟨x₂, y₂⟩, ⟨u₂, w₂⟩⟩
          ⟨h1a, h1b, _, h1sub⟩ ⟨h2a, h2b, _, h2sub⟩
        dsimp only at h1a h1b h1sub h2a h2b h2sub
        have hmem_pair : ∀ x y, (x, y) ∈ D ↔ (x = 0 ∧ y ∈ D₀) ∨ (x ≠ 0 ∧ y = f x) :=
          fun x y => mem_mkBruckSet
        have hx₁ : x₁ = u₁ + d₁ := eq_add_of_sub_eq' (congrArg Prod.fst h1sub)
        have hx₂ : x₂ = u₂ + d₁ := eq_add_of_sub_eq' (congrArg Prod.fst h2sub)
        have hy₁ : y₁ - w₁ = d₂ := congrArg Prod.snd h1sub
        have hy₂ : y₂ - w₂ = d₂ := congrArg Prod.snd h2sub
        rcases (hmem_pair x₁ y₁).mp h1a with ⟨hx10, hy1D⟩ | ⟨hx1n, hy1f⟩
        · have hu1_eq : u₁ = -d₁ := eq_neg_of_add_eq_zero_left (hx₁.symm.trans hx10)
          have hw1 : w₁ = f (-d₁) := by
            rcases (hmem_pair u₁ w₁).mp h1b with ⟨hu0, _⟩ | ⟨_, hw⟩
            · exact (hnd₁ (hu1_eq.symm.trans hu0)).elim
            · rw [hw, hu1_eq]
          rcases (hmem_pair x₂ y₂).mp h2a with ⟨hx20, hy2D⟩ | ⟨hx2n, hy2f⟩
          · have hu2_eq : u₂ = -d₁ := eq_neg_of_add_eq_zero_left (hx₂.symm.trans hx20)
            have hw2 : w₂ = f (-d₁) := by
              rcases (hmem_pair u₂ w₂).mp h2b with ⟨hu0, _⟩ | ⟨_, hw⟩
              · exact (hnd₁ (hu2_eq.symm.trans hu0)).elim
              · rw [hw, hu2_eq]
            have hy12 : y₁ = y₂ := by linear_combination hy₁ - hy₂ + hw1 - hw2
            simp [hx10, hx20, hu1_eq, hu2_eq, hw1, hw2, hy12]
          · rcases (hmem_pair u₂ w₂).mp h2b with ⟨hu20, hw2D⟩ | ⟨hu2n, hw2f⟩
            · have hx2d : x₂ = d₁ := by rw [hx₂, hu20, zero_add]
              exfalso; exact hAB w₂ hw2D y₁ hy1D (by rw [← hx2d, ← hy2f, hy₂, ← hy₁, hw1, ← hx2d])
            · have hu2nd : u₂ ≠ -d₁ := fun h => hx2n (by rw [hx₂, h, neg_add_cancel])
              exfalso; exact hCB u₂ hu2n hu2nd y₁ hy1D (by rw [← hx₂, ← hy2f, ← hw2f, hy₂, ← hy₁, hw1])
        · rcases (hmem_pair u₁ w₁).mp h1b with ⟨hu10, hw1D⟩ | ⟨hu1n, hw1f⟩
          · have hx1d : x₁ = d₁ := by rw [hx₁, hu10, zero_add]
            rcases (hmem_pair x₂ y₂).mp h2a with ⟨hx20, hy2D⟩ | ⟨hx2n, hy2f⟩
            · have hu2_eq : u₂ = -d₁ := eq_neg_of_add_eq_zero_left (hx₂.symm.trans hx20)
              have hw2 : w₂ = f (-d₁) := by
                rcases (hmem_pair u₂ w₂).mp h2b with ⟨hu0, _⟩ | ⟨_, hw⟩
                · exact (hnd₁ (hu2_eq.symm.trans hu0)).elim
                · rw [hw, hu2_eq]
              exfalso; exact hAB w₁ hw1D y₂ hy2D (by rw [← hx1d, ← hy1f, hy₁, ← hy₂, hw2, ← hx1d])
            · rcases (hmem_pair u₂ w₂).mp h2b with ⟨hu20, hw2D⟩ | ⟨hu2n, hw2f⟩
              · have hx2d : x₂ = d₁ := by rw [hx₂, hu20, zero_add]
                have hw12 : w₁ = w₂ := by
                  have h1' : f d₁ - w₁ = d₂ := by rwa [hy1f, hx1d] at hy₁
                  have h2' : f d₁ - w₂ = d₂ := by rwa [hy2f, hx2d] at hy₂
                  linear_combination h2' - h1'
                have hy12 : y₁ = y₂ := by rw [hy1f, hy2f, hx1d, hx2d]
                simp [hx1d, hx2d, hu10, hu20, hy12, hw12]
              · have hu2nd : u₂ ≠ -d₁ := fun h => hx2n (by rw [hx₂, h, neg_add_cancel])
                exfalso; exact hCA u₂ hu2n hu2nd w₁ hw1D (by rw [← hx₂, ← hy2f, ← hw2f, hy₂, ← hy₁, hy1f, hx1d])
          · have hu1nd : u₁ ≠ -d₁ := fun h => hx1n (by rw [hx₁, h, neg_add_cancel])
            rcases (hmem_pair x₂ y₂).mp h2a with ⟨hx20, hy2D⟩ | ⟨hx2n, hy2f⟩
            · have hu2_eq : u₂ = -d₁ := eq_neg_of_add_eq_zero_left (hx₂.symm.trans hx20)
              have hw2 : w₂ = f (-d₁) := by
                rcases (hmem_pair u₂ w₂).mp h2b with ⟨hu0, _⟩ | ⟨_, hw⟩
                · exact (hnd₁ (hu2_eq.symm.trans hu0)).elim
                · rw [hw, hu2_eq]
              exfalso; exact hCB u₁ hu1n hu1nd y₂ hy2D (by rw [← hx₁, ← hy1f, ← hw1f, hy₁, ← hy₂, hw2])
            · rcases (hmem_pair u₂ w₂).mp h2b with ⟨hu20, hw2D⟩ | ⟨hu2n, hw2f⟩
              · have hx2d : x₂ = d₁ := by rw [hx₂, hu20, zero_add]
                exfalso; exact hCA u₁ hu1n hu1nd w₂ hw2D (by rw [← hx₁, ← hy1f, ← hw1f, hy₁, ← hy₂, hy2f, hx2d])
              · have hu2nd : u₂ ≠ -d₁ := fun h => hx2n (by rw [hx₂, h, neg_add_cancel])
                have hu12 : u₁ = u₂ := hCC u₁ u₂ hu1n hu1nd hu2n hu2nd
                  (by rw [← hx₁, ← hx₂, ← hy1f, ← hw1f, ← hy2f, ← hw2f, hy₁, hy₂])
                have hx12 : x₁ = x₂ := by rw [hx₁, hx₂, hu12]
                have hy12 : y₁ = y₂ := by rw [hy1f, hy2f, hx12]
                have hw12 : w₁ = w₂ := by rw [hw1f, hw2f, hu12]
                simp [hx12, hu12, hy12, hw12]
      have hd2_mem : d₂ ∈ S_A ∪ S_B ∪ S_C := by rw [hunion_eq]; exact mem_univ d₂
      rcases mem_union.mp hd2_mem with hAB_mem | hC_mem
      · rcases mem_union.mp hAB_mem with hA_mem | hB_mem
        · obtain ⟨a, ha, rfl⟩ := mem_image.mp hA_mem
          have hex : ((d₁, f d₁) ∈ D ∧ (0, a) ∈ D ∧ (d₁, f d₁) ≠ (0, a) ∧
              (d₁, f d₁) - (0, a) = (d₁, f d₁ - a)) :=
            ⟨mem_mkBruckSet.mpr (Or.inr ⟨hd₁, rfl⟩), mem_mkBruckSet.mpr (Or.inl ⟨rfl, ha⟩),
              fun h => hd₁ (congrArg Prod.fst h), Prod.ext (sub_zero d₁) rfl⟩
          exact ⟨((d₁, f d₁), (0, a)), hex, fun pq hpq => hrep_uniq pq _ hpq hex⟩
        · obtain ⟨b, hb, rfl⟩ := mem_image.mp hB_mem
          have hex : ((0, b) ∈ D ∧ (-d₁, f (-d₁)) ∈ D ∧ (0, b) ≠ (-d₁, f (-d₁)) ∧
              (0, b) - (-d₁, f (-d₁)) = (d₁, b - f (-d₁))) :=
            ⟨mem_mkBruckSet.mpr (Or.inl ⟨rfl, hb⟩), mem_mkBruckSet.mpr (Or.inr ⟨hnd₁, rfl⟩),
              fun h => hnd₁ (congrArg Prod.fst h).symm,
              Prod.ext (show (0 : ZMod (v₁ m)) - (-d₁) = d₁ by ring) rfl⟩
          exact ⟨((0, b), (-d₁, f (-d₁))), hex, fun pq hpq => hrep_uniq pq _ hpq hex⟩
      · obtain ⟨u, hu, rfl⟩ := mem_image.mp hC_mem
        have hu1 := mem_erase.mp hu
        have hu2 := mem_erase.mp hu1.2
        have hud : u + d₁ ≠ 0 := fun h => hu1.1 (eq_neg_of_add_eq_zero_left h)
        have hex : ((u + d₁, f (u + d₁)) ∈ D ∧ (u, f u) ∈ D ∧ (u + d₁, f (u + d₁)) ≠ (u, f u) ∧
            (u + d₁, f (u + d₁)) - (u, f u) = (d₁, f (u + d₁) - f u)) :=
          ⟨mem_mkBruckSet.mpr (Or.inr ⟨hud, rfl⟩), mem_mkBruckSet.mpr (Or.inr ⟨hu2.1, rfl⟩),
            fun h => hd₁ (by have := congrArg Prod.fst h; linear_combination this),
            Prod.ext (show u + d₁ - u = d₁ by ring) rfl⟩
        exact ⟨((u + d₁, f (u + d₁)), (u, f u)), hex, fun pq hpq => hrep_uniq pq _ hpq hex⟩

/-- The codomain set `K(D₀) = {y ∈ ZMod (v₂ m) | 2y ∉ D₀ + D₀}` (Huang–Schmidt Result 10). -/
def KSet {m : ℕ} (D₀ : Finset (ZMod (v₂ m))) : Finset (ZMod (v₂ m)) :=
  (Finset.univ : Finset (ZMod (v₂ m))).filter (fun y => ∀ a ∈ D₀, ∀ b ∈ D₀, 2 * y ≠ a + b)

@[category API, AMS 5 11]
lemma mem_KSet {m : ℕ} {D₀ : Finset (ZMod (v₂ m))} {y : ZMod (v₂ m)} :
    y ∈ KSet D₀ ↔ ∀ a ∈ D₀, ∀ b ∈ D₀, 2 * y ≠ a + b := by
  simp [KSet]

/-- `D₀` and `K(D₀)` are always disjoint (since `y ∈ D₀ → 2y = y + y ∈ D₀ + D₀`). -/
@[category API, AMS 5 11]
lemma disjoint_baer_KSet {m : ℕ} (D₀ : Finset (ZMod (v₂ m))) : Disjoint D₀ (KSet D₀) := by
  rw [Finset.disjoint_left]
  intro y hyD hyK
  exact (mem_KSet.mp hyK) y hyD y hyD (by ring)

/-- Every value `f_D(x)` (`x ≠ 0`) lies in `K(baerSubplane D)`. -/
@[category API, AMS 5 11]
lemma graphFun_mem_KSet {m : ℕ} (hm : 1 ≤ m) {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))}
    (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
    {x : ZMod (v₁ m)} (hx : x ≠ 0) :
    graphFun hm hD hcard hm_fix x ∈ KSet (baerSubplane D) := by
  obtain ⟨hBaer, hBaerCard⟩ := bruck_result6 hm hD hm_fix
  have hD' : IsProdPDS (mkBruckSet (baerSubplane D) (graphFun hm hD hcard hm_fix)) := by
    rwa [← eq_mkBruckSet hm hD hcard hm_fix]
  have hAB := ((bruck_result9_iff hm hBaer hBaerCard _).mp hD' x hx).1
  rw [mem_KSet]
  intro a ha b hb heq
  have hneg := bruck_result8_neg hm hD hcard hm_fix hx
  exact hAB a ha b hb (by rw [hneg]; linear_combination heq)

/-- **Bruck's Result 10 (2-to-1 Property)**: For all `x₁, x₂ ≠ 0`, `f_D x₁ = f_D x₂ ↔ x₂ = x₁ ∨ x₂ = -x₁`. -/
@[category API, AMS 5 11]
theorem bruck_result10_two_to_one {m : ℕ} (hm : 1 ≤ m) {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))}
    (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
    {x₁ x₂ : ZMod (v₁ m)} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) :
    graphFun hm hD hcard hm_fix x₁ = graphFun hm hD hcard hm_fix x₂ ↔ x₂ = x₁ ∨ x₂ = -x₁ := by
  constructor
  · intro heq
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hne1, hne2⟩
    obtain ⟨u2, hu2⟩ := (ZMod.isUnit_iff_coprime 2 (v₁ m)).mpr (coprime_two_v₁ m)
    let inv2 : ZMod (v₁ m) := (u2⁻¹ : (ZMod (v₁ m))ˣ)
    have h2inv : (2 : ZMod (v₁ m)) * inv2 = 1 := by
      show ((2 : ℕ) : ZMod (v₁ m)) * (u2⁻¹ : (ZMod (v₁ m))ˣ) = 1
      rw [← hu2, Units.mul_inv]
    let a : ZMod (v₁ m) := inv2 * (x₁ + x₂)
    let b : ZMod (v₁ m) := inv2 * (x₁ - x₂)
    have hab1 : b + a = x₁ := by
      have : (2 : ZMod (v₁ m)) * (b + a - x₁) = 0 := by
        dsimp [a, b]; linear_combination (x₁ + x₂ + (x₁ - x₂)) * h2inv
      exact sub_eq_zero.mp (eq_zero_of_two_mul_eq_zero (odd_v₁ m) this)
    have hab2 : -b + a = x₂ := by
      have : (2 : ZMod (v₁ m)) * (-b + a - x₂) = 0 := by
        dsimp [a, b]; linear_combination (x₁ + x₂ - (x₁ - x₂)) * h2inv
      exact sub_eq_zero.mp (eq_zero_of_two_mul_eq_zero (odd_v₁ m) this)
    have ha0 : a ≠ 0 := by
      intro h0
      have h1 : x₁ + x₂ = 0 := by
        have := congrArg (fun z => (2 : ZMod (v₁ m)) * z) h0
        dsimp [a] at this
        linear_combination this - (x₁ + x₂) * h2inv
      exact hne2 (eq_neg_of_add_eq_zero_right h1)
    have hb0 : b ≠ 0 := by
      intro h0
      have h1 : x₁ - x₂ = 0 := by
        have := congrArg (fun z => (2 : ZMod (v₁ m)) * z) h0
        dsimp [b] at this
        linear_combination this - (x₁ - x₂) * h2inv
      exact hne1 (sub_eq_zero.mp h1).symm
    have hnb0 : -b ≠ 0 := neg_ne_zero.mpr hb0
    have hb_na : b ≠ -a := fun h => hx₁ (by rw [← hab1, h, neg_add_cancel])
    have hnb_na : -b ≠ -a := fun h => hx₂ (by rw [← hab2, h, neg_add_cancel])
    obtain ⟨hBaer, hBaerCard⟩ := bruck_result6 hm hD hm_fix
    have hD' : IsProdPDS (mkBruckSet (baerSubplane D) (graphFun hm hD hcard hm_fix)) := by
      rwa [← eq_mkBruckSet hm hD hcard hm_fix]
    have hCC := ((bruck_result9_iff hm hBaer hBaerCard _).mp hD' a ha0).2.1
    have hnegb := bruck_result8_neg hm hD hcard hm_fix hb0
    have hEqC : graphFun hm hD hcard hm_fix (b + a) - graphFun hm hD hcard hm_fix b =
        graphFun hm hD hcard hm_fix (-b + a) - graphFun hm hD hcard hm_fix (-b) := by
      rw [hab1, hab2, hnegb, heq]
    have hb_eq : b = -b := hCC b (-b) hb0 hb_na hnb0 hnb_na hEqC
    exact hb0 (eq_zero_of_two_mul_eq_zero (odd_v₁ m) (by linear_combination hb_eq))
  · rintro (rfl | rfl)
    · rfl
    · exact (bruck_result8_neg hm hD hcard hm_fix hx₁).symm

/-- **Bruck's Result 10 (Exact Cardinality of `K(D₀)`)**:
For any cyclic PDS `D₀` of order `m` in `ZMod (v₂ m)`, `2 * (KSet D₀).card = v₁ m - 1`
(equivalently `(KSet D₀).card = (v₁ m - 1) / 2`). -/
@[category API, AMS 5 11]
theorem bruck_result10_card_KSet {m : ℕ} (hm : 1 ≤ m) {D₀ : Finset (ZMod (v₂ m))}
    (hD₀ : Scratch329.IsZModPDS D₀) (hD₀_card : D₀.card = m + 1) :
    2 * (KSet D₀).card = v₁ m - 1 := by
  set S : Finset (ZMod (v₂ m)) := (D₀ ×ˢ D₀).image (fun p => p.1 + p.2)
  set S_diag : Finset (ZMod (v₂ m)) := D₀.image (fun a => a + a)
  set S_off : Finset (ZMod (v₂ m)) := (D₀.offDiag).image (fun p => p.1 + p.2)
  have hsum_uniq : ∀ a ∈ D₀, ∀ b ∈ D₀, ∀ c ∈ D₀, ∀ d ∈ D₀,
      a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    intro a ha b hb c hc d hd heq
    by_cases hac : a = c
    · exact Or.inl ⟨hac, by linear_combination heq - hac⟩
    · have hdiff : a - c = d - b := by linear_combination heq
      have hnz : a - c ≠ 0 := sub_ne_zero.mpr hac
      by_contra hnot
      have had : a ≠ d := fun h => hnot (Or.inr ⟨h, by linear_combination heq - h⟩)
      exact SidonSize4.isZModPDS_no_collision hD₀ ha hc hd hb hdiff hnz had
  have hS_eq : S = S_diag ∪ S_off := by
    apply Finset.ext; intro z
    simp only [S, S_diag, S_off, mem_union, mem_image, mem_product, mem_offDiag, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
      by_cases hab : a = b
      · subst hab; exact Or.inl ⟨a, ha, rfl⟩
      · exact Or.inr ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩
    · rintro (⟨a, ha, rfl⟩ | ⟨a, b, ⟨ha, hb, _⟩, rfl⟩)
      · exact ⟨a, a, ⟨ha, ha⟩, rfl⟩
      · exact ⟨a, b, ⟨ha, hb⟩, rfl⟩
  have hdisj : Disjoint S_diag S_off := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    obtain ⟨a, ha, rfl⟩ := mem_image.mp h1
    obtain ⟨⟨c, d⟩, hcd, heq⟩ := mem_image.mp h2
    dsimp only at heq
    rcases mem_offDiag.mp hcd with ⟨hc, hd, hne⟩
    rcases hsum_uniq a ha a ha c hc d hd heq.symm with ⟨hac, had⟩ | ⟨had, hac⟩
    · exact hne (hac.symm.trans had)
    · exact hne (hac.symm.trans had)
  have hdiag_card : S_diag.card = m + 1 := by
    have hinj : Function.Injective (fun a : ZMod (v₂ m) => a + a) := by
      intro a b h
      have h2 : (2 : ZMod (v₂ m)) * a = 2 * b := by linear_combination h
      exact SidonSize4.mul_left_injective_zmod (coprime_two_v₂ m) h2
    rw [Finset.card_image_of_injective _ hinj, hD₀_card]
  have hoff_card : 2 * S_off.card = (m + 1) * m := by
    have hfib : ∀ z ∈ S_off, (D₀.offDiag.filter (fun p => p.1 + p.2 = z)).card = 2 := by
      intro z hz
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp hz
      dsimp only
      rcases mem_offDiag.mp hab with ⟨ha, hb, hne⟩
      have hset : D₀.offDiag.filter (fun p => p.1 + p.2 = a + b) = {(a, b), (b, a)} := by
        apply Finset.ext; rintro ⟨c, d⟩
        simp only [mem_filter, mem_offDiag, mem_insert, mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hc, hd, _⟩, heq⟩
          exact hsum_uniq c hc d hd a ha b hb heq
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨ha, hb, hne⟩, rfl⟩
          · exact ⟨⟨hb, ha, hne.symm⟩, add_comm _ _⟩
      rw [hset, Finset.card_pair (fun h => hne (congrArg Prod.fst h))]
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := fun p : ZMod (v₂ m) × ZMod (v₂ m) => p.1 + p.2)
      (s := D₀.offDiag) (t := S_off) (fun p hp => mem_image_of_mem _ hp)
    have hsum2 : ∑ z ∈ S_off, (D₀.offDiag.filter (fun p => p.1 + p.2 = z)).card = 2 * S_off.card := by
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hsum2] at hsum
    rw [← hsum, Finset.offDiag_card, hD₀_card]
    zify [Nat.le_mul_self (m + 1)]; ring
  have hS_card : 2 * S.card = (m + 1) * (m + 2) := by
    rw [hS_eq, Finset.card_union_of_disjoint hdisj, mul_add, hdiag_card, hoff_card]
    ring
  have hmul2_inj : Function.Injective (fun y : ZMod (v₂ m) => (2 : ZMod (v₂ m)) * y) :=
    SidonSize4.mul_left_injective_zmod (coprime_two_v₂ m)
  have hK_img : (KSet D₀).image (fun y => (2 : ZMod (v₂ m)) * y) = Sᶜ := by
    apply Finset.ext; intro z
    rw [mem_compl, mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩ hzS
      obtain ⟨⟨a, b⟩, hab, heq⟩ := mem_image.mp hzS
      rcases mem_product.mp hab with ⟨ha, hb⟩
      exact (mem_KSet.mp hy) a ha b hb heq.symm
    · intro hz
      obtain ⟨u2, hu2⟩ := (ZMod.isUnit_iff_coprime 2 (v₂ m)).mpr (coprime_two_v₂ m)
      let y : ZMod (v₂ m) := (u2⁻¹ : (ZMod (v₂ m))ˣ) * z
      have h2y : (2 : ZMod (v₂ m)) * y = z := by
        show ((2 : ℕ) : ZMod (v₂ m)) * ((u2⁻¹ : (ZMod (v₂ m))ˣ) * z) = z
        rw [← hu2, ← mul_assoc, Units.mul_inv, one_mul]
      refine ⟨y, mem_KSet.mpr ?_, h2y⟩
      intro a ha b hb heq
      apply hz
      rw [← h2y, heq]
      exact mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, rfl⟩
  have hK_card_add : (KSet D₀).card + S.card = v₂ m := by
    have h1 : ((KSet D₀).image (fun y => (2 : ZMod (v₂ m)) * y)).card = (KSet D₀).card :=
      Finset.card_image_of_injective _ hmul2_inj
    rw [← h1, hK_img, Finset.card_compl, Fintype.card_eq_nat_card, Nat.card_zmod]
    have hSle : S.card ≤ v₂ m := by
      calc S.card ≤ (Finset.univ : Finset (ZMod (v₂ m))).card := Finset.card_le_univ S
        _ = v₂ m := ZMod.card (v₂ m)
    omega
  have hle : m ≤ m ^ 2 := by nlinarith
  have h1 : 2 * (KSet D₀).card + 2 * S.card = 2 * v₂ m := by omega
  rw [hS_card] at h1
  have h1' : 2 * (KSet D₀).card + (m + 1) * (m + 2) = 2 * (m ^ 2 + m + 1) := h1
  have h2 : (m + 1) * (m + 2) = m ^ 2 + 3 * m + 2 := by ring
  rw [h2] at h1'
  have hv₁ : v₁ m - 1 = m ^ 2 - m := by unfold v₁; omega
  have hgoal : 2 * (KSet D₀).card = m ^ 2 - m := by omega
  exact hgoal.trans hv₁.symm

/-- **Bruck's Result 10 (Surjectivity onto `K(D̄)` & Exact 2-Element Fibers)**:
For every `y ∈ KSet (baerSubplane D)`, there exists `x ≠ 0` such that `f_D x = y`. -/
@[category API, AMS 5 11]
theorem bruck_result10_surj {m : ℕ} (hm : 1 ≤ m) {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))}
    (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D) :
    ∀ y ∈ KSet (baerSubplane D), ∃ x : ZMod (v₁ m), x ≠ 0 ∧ graphFun hm hD hcard hm_fix x = y := by
  obtain ⟨hBaer, hBaerCard⟩ := bruck_result6 hm hD hm_fix
  set f := graphFun hm hD hcard hm_fix
  set U := (Finset.univ : Finset (ZMod (v₁ m))).erase 0
  set img := U.image f
  have hsub : img ⊆ KSet (baerSubplane D) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact graphFun_mem_KSet hm hD hcard hm_fix (mem_erase.mp hx).1
  have hfib : ∀ y ∈ img, (U.filter (fun x => f x = y)).card = 2 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    have hx0 : x ≠ 0 := (mem_erase.mp hx).1
    have hnx0 : -x ≠ 0 := neg_ne_zero.mpr hx0
    have hne : x ≠ -x := fun h => hx0 (eq_zero_of_two_mul_eq_zero (odd_v₁ m) (by linear_combination h))
    have hset : U.filter (fun u => f u = f x) = {x, -x} := by
      apply Finset.ext; intro u
      simp only [U, mem_filter, mem_erase, mem_univ, and_true, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hu0, hfu⟩
        exact (bruck_result10_two_to_one hm hD hcard hm_fix hx0 hu0).mp hfu.symm
      · rintro (rfl | rfl)
        · exact ⟨hx0, rfl⟩
        · exact ⟨hnx0, bruck_result8_neg hm hD hcard hm_fix hx0⟩
    rw [hset, Finset.card_pair hne]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := f) (s := U) (t := img)
    (fun x hx => mem_image_of_mem f hx)
  have hsum2 : ∑ y ∈ img, (U.filter (fun x => f x = y)).card = 2 * img.card := by
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hsum2] at hsum
  have hU_card : U.card = v₁ m - 1 := by
    dsimp only [U]
    rw [Finset.card_erase_of_mem (mem_univ (0 : ZMod (v₁ m))), Finset.card_univ, ZMod.card]
  have hK_card := bruck_result10_card_KSet hm hBaer hBaerCard
  have himg_eq : img = KSet (baerSubplane D) :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  intro y hy
  rw [← himg_eq] at hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  exact ⟨x, (mem_erase.mp hx).1, rfl⟩

/-- **Orbit Sizes Lemma (`SQUARES_PROOF.md`, Lemma 2.2 — Domain, part 1)**:
`m * x ≠ x` for all `x ≠ 0` in `ZMod (v₁ m)`. -/
@[category API, AMS 5 11]
lemma domain_mul_m_ne_self {m : ℕ} (hm : 1 ≤ m) {x : ZMod (v₁ m)} (hx : x ≠ 0) :
    (m : ZMod (v₁ m)) * x ≠ x := by
  intro h
  have h1 : ((m - 1 : ℕ) : ZMod (v₁ m)) * x = 0 := by
    rw [Nat.cast_sub hm, Nat.cast_one]; linear_combination h
  have hcop : Nat.Coprime (m - 1) (v₁ m) := by
    have hveq : v₁ m = 1 + (m - 1) * m := by
      unfold v₁
      have hle : m ≤ m ^ 2 := by nlinarith
      zify [hle, hm]
      ring
    rw [hveq, Nat.coprime_add_mul_left_right]
    exact Nat.coprime_one_right (m - 1)
  exact hx (SidonSize4.mul_left_injective_zmod hcop (by simpa using h1))

/-- **Orbit Sizes Lemma (`SQUARES_PROOF.md`, Lemma 2.2 — Domain, part 2)**:
For `x ≠ 0` in `ZMod (v₁ m)`, `m * x = -x ↔ m % 3 = 2 ∧ x ∈ {±(v₁ m / 3)}`. -/
@[category API, AMS 5 11]
lemma domain_mul_m_eq_neg_iff {m : ℕ} (hm : 1 ≤ m) {x : ZMod (v₁ m)} (hx : x ≠ 0) :
    (m : ZMod (v₁ m)) * x = -x ↔
      m % 3 = 2 ∧ (x = ((v₁ m / 3 : ℕ) : ZMod (v₁ m)) ∨ x = -((v₁ m / 3 : ℕ) : ZMod (v₁ m))) := by
  have h1 : (m : ZMod (v₁ m)) * x = -x ↔ ((m + 1 : ℕ) : ZMod (v₁ m)) * x = 0 := by
    push_cast; constructor <;> intro h <;> linear_combination h
  rw [h1]
  constructor
  · intro hmx
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have hm1 : m = 1 := by omega
      subst hm1
      have hsub1 : Subsingleton (ZMod (v₁ 1)) := by change Subsingleton (ZMod 1); infer_instance
      exact hx (Subsingleton.elim x 0)
    have hid_nat : (m + 1) * (m - 2) + 3 = v₁ m := by
      unfold v₁
      have hle : m ≤ m ^ 2 := by nlinarith
      zify [hle, hm2]
      ring
    have hid : ((m + 1 : ℕ) : ZMod (v₁ m)) * ((m - 2 : ℕ) : ZMod (v₁ m)) + 3 = 0 := by
      have h0 : (((m + 1) * (m - 2) + 3 : ℕ) : ZMod (v₁ m)) = 0 := by
        rw [hid_nat, ZMod.natCast_self]
      simpa [Nat.cast_add, Nat.cast_mul] using h0
    have h3x : (3 : ZMod (v₁ m)) * x = 0 := by
      calc (3 : ZMod (v₁ m)) * x
          = (((m + 1 : ℕ) : ZMod (v₁ m)) * ((m - 2 : ℕ) : ZMod (v₁ m)) + 3) * x -
              ((m - 2 : ℕ) : ZMod (v₁ m)) * (((m + 1 : ℕ) : ZMod (v₁ m)) * x) := by ring
        _ = 0 := by rw [hid, hmx]; ring
    have hdiv3 : 3 ∣ v₁ m := by
      by_contra hndvd
      have hcop : Nat.Coprime 3 (v₁ m) := Nat.prime_three.coprime_iff_not_dvd.mpr hndvd
      exact hx (SidonSize4.mul_left_injective_zmod hcop (by simpa using h3x))
    have hm3 : m % 3 = 2 := (three_dvd_v₁_iff m hm).mp hdiv3
    refine ⟨hm3, ?_⟩
    have hv3 : v₁ m = 3 * (v₁ m / 3) := (Nat.mul_div_cancel' hdiv3).symm
    have hxval : v₁ m ∣ 3 * x.val := by
      have h0 : ((3 * x.val : ℕ) : ZMod (v₁ m)) = 0 := by
        push_cast; simpa [ZMod.natCast_zmod_val] using h3x
      exact (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hxval' : 3 * (v₁ m / 3) ∣ 3 * x.val := by rwa [← hv3]
    have hdvd_q : v₁ m / 3 ∣ x.val := (Nat.mul_dvd_mul_iff_left (by omega : 0 < 3)).mp hxval'
    rcases hdvd_q with ⟨t, ht⟩
    have hxlt : x.val < v₁ m := x.val_lt
    have ht_lt : t < 3 := by nlinarith
    have ht_ne0 : t ≠ 0 := by
      intro ht0; subst ht0; simp at ht
      exact hx (by rw [← ZMod.natCast_zmod_val x, ht]; simp)
    interval_cases t
    · exact (ht_ne0 rfl).elim
    · left
      rw [← ZMod.natCast_zmod_val x, ht, mul_one]
    · right
      have hsum : x + ((v₁ m / 3 : ℕ) : ZMod (v₁ m)) = 0 := by
        rw [← ZMod.natCast_zmod_val x, ht, ← Nat.cast_add]
        have : v₁ m / 3 * 2 + v₁ m / 3 = v₁ m := by omega
        rw [this, ZMod.natCast_self]
      exact eq_neg_of_add_eq_zero_left hsum
  · rintro ⟨hm3, rfl | rfl⟩
    · have hdiv3 : 3 ∣ v₁ m := (three_dvd_v₁_iff m hm).mpr hm3
      have hm1_3 : 3 ∣ m + 1 := by omega
      have hdvd : v₁ m ∣ (m + 1) * (v₁ m / 3) := by
        rcases hm1_3 with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        calc (m + 1) * (v₁ m / 3) = k * (3 * (v₁ m / 3)) := by rw [hk]; ring
          _ = v₁ m * k := by rw [Nat.mul_div_cancel' hdiv3, mul_comm]
      rw [← Nat.cast_mul]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    · have hdiv3 : 3 ∣ v₁ m := (three_dvd_v₁_iff m hm).mpr hm3
      have hm1_3 : 3 ∣ m + 1 := by omega
      have hdvd : v₁ m ∣ (m + 1) * (v₁ m / 3) := by
        rcases hm1_3 with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        calc (m + 1) * (v₁ m / 3) = k * (3 * (v₁ m / 3)) := by rw [hk]; ring
          _ = v₁ m * k := by rw [Nat.mul_div_cancel' hdiv3, mul_comm]
      have h0 : ((m + 1 : ℕ) : ZMod (v₁ m)) * ((v₁ m / 3 : ℕ) : ZMod (v₁ m)) = 0 := by
        rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      rw [mul_neg, h0, neg_zero]

/-- **Huang–Schmidt Lemma 14**: When `m % 3 = 2`, `x₀ = v₁(m) / 3` is nonzero in `ZMod (v₁ m)`,
satisfies `f_D (±x₀) = 0`, `0 ∈ KSet (baerSubplane D)`, and `{±x₀}` is the exact fiber over `0`. -/
@[category API, AMS 5 11]
theorem huang_schmidt_lemma14 {m : ℕ} (hm : 1 ≤ m) (hm3 : m % 3 = 2)
    {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))} (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D) :
    let x₀ : ZMod (v₁ m) := ((v₁ m / 3 : ℕ) : ZMod (v₁ m))
    x₀ ≠ 0 ∧
    graphFun hm hD hcard hm_fix x₀ = 0 ∧
    graphFun hm hD hcard hm_fix (-x₀) = 0 ∧
    (0 : ZMod (v₂ m)) ∈ KSet (baerSubplane D) ∧
    (∀ x : ZMod (v₁ m), x ≠ 0 → (graphFun hm hD hcard hm_fix x = 0 ↔ x = x₀ ∨ x = -x₀)) := by
  have hdiv3 : 3 ∣ v₁ m := (three_dvd_v₁_iff m hm).mpr hm3
  have hv₁_ge3 : 3 ≤ v₁ m := Nat.le_of_dvd (v₁_pos m) hdiv3
  let x₀ : ZMod (v₁ m) := ((v₁ m / 3 : ℕ) : ZMod (v₁ m))
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    have hdvd : v₁ m ∣ v₁ m / 3 := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hpos : 0 < v₁ m / 3 := by omega
    have hle := Nat.le_of_dvd hpos hdvd
    omega
  have hmx₀ : (m : ZMod (v₁ m)) * x₀ = -x₀ :=
    (domain_mul_m_eq_neg_iff hm hx₀_ne).mpr ⟨hm3, Or.inl rfl⟩
  have hfx₀_fix : (m : ZMod (v₂ m)) * graphFun hm hD hcard hm_fix x₀ =
      graphFun hm hD hcard hm_fix x₀ := by
    rw [← bruck_result8_mul_m hm hD hcard hm_fix hx₀_ne, hmx₀,
      bruck_result8_neg hm hD hcard hm_fix hx₀_ne]
  have hcop : Nat.Coprime (m - 1) (v₂ m) := by
    have hid : 3 + (m - 1) * (m + 2) = v₂ m := by
      unfold v₂; zify [hm]; ring
    rw [← hid, Nat.coprime_add_mul_left_right]
    exact (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  have hfx₀ : graphFun hm hD hcard hm_fix x₀ = 0 := by
    have hmul : ((m - 1 : ℕ) : ZMod (v₂ m)) * graphFun hm hD hcard hm_fix x₀ = 0 := by
      rw [Nat.cast_sub hm, Nat.cast_one]; linear_combination hfx₀_fix
    exact SidonSize4.mul_left_injective_zmod hcop (by simpa using hmul)
  have hfnx₀ : graphFun hm hD hcard hm_fix (-x₀) = 0 := by
    rw [bruck_result8_neg hm hD hcard hm_fix hx₀_ne, hfx₀]
  have h0K : (0 : ZMod (v₂ m)) ∈ KSet (baerSubplane D) := by
    rw [← hfx₀]; exact graphFun_mem_KSet hm hD hcard hm_fix hx₀_ne
  refine ⟨hx₀_ne, hfx₀, hfnx₀, h0K, ?_⟩
  intro x hx
  rw [← hfx₀, eq_comm]
  exact bruck_result10_two_to_one hm hD hcard hm_fix hx₀_ne hx

/-- **Orbit Sizes Lemma (`SQUARES_PROOF.md`, Lemma 2.2 — Codomain)**:
For any `m`-fixed PDS `D₀` of order `m ≥ 1` in `ZMod (v₂ m)`, every nonzero element
`y ∈ KSet D₀` has `m * y ≠ y` (hence a full 3-element `⟨m⟩`-orbit `{y, m*y, m²*y}`). -/
@[category API, AMS 5 11]
theorem codomain_mul_m_ne_self_of_mem_KSet {m : ℕ} (hm : 1 ≤ m)
    {D₀ : Finset (ZMod (v₂ m))} (hD₀_card : D₀.card = m + 1)
    (hD₀m : ∀ y ∈ D₀, (m : ZMod (v₂ m)) * y ∈ D₀)
    {y : ZMod (v₂ m)} (hyK : y ∈ KSet D₀) (hy0 : y ≠ 0) :
    (m : ZMod (v₂ m)) * y ≠ y := by
  intro hmy
  have hmul : ((m - 1 : ℕ) : ZMod (v₂ m)) * y = 0 := by
    rw [Nat.cast_sub hm, Nat.cast_one]; linear_combination hmy
  have hid_nat : (m - 1) * (m + 2) + 3 = v₂ m := by
    unfold v₂; zify [hm]; ring
  have hid : ((m - 1 : ℕ) : ZMod (v₂ m)) * ((m + 2 : ℕ) : ZMod (v₂ m)) + 3 = 0 := by
    have h0 : (((m - 1) * (m + 2) + 3 : ℕ) : ZMod (v₂ m)) = 0 := by
      rw [hid_nat, ZMod.natCast_self]
    simpa [Nat.cast_add, Nat.cast_mul] using h0
  have h3y : (3 : ZMod (v₂ m)) * y = 0 := by
    calc (3 : ZMod (v₂ m)) * y
        = (((m - 1 : ℕ) : ZMod (v₂ m)) * ((m + 2 : ℕ) : ZMod (v₂ m)) + 3) * y -
            ((m + 2 : ℕ) : ZMod (v₂ m)) * (((m - 1 : ℕ) : ZMod (v₂ m)) * y) := by ring
      _ = 0 := by rw [hid, hmul]; ring
  have hdiv3 : 3 ∣ v₂ m := by
    by_contra hndvd
    exact hy0 (SidonSize4.mul_left_injective_zmod (Nat.prime_three.coprime_iff_not_dvd.mpr hndvd)
      (by simpa using h3y))
  have hm3 : m % 3 = 1 := by
    set q := m / 3
    set r := m % 3
    have hq : m = 3 * q + r := (Nat.div_add_mod m 3).symm
    have hr : r < 3 := Nat.mod_lt m (by omega)
    have h0 : v₂ m % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdiv3
    unfold v₂ at h0
    rw [hq] at h0
    interval_cases r
    · have : (3 * q + 0) ^ 2 + (3 * q + 0) + 1 = 3 * (3 * q ^ 2 + q) + 1 := by ring
      rw [this] at h0; omega
    · rfl
    · have : (3 * q + 2) ^ 2 + (3 * q + 2) + 1 = 3 * (3 * q ^ 2 + 5 * q + 2) + 1 := by ring
      rw [this] at h0; omega
  let a₀ : ZMod (v₂ m) := ((v₂ m / 3 : ℕ) : ZMod (v₂ m))
  have ha₀_ne : a₀ ≠ 0 := by
    intro h0
    have hdvd : v₂ m ∣ v₂ m / 3 := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hv3 : 3 ≤ v₂ m := Nat.le_of_dvd (v₂_pos m) hdiv3
    have hle := Nat.le_of_dvd (by omega : 0 < v₂ m / 3) hdvd
    omega
  have h3a₀ : (3 : ZMod (v₂ m)) * a₀ = 0 := by
    change ((3 : ℕ) : ZMod (v₂ m)) * ((v₂ m / 3 : ℕ) : ZMod (v₂ m)) = 0
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hdiv3, ZMod.natCast_self]
  let F : Finset (ZMod (v₂ m)) := {0, a₀, -a₀}
  have hF_fix : ∀ z : ZMod (v₂ m), (m : ZMod (v₂ m)) * z = z ↔ z ∈ F := by
    intro z
    constructor
    · intro hmz
      have h3z : (3 : ZMod (v₂ m)) * z = 0 := by
        have hzm : ((m - 1 : ℕ) : ZMod (v₂ m)) * z = 0 := by
          rw [Nat.cast_sub hm, Nat.cast_one]; linear_combination hmz
        calc (3 : ZMod (v₂ m)) * z
            = (((m - 1 : ℕ) : ZMod (v₂ m)) * ((m + 2 : ℕ) : ZMod (v₂ m)) + 3) * z -
                ((m + 2 : ℕ) : ZMod (v₂ m)) * (((m - 1 : ℕ) : ZMod (v₂ m)) * z) := by ring
          _ = 0 := by rw [hid, hzm]; ring
      have hv3 : v₂ m = 3 * (v₂ m / 3) := (Nat.mul_div_cancel' hdiv3).symm
      have hzval : v₂ m ∣ 3 * z.val := by
        have h0 : ((3 * z.val : ℕ) : ZMod (v₂ m)) = 0 := by
          push_cast; simpa [ZMod.natCast_zmod_val] using h3z
        exact (ZMod.natCast_eq_zero_iff _ _).mp h0
      have hzval' : 3 * (v₂ m / 3) ∣ 3 * z.val := by rwa [← hv3]
      have hdvd_q : v₂ m / 3 ∣ z.val := (Nat.mul_dvd_mul_iff_left (by omega : 0 < 3)).mp hzval'
      rcases hdvd_q with ⟨t, ht⟩
      have hzlt : z.val < v₂ m := z.val_lt
      have ht_lt : t < 3 := by nlinarith
      simp only [F, mem_insert, mem_singleton]
      interval_cases t
      · left; rw [← ZMod.natCast_zmod_val z, ht]; simp
      · right; left; rw [← ZMod.natCast_zmod_val z, ht, mul_one]
      · right; right
        have hsum : z + a₀ = 0 := by
          rw [← ZMod.natCast_zmod_val z, ht, ← Nat.cast_add]
          have : v₂ m / 3 * 2 + v₂ m / 3 = v₂ m := by omega
          rw [this, ZMod.natCast_self]
        exact eq_neg_of_add_eq_zero_left hsum
    · intro hz
      have h3z : (3 : ZMod (v₂ m)) * z = 0 := by
        simp only [F, mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · simp
        · exact h3a₀
        · rw [mul_neg, h3a₀, neg_zero]
      have hm1_3 : 3 ∣ m - 1 := by omega
      rcases hm1_3 with ⟨k, hk⟩
      have hzm : ((m - 1 : ℕ) : ZMod (v₂ m)) * z = 0 := by
        rw [hk, Nat.cast_mul]
        change ((3 : ZMod (v₂ m)) * (k : ZMod (v₂ m))) * z = 0
        linear_combination (k : ZMod (v₂ m)) * h3z
      rw [Nat.cast_sub hm, Nat.cast_one] at hzm
      linear_combination hzm
  have h3_dvd_sdiff : 3 ∣ (D₀ \ F).card := by
    apply SidonSize4.three_dvd_card_of_order_three_fpf (S := D₀ \ F)
      (f := fun z => (m : ZMod (v₂ m)) * z)
    · intro z hz
      rcases mem_sdiff.mp hz with ⟨hzD, hzF⟩
      refine mem_sdiff.mpr ⟨hD₀m z hzD, ?_⟩
      intro hmzF
      apply hzF
      have hmzm : (m : ZMod (v₂ m)) * ((m : ZMod (v₂ m)) * z) = (m : ZMod (v₂ m)) * z :=
        (hF_fix _).mpr hmzF
      exact (hF_fix z).mp (SidonSize4.mul_left_injective_zmod (coprime_m_v₂ m) hmzm)
    · intro z _
      have : (m : ZMod (v₂ m)) * ((m : ZMod (v₂ m)) * ((m : ZMod (v₂ m)) * z)) =
          (m : ZMod (v₂ m)) ^ 3 * z := by ring
      rw [this, m_cube_mod_v₂ m, one_mul]
    · intro z hz hfix
      exact (mem_sdiff.mp hz).2 ((hF_fix z).mp hfix)
  have hcard_split : (D₀ ∩ F).card + (D₀ \ F).card = D₀.card := by
    simp [Finset.card_inter_add_card_sdiff]
  have hyF : y ∈ F := (hF_fix y).mp hmy
  have hy_notD : y ∉ D₀ := fun hyD => Finset.disjoint_left.mp (disjoint_baer_KSet D₀) hyD hyK
  have hF_card : F.card = 3 := by
    have hne1 : (0 : ZMod (v₂ m)) ≠ a₀ := ha₀_ne.symm
    have hne2 : (0 : ZMod (v₂ m)) ≠ -a₀ := (neg_ne_zero.mpr ha₀_ne).symm
    have hne3 : a₀ ≠ -a₀ := fun h =>
      ha₀_ne (eq_zero_of_two_mul_eq_zero (odd_v₂ m) (by linear_combination h))
    simp [F, hne1, hne2, hne3]
  have hinter_le : (D₀ ∩ F).card ≤ 2 := by
    have hsub : D₀ ∩ F ⊆ F.erase y := by
      intro z hz
      rcases mem_inter.mp hz with ⟨hzD, hzF⟩
      exact mem_erase.mpr ⟨fun h => hy_notD (h ▸ hzD), hzF⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hyF, hF_card] at this
    exact this
  have hinter_eq : (D₀ ∩ F).card = 2 := by omega
  have hF_erase_eq : D₀ ∩ F = F.erase y := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      rcases mem_inter.mp hz with ⟨hzD, hzF⟩
      exact mem_erase.mpr ⟨fun h => hy_notD (h ▸ hzD), hzF⟩
    · rw [Finset.card_erase_of_mem hyF, hF_card, hinter_eq]
  have hmem_F_erase : ∀ z ∈ F, z ≠ y → z ∈ D₀ := by
    intro z hz hzy
    have : z ∈ D₀ ∩ F := by rw [hF_erase_eq]; exact mem_erase.mpr ⟨hzy, hz⟩
    exact (mem_inter.mp this).1
  simp only [F, mem_insert, mem_singleton] at hyF
  rcases hyF with rfl | rfl | rfl
  · exact hy0 rfl
  · have h0D : (0 : ZMod (v₂ m)) ∈ D₀ := hmem_F_erase 0 (by simp [F]) ha₀_ne.symm
    have hnaD : -a₀ ∈ D₀ := hmem_F_erase (-a₀) (by simp [F]) (fun h =>
      ha₀_ne (eq_zero_of_two_mul_eq_zero (odd_v₂ m) (by linear_combination -h)))
    exact (mem_KSet.mp hyK) 0 h0D (-a₀) hnaD (by linear_combination h3a₀)
  · have h0D : (0 : ZMod (v₂ m)) ∈ D₀ := hmem_F_erase 0 (by simp [F]) (neg_ne_zero.mpr ha₀_ne).symm
    have haD : a₀ ∈ D₀ := hmem_F_erase a₀ (by simp [F]) (fun h =>
      ha₀_ne (eq_zero_of_two_mul_eq_zero (odd_v₂ m) (by linear_combination h)))
    exact (mem_KSet.mp hyK) 0 h0D a₀ haD (by linear_combination -h3a₀)

/-! ## Section 4: Exact Derivation of the Second-Moment Linear System -/

/-- The `y`-fiber `{x ∈ ZMod (v₁ m) | (x, y) ∈ D}` of a product PDS `D`. -/
def fiber {m : ℕ} (D : Finset (ZMod (v₁ m) × ZMod (v₂ m))) (y : ZMod (v₂ m)) :
    Finset (ZMod (v₁ m)) :=
  (D.filter (fun p => p.2 = y)).image Prod.fst

@[category API, AMS 5 11]
lemma mem_fiber {m : ℕ} {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))} {x : ZMod (v₁ m)}
    {y : ZMod (v₂ m)} : x ∈ fiber D y ↔ (x, y) ∈ D := by
  unfold fiber
  simp only [mem_image, mem_filter, Prod.exists]
  constructor
  · rintro ⟨x', y', ⟨hmem, rfl⟩, rfl⟩; exact hmem
  · intro h; exact ⟨x, y, ⟨h, rfl⟩, rfl⟩

/-- The known fiber-size weight `T(y) = 1_{D₀}(y) + 2 · 1_{K(D₀)}(y)`. -/
def fiberWeight {m : ℕ} (D₀ : Finset (ZMod (v₂ m))) (y : ZMod (v₂ m)) : ℕ :=
  (if y ∈ D₀ then 1 else 0) + (if y ∈ KSet D₀ then 2 else 0)

/-- If `D₀` is `m`-fixed, then `KSet D₀` and `fiberWeight D₀` are `m`-invariant. -/
@[category API, AMS 5 11]
lemma mem_KSet_mul_m_iff {m : ℕ} {D₀ : Finset (ZMod (v₂ m))}
    (hD₀m : ∀ y ∈ D₀, (m : ZMod (v₂ m)) * y ∈ D₀) (y : ZMod (v₂ m)) :
    (m : ZMod (v₂ m)) * y ∈ KSet D₀ ↔ y ∈ KSet D₀ := by
  have hm_inj : Function.Injective (fun z : ZMod (v₂ m) => (m : ZMod (v₂ m)) * z) :=
    SidonSize4.mul_left_injective_zmod (coprime_m_v₂ m)
  have hD₀_img : D₀.image (fun z => (m : ZMod (v₂ m)) * z) = D₀ := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz; obtain ⟨w, hw, rfl⟩ := mem_image.mp hz; exact hD₀m w hw
    · rw [Finset.card_image_of_injective _ hm_inj]
  simp only [mem_KSet]
  constructor
  · intro h a ha b hb heq
    apply h ((m : ZMod (v₂ m)) * a) (hD₀m a ha) ((m : ZMod (v₂ m)) * b) (hD₀m b hb)
    calc 2 * ((m : ZMod (v₂ m)) * y) = (m : ZMod (v₂ m)) * (2 * y) := by ring
      _ = (m : ZMod (v₂ m)) * (a + b) := by rw [heq]
      _ = (m : ZMod (v₂ m)) * a + (m : ZMod (v₂ m)) * b := by ring
  · intro h a ha b hb heq
    have ha' : a ∈ D₀.image (fun z => (m : ZMod (v₂ m)) * z) := by rwa [hD₀_img]
    have hb' : b ∈ D₀.image (fun z => (m : ZMod (v₂ m)) * z) := by rwa [hD₀_img]
    obtain ⟨a₀, ha₀, rfl⟩ := mem_image.mp ha'
    obtain ⟨b₀, hb₀, rfl⟩ := mem_image.mp hb'
    apply h a₀ ha₀ b₀ hb₀
    apply hm_inj
    calc (m : ZMod (v₂ m)) * (2 * y) = 2 * ((m : ZMod (v₂ m)) * y) := by ring
      _ = (m : ZMod (v₂ m)) * a₀ + (m : ZMod (v₂ m)) * b₀ := heq
      _ = (m : ZMod (v₂ m)) * (a₀ + b₀) := by ring

@[category API, AMS 5 11]
lemma fiberWeight_mul_m {m : ℕ} {D₀ : Finset (ZMod (v₂ m))}
    (hD₀m : ∀ y ∈ D₀, (m : ZMod (v₂ m)) * y ∈ D₀) (y : ZMod (v₂ m)) :
    fiberWeight D₀ ((m : ZMod (v₂ m)) * y) = fiberWeight D₀ y := by
  have hm_inj : Function.Injective (fun z : ZMod (v₂ m) => (m : ZMod (v₂ m)) * z) :=
    SidonSize4.mul_left_injective_zmod (coprime_m_v₂ m)
  have hD₀_img : D₀.image (fun z => (m : ZMod (v₂ m)) * z) = D₀ := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz; obtain ⟨w, hw, rfl⟩ := mem_image.mp hz; exact hD₀m w hw
    · rw [Finset.card_image_of_injective _ hm_inj]
  have hmemD : (m : ZMod (v₂ m)) * y ∈ D₀ ↔ y ∈ D₀ := by
    constructor
    · intro h
      have h' : (m : ZMod (v₂ m)) * y ∈ D₀.image (fun z => (m : ZMod (v₂ m)) * z) := by rwa [hD₀_img]
      obtain ⟨w, hw, hwy⟩ := mem_image.mp h'
      rwa [← hm_inj hwy]
    · exact hD₀m y
  unfold fiberWeight
  simp only [hmemD, mem_KSet_mul_m_iff hD₀m]

/-- Exact characterization of the three fiber cases of an `m`-fixed product PDS `D`
(`SQUARES_PROOF.md`, Eq. (12)). -/
@[category API, AMS 5 11]
lemma fiber_eq_singleton_zero {m : ℕ} (hm : 1 ≤ m) {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))}
    (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
    {y : ZMod (v₂ m)} (hy : y ∈ baerSubplane D) :
    fiber D y = {0} := by
  apply Finset.ext; intro x
  rw [mem_fiber, mem_singleton]
  constructor
  · intro hxy
    by_contra hx0
    have hy_eq := (mem_iff_eq_graphFun hm hD hcard hm_fix hx0 y).mp hxy
    have hyK : y ∈ KSet (baerSubplane D) := by
      rw [hy_eq]; exact graphFun_mem_KSet hm hD hcard hm_fix hx0
    exact Finset.disjoint_left.mp (disjoint_baer_KSet (baerSubplane D)) hy hyK
  · rintro rfl
    exact mem_baerSubplane.mp hy

@[category API, AMS 5 11]
lemma fiber_eq_pair {m : ℕ} (hm : 1 ≤ m) {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))}
    (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
    {x : ZMod (v₁ m)} (hx : x ≠ 0) :
    fiber D (graphFun hm hD hcard hm_fix x) = {x, -x} := by
  have hyK : graphFun hm hD hcard hm_fix x ∈ KSet (baerSubplane D) :=
    graphFun_mem_KSet hm hD hcard hm_fix hx
  have hy_notD : graphFun hm hD hcard hm_fix x ∉ baerSubplane D :=
    fun h => Finset.disjoint_left.mp (disjoint_baer_KSet (baerSubplane D)) h hyK
  apply Finset.ext; intro u
  rw [mem_fiber, mem_insert, mem_singleton]
  constructor
  · intro huy
    have hu0 : u ≠ 0 := by
      intro h0; subst h0; exact hy_notD (mem_baerSubplane.mpr huy)
    have hfu := (mem_iff_eq_graphFun hm hD hcard hm_fix hu0 _).mp huy
    exact (bruck_result10_two_to_one hm hD hcard hm_fix hx hu0).mp hfu
  · rintro (rfl | rfl)
    · exact graphFun_mem hm hD hcard hm_fix hx
    · exact mem_neg_fst_of_mul_m hm hm_fix (graphFun_mem hm hD hcard hm_fix hx)

@[category API, AMS 5 11]
lemma fiber_eq_empty {m : ℕ} (hm : 1 ≤ m) {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))}
    (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
    {y : ZMod (v₂ m)} (hyD : y ∉ baerSubplane D) (hyK : y ∉ KSet (baerSubplane D)) :
    fiber D y = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hxy : (x, y) ∈ D := mem_fiber.mp hx
  by_cases hx0 : x = 0
  · subst hx0; exact hyD (mem_baerSubplane.mpr hxy)
  · have hy_eq := (mem_iff_eq_graphFun hm hD hcard hm_fix hx0 y).mp hxy
    exact hyK (hy_eq ▸ graphFun_mem_KSet hm hD hcard hm_fix hx0)

/-- The cardinality of every fiber `fiber D y` equals the known weight `fiberWeight (baerSubplane D) y`. -/
@[category API, AMS 5 11]
lemma fiber_card_eq_fiberWeight {m : ℕ} (hm : 1 ≤ m) {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))}
    (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
    (y : ZMod (v₂ m)) :
    (fiber D y).card = fiberWeight (baerSubplane D) y := by
  unfold fiberWeight
  by_cases hyD : y ∈ baerSubplane D
  · have hyK : y ∉ KSet (baerSubplane D) :=
      fun h => Finset.disjoint_left.mp (disjoint_baer_KSet (baerSubplane D)) hyD h
    rw [fiber_eq_singleton_zero hm hD hcard hm_fix hyD, if_pos hyD, if_neg hyK]
    simp
  · by_cases hyK : y ∈ KSet (baerSubplane D)
    · obtain ⟨x, hx0, rfl⟩ := bruck_result10_surj hm hD hcard hm_fix y hyK
      have hne : x ≠ -x := fun h =>
        hx0 (eq_zero_of_two_mul_eq_zero (odd_v₁ m) (by linear_combination h))
      rw [fiber_eq_pair hm hD hcard hm_fix hx0, Finset.card_pair hne, if_neg hyD, if_pos hyK]
    · rw [fiber_eq_empty hm hD hcard hm_fix hyD hyK, if_neg hyD, if_neg hyK]
      simp

/-- **Theorem 3.1 (Vanishing of First Moment / Cross-Term Cancellation)**:
For EVERY `y : ZMod (v₂ m)`, the sum of first coordinates in `fiber D y` vanishes in `ZMod (v₁ m)`. -/
@[category API, AMS 5 11]
theorem fiber_sum_eq_zero {m : ℕ} (hm : 1 ≤ m) {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))}
    (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
    (y : ZMod (v₂ m)) :
    ∑ a ∈ fiber D y, a = 0 := by
  by_cases hyD : y ∈ baerSubplane D
  · rw [fiber_eq_singleton_zero hm hD hcard hm_fix hyD]
    simp
  · by_cases hyK : y ∈ KSet (baerSubplane D)
    · obtain ⟨x, hx0, rfl⟩ := bruck_result10_surj hm hD hcard hm_fix y hyK
      have hne : x ≠ -x := fun h =>
        hx0 (eq_zero_of_two_mul_eq_zero (odd_v₁ m) (by linear_combination h))
      rw [fiber_eq_pair hm hD hcard hm_fix hx0, Finset.sum_pair hne]
      exact add_neg_cancel x
    · rw [fiber_eq_empty hm hD hcard hm_fix hyD hyK]
      simp

/-- Any additive homomorphism applied to `fiber D y` also sums to `0`. -/
@[category API, AMS 5 11]
lemma fiber_sum_castHom_eq_zero {m M : ℕ} (hm : 1 ≤ m) (hM : M ∣ v₁ m)
    {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))} (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
    (y : ZMod (v₂ m)) :
    ∑ a ∈ fiber D y, ZMod.castHom hM (ZMod M) a = 0 := by
  rw [← map_sum, fiber_sum_eq_zero hm hD hcard hm_fix y, map_zero]

/-- **Difference-Slice Bijection**: For any product PDS `D`, any `d ≠ 0` in `ZMod (v₂ m)`, and any
function `φ : ZMod (v₁ m) → R`, summing `φ (a - b)` over all `y`, `a ∈ fiber D y`,
`b ∈ fiber D (y - d)` hits every `r : ZMod (v₁ m)` exactly once. -/
@[category API, AMS 5 11]
lemma sum_diff_slice_eq_univ {m : ℕ} {R : Type*} [AddCommMonoid R]
    {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))} (hD : IsProdPDS D)
    {d : ZMod (v₂ m)} (hd : d ≠ 0) (φ : ZMod (v₁ m) → R) :
    ∑ y : ZMod (v₂ m), ∑ a ∈ fiber D y, ∑ b ∈ fiber D (y - d), φ (a - b) =
      ∑ r : ZMod (v₁ m), φ r := by
  set P := (D ×ˢ D).filter (fun pq => pq.1.2 - pq.2.2 = d)
  -- Step 1: ∑ pq ∈ P, φ (pq.1.1 - pq.2.1) = ∑ r, φ r via IsProdPDS bijection
  have h1 : ∑ pq ∈ P, φ (pq.1.1 - pq.2.1) = ∑ r : ZMod (v₁ m), φ r := by
    apply Finset.sum_nbij' (fun pq => pq.1.1 - pq.2.1)
      (fun r => Classical.choose (hD (r, d) (fun h => hd (congrArg Prod.snd h))))
    · intro pq _; exact mem_univ _
    · intro r _
      have hspec := (Classical.choose_spec (hD (r, d) (fun h => hd (congrArg Prod.snd h)))).1
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hspec.1, hspec.2.1⟩, congrArg Prod.snd hspec.2.2.2⟩
    · intro pq hpq
      have hf := mem_filter.mp hpq
      rcases mem_product.mp hf.1 with ⟨hp, hq⟩
      have hdiff2 : pq.1.2 - pq.2.2 = d := hf.2
      have hne : pq.1 ≠ pq.2 := fun h => hd (by rw [← hdiff2, h, sub_self])
      have hspec := (Classical.choose_spec
        (hD (pq.1.1 - pq.2.1, d) (fun h => hd (congrArg Prod.snd h)))).2
      exact (hspec pq ⟨hp, hq, hne, Prod.ext rfl hdiff2⟩).symm
    · intro r _
      have hspec := (Classical.choose_spec (hD (r, d) (fun h => hd (congrArg Prod.snd h)))).1
      exact congrArg Prod.fst hspec.2.2.2
    · intro pq _; rfl
  -- Step 2: Reindex the triple sum over (y, a, b) as a sum over P
  rw [← h1]
  have hsig :
      ∑ s ∈ ((Finset.univ : Finset (ZMod (v₂ m))).sigma (fun y => fiber D y)).sigma
          (fun ya => fiber D (ya.1 - d)), φ (s.1.2 - s.2) =
        ∑ y : ZMod (v₂ m), ∑ a ∈ fiber D y, ∑ b ∈ fiber D (y - d), φ (a - b) := by
    rw [Finset.sum_sigma, Finset.sum_sigma]
  rw [← hsig]
  apply Finset.sum_nbij'
    (fun s => ((s.1.2, s.1.1), (s.2, s.1.1 - d)))
    (fun pq => ⟨⟨pq.1.2, pq.1.1⟩, pq.2.1⟩)
  · intro s hs
    have h1s := mem_sigma.mp hs
    have h2s := mem_sigma.mp h1s.1
    have ha : (s.1.2, s.1.1) ∈ D := mem_fiber.mp h2s.2
    have hb : (s.2, s.1.1 - d) ∈ D := mem_fiber.mp h1s.2
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, by ring⟩
  · intro pq hpq
    have hf := mem_filter.mp hpq
    rcases mem_product.mp hf.1 with ⟨hp, hq⟩
    have hq2 : pq.1.2 - d = pq.2.2 := by linear_combination hf.2
    refine mem_sigma.mpr ⟨mem_sigma.mpr ⟨mem_univ _, mem_fiber.mpr hp⟩, ?_⟩
    rw [hq2]
    exact mem_fiber.mpr hq
  · intro s _; rfl
  · intro pq hpq
    have hf := mem_filter.mp hpq
    have hq2 : pq.1.2 - d = pq.2.2 := by linear_combination hf.2
    apply Prod.ext
    · exact Prod.ext rfl rfl
    · exact Prod.ext rfl hq2
  · intro s _; rfl

/-- The squared coordinate `z(y) = x(y)² mod M` for `y ∈ K(baerSubplane D)` (and `0` otherwise). -/
noncomputable def zSq {m M : ℕ} (hm : 1 ≤ m) (hM : M ∣ v₁ m)
    {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))} (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
    (y : ZMod (v₂ m)) : ZMod M :=
  if hy : y ∈ KSet (baerSubplane D) then
    (ZMod.castHom hM (ZMod M) (Classical.choose (bruck_result10_surj hm hD hcard hm_fix y hy))) ^ 2
  else 0

/-- For any `x ≠ 0`, `zSq (f_D x) = (π x)²` in `ZMod M` (independent of sign `±x`). -/
@[category API, AMS 5 11]
lemma zSq_graphFun {m M : ℕ} (hm : 1 ≤ m) (hM : M ∣ v₁ m)
    {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))} (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
    {x : ZMod (v₁ m)} (hx : x ≠ 0) :
    zSq hm hM hD hcard hm_fix (graphFun hm hD hcard hm_fix x) =
      (ZMod.castHom hM (ZMod M) x) ^ 2 := by
  have hyK := graphFun_mem_KSet hm hD hcard hm_fix hx
  unfold zSq
  rw [dif_pos hyK]
  set x' := Classical.choose (bruck_result10_surj hm hD hcard hm_fix _ hyK)
  have hx' : x' ≠ 0 ∧ graphFun hm hD hcard hm_fix x' = graphFun hm hD hcard hm_fix x :=
    Classical.choose_spec (bruck_result10_surj hm hD hcard hm_fix _ hyK)
  rcases (bruck_result10_two_to_one hm hD hcard hm_fix hx hx'.1).mp hx'.2.symm with hx_eq | hneg
  · rw [hx_eq]
  · rw [hneg, map_neg, neg_sq]

/-- Equivariance of `zSq` under the multiplier `m`: `zSq (m * y) = m² * zSq y` in `ZMod M`. -/
@[category API, AMS 5 11]
lemma zSq_mul_m {m M : ℕ} (hm : 1 ≤ m) (hM : M ∣ v₁ m)
    {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))} (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
    (y : ZMod (v₂ m)) :
    zSq hm hM hD hcard hm_fix ((m : ZMod (v₂ m)) * y) =
      (m : ZMod M) ^ 2 * zSq hm hM hD hcard hm_fix y := by
  have hBaer_m : ∀ z ∈ baerSubplane D, (m : ZMod (v₂ m)) * z ∈ baerSubplane D := by
    intro z hz; rw [mem_baerSubplane] at hz ⊢; simpa using hm_fix 0 z hz
  by_cases hyK : y ∈ KSet (baerSubplane D)
  · obtain ⟨x, hx0, rfl⟩ := bruck_result10_surj hm hD hcard hm_fix y hyK
    have hmx0 : (m : ZMod (v₁ m)) * x ≠ 0 := fun h0 =>
      hx0 (SidonSize4.mul_left_injective_zmod (coprime_m_v₁ m hm) (by simpa using h0))
    rw [← bruck_result8_mul_m hm hD hcard hm_fix hx0,
      zSq_graphFun hm hM hD hcard hm_fix hmx0,
      zSq_graphFun hm hM hD hcard hm_fix hx0,
      map_mul, map_natCast, mul_pow]
  · have hmyK : (m : ZMod (v₂ m)) * y ∉ KSet (baerSubplane D) := by
      rwa [mem_KSet_mul_m_iff hBaer_m]
    unfold zSq
    rw [dif_neg hmyK, dif_neg hyK, mul_zero]

/-- On every fiber `fiber D y`, `∑ a ∈ fiber D y, (π a)² = 2 * zSq y` in `ZMod M`. -/
@[category API, AMS 5 11]
lemma fiber_sq_sum_eq {m M : ℕ} (hm : 1 ≤ m) (hM : M ∣ v₁ m)
    {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))} (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
    (y : ZMod (v₂ m)) :
    ∑ a ∈ fiber D y, (ZMod.castHom hM (ZMod M) a) ^ 2 = 2 * zSq hm hM hD hcard hm_fix y := by
  by_cases hyD : y ∈ baerSubplane D
  · have hyK : y ∉ KSet (baerSubplane D) :=
      fun h => Finset.disjoint_left.mp (disjoint_baer_KSet (baerSubplane D)) hyD h
    rw [fiber_eq_singleton_zero hm hD hcard hm_fix hyD]
    unfold zSq
    rw [dif_neg hyK]
    simp
  · by_cases hyK : y ∈ KSet (baerSubplane D)
    · obtain ⟨x, hx0, rfl⟩ := bruck_result10_surj hm hD hcard hm_fix y hyK
      have hne : x ≠ -x := fun h =>
        hx0 (eq_zero_of_two_mul_eq_zero (odd_v₁ m) (by linear_combination h))
      rw [fiber_eq_pair hm hD hcard hm_fix hx0, Finset.sum_pair hne,
        zSq_graphFun hm hM hD hcard hm_fix hx0, map_neg, neg_sq]
      ring
    · rw [fiber_eq_empty hm hD hcard hm_fix hyD hyK]
      unfold zSq
      rw [dif_neg hyK]
      simp

/-- **Master Second-Moment Equation (`SQUARES_PROOF.md`, Eq. (17))**:
For any `m ≥ 1`, any divisor `M ∣ v₁ m`, any `m`-fixed product PDS `D` of size `m² + 1`, and any
nonzero `d : ZMod (v₂ m)`,
`2 * ∑ y ∈ KSet (baerSubplane D), zSq y * (T(y + d) + T(y - d)) = ∑ r : ZMod (v₁ m), (π r)²`
in `ZMod M`. -/
@[category API, AMS 5 11]
theorem second_moment_master_eq {m M : ℕ} (hm : 1 ≤ m) (hM : M ∣ v₁ m)
    {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))} (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
    {d : ZMod (v₂ m)} (hd : d ≠ 0) :
    2 * ∑ y ∈ KSet (baerSubplane D),
        zSq hm hM hD hcard hm_fix y *
          ((fiberWeight (baerSubplane D) (y + d) + fiberWeight (baerSubplane D) (y - d) : ℕ) : ZMod M) =
      ∑ r : ZMod (v₁ m), (ZMod.castHom hM (ZMod M) r) ^ 2 := by
  let π : ZMod (v₁ m) →+* ZMod M := ZMod.castHom hM (ZMod M)
  -- Start from the difference-slice bijection for φ(x) = (π x)²
  have hslice := sum_diff_slice_eq_univ hD hd (fun r => (π r) ^ 2)
  rw [← hslice]
  -- Expand each inner double sum using cross-term cancellation (Theorem 3.1)!
  have hinner : ∀ y : ZMod (v₂ m),
      ∑ a ∈ fiber D y, ∑ b ∈ fiber D (y - d), (π (a - b)) ^ 2 =
        2 * zSq hm hM hD hcard hm_fix y * (fiberWeight (baerSubplane D) (y - d) : ZMod M) +
        2 * zSq hm hM hD hcard hm_fix (y - d) * (fiberWeight (baerSubplane D) y : ZMod M) := by
    intro y
    have hexp : ∀ a b : ZMod (v₁ m),
        (π (a - b)) ^ 2 = (π a) ^ 2 - 2 * π a * π b + (π b) ^ 2 := by
      intro a b; rw [map_sub]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hcross : ∑ a ∈ fiber D y, ∑ b ∈ fiber D (y - d), 2 * π a * π b = 0 := by
      have hsum_zero : ∑ b ∈ fiber D (y - d), π b = 0 :=
        fiber_sum_castHom_eq_zero hm hM hD hcard hm_fix (y - d)
      have hfactor : ∀ a : ZMod (v₁ m),
          ∑ b ∈ fiber D (y - d), 2 * π a * π b = 2 * π a * ∑ b ∈ fiber D (y - d), π b :=
        fun a => (Finset.mul_sum _ _ _).symm
      simp_rw [hfactor, hsum_zero, mul_zero, Finset.sum_const_zero]
    rw [hcross, sub_zero]
    rw [← Finset.mul_sum, fiber_sq_sum_eq hm hM hD hcard hm_fix y,
      fiber_sq_sum_eq hm hM hD hcard hm_fix (y - d),
      fiber_card_eq_fiberWeight hm hD hcard hm_fix y,
      fiber_card_eq_fiberWeight hm hD hcard hm_fix (y - d)]
    ring
  simp_rw [hinner, Finset.sum_add_distrib]
  -- Reindex the second sum via y' = y - d (so y = y' + d)
  have hshift :
      ∑ y : ZMod (v₂ m),
          2 * zSq hm hM hD hcard hm_fix (y - d) * (fiberWeight (baerSubplane D) y : ZMod M) =
        ∑ y : ZMod (v₂ m),
          2 * zSq hm hM hD hcard hm_fix y * (fiberWeight (baerSubplane D) (y + d) : ZMod M) := by
    refine Fintype.sum_equiv (Equiv.subRight d) _ _ ?_
    intro y
    simp only [Equiv.subRight_apply, sub_add_cancel]
  rw [hshift, ← Finset.sum_add_distrib]
  -- Restrict the univ sum to KSet (baerSubplane D) since zSq y = 0 outside KSet
  have hcombine :
      ∑ y : ZMod (v₂ m),
          (2 * zSq hm hM hD hcard hm_fix y * (fiberWeight (baerSubplane D) (y - d) : ZMod M) +
           2 * zSq hm hM hD hcard hm_fix y * (fiberWeight (baerSubplane D) (y + d) : ZMod M)) =
        2 * ∑ y : ZMod (v₂ m),
          zSq hm hM hD hcard hm_fix y *
            ((fiberWeight (baerSubplane D) (y + d) + fiberWeight (baerSubplane D) (y - d) : ℕ) : ZMod M) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    push_cast
    ring
  rw [hcombine]
  congr 1
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro y _ hyK
  unfold zSq
  rw [dif_neg hyK, zero_mul]

/-- Elementary sum-of-squares formula: `6 * ∑ r < n, r² = (n - 1) * n * (2 * n - 1)`. -/
@[category API, AMS 5 11]
lemma sum_range_sq_mul_six (n : ℕ) :
    6 * ∑ r ∈ Finset.range n, r ^ 2 = (n - 1) * n * (2 * n - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.add_sub_cancel]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have h2k : 1 ≤ 2 * k := by omega
      have h2k1 : 1 ≤ 2 * (k + 1) := by omega
      zify [hk1, h2k, h2k1]
      ring

/-- Relating `∑ r : ZMod n, (π r)²` to `((∑ r < n, r²) : ZMod M)`. -/
@[category API, AMS 5 11]
lemma sum_univ_castHom_sq {n M : ℕ} [NeZero n] (hM : M ∣ n) :
    ∑ r : ZMod n, (ZMod.castHom hM (ZMod M) r) ^ 2 =
      ((∑ r ∈ Finset.range n, r ^ 2 : ℕ) : ZMod M) := by
  rw [Nat.cast_sum]
  have h1 : ∑ r : ZMod n, (ZMod.castHom hM (ZMod M) r) ^ 2 =
      ∑ r : ZMod n, ((r.val : ℕ) : ZMod M) ^ 2 := by
    apply Finset.sum_congr rfl
    intro r _
    have hr : ZMod.castHom hM (ZMod M) r = ((r.val : ℕ) : ZMod M) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val r]
      exact map_natCast (ZMod.castHom hM (ZMod M)) r.val
    rw [hr]
  rw [h1]
  symm
  refine Finset.sum_nbij' (fun k : ℕ => (k : ZMod n)) (fun r : ZMod n => r.val) ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact mem_univ _
  · intro r _; exact mem_range.mpr r.val_lt
  · intro k hk; exact ZMod.val_natCast_of_lt (mem_range.mp hk)
  · intro r _; exact ZMod.natCast_zmod_val r
  · intro k hk
    rw [ZMod.val_natCast_of_lt (mem_range.mp hk)]
    push_cast
    rfl

/-- **Homogeneous Second-Moment Linear System (`SQUARES_PROOF.md`, Eq. (18))**:
For ANY `m ≥ 1`, ANY divisor `M ∣ v₁ m` with `Nat.Coprime 6 M` (in particular every prime power
`p^e ∣ v₁ m` with `p > 3`), and ANY `d ≠ 0` in `ZMod (v₂ m)`,
`∑ y ∈ KSet (baerSubplane D), zSq y * (T(y + d) + T(y - d)) = 0` in `ZMod M`. -/
@[category API, AMS 5 11]
theorem second_moment_homogeneous {m M : ℕ} (hm : 1 ≤ m) (hM : M ∣ v₁ m)
    (hcop6 : Nat.Coprime 6 M)
    {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))} (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
    {d : ZMod (v₂ m)} (hd : d ≠ 0) :
    ∑ y ∈ KSet (baerSubplane D),
      zSq hm hM hD hcard hm_fix y *
        ((fiberWeight (baerSubplane D) (y + d) + fiberWeight (baerSubplane D) (y - d) : ℕ) : ZMod M) = 0 := by
  have hmaster := second_moment_master_eq hm hM hD hcard hm_fix hd
  rw [sum_univ_castHom_sq hM] at hmaster
  have hrhs0 : ((∑ r ∈ Finset.range (v₁ m), r ^ 2 : ℕ) : ZMod M) = 0 := by
    have h6 : ((6 : ℕ) : ZMod M) * ((∑ r ∈ Finset.range (v₁ m), r ^ 2 : ℕ) : ZMod M) = 0 := by
      rw [← Nat.cast_mul, sum_range_sq_mul_six]
      have hdvd : M ∣ (v₁ m - 1) * v₁ m * (2 * v₁ m - 1) :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hM _) _
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    exact SidonSize4.mul_left_injective_zmod hcop6 (by simpa using h6)
  rw [hrhs0] at hmaster
  have hcop2 : Nat.Coprime 2 M := Nat.Coprime.coprime_dvd_left (by decide : 2 ∣ 6) hcop6
  exact SidonSize4.mul_left_injective_zmod hcop2 (by simpa using hmaster)

/-- **Inhomogeneous Mod-3 Second-Moment Linear System (`SQUARES_PROOF.md`, Eq. (19))**:
When `m % 3 = 2` (so `3 ∣ v₁ m` and `0 ∈ KSet (baerSubplane D)`), for EVERY `d ≠ 0` in `ZMod (v₂ m)`,
`∑ y ∈ (KSet (baerSubplane D)).erase 0, zSq y * (T(y + d) + T(y - d)) = 1 - (T(d) + T(-d))`
in `ZMod 3`. -/
@[category API, AMS 5 11]
theorem second_moment_mod_three {m : ℕ} (hm : 1 ≤ m) (hm3 : m % 3 = 2)
    {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))} (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
    {d : ZMod (v₂ m)} (hd : d ≠ 0) :
    let h3 : 3 ∣ v₁ m := (three_dvd_v₁_iff m hm).mpr hm3
    ∑ y ∈ (KSet (baerSubplane D)).erase 0,
      zSq hm h3 hD hcard hm_fix y *
        ((fiberWeight (baerSubplane D) (y + d) + fiberWeight (baerSubplane D) (y - d) : ℕ) : ZMod 3) =
      1 - ((fiberWeight (baerSubplane D) d + fiberWeight (baerSubplane D) (-d) : ℕ) : ZMod 3) := by
  have h3 : 3 ∣ v₁ m := (three_dvd_v₁_iff m hm).mpr hm3
  have hmaster := second_moment_master_eq hm h3 hD hcard hm_fix hd
  rw [sum_univ_castHom_sq h3] at hmaster
  have hrhs2 : ((∑ r ∈ Finset.range (v₁ m), r ^ 2 : ℕ) : ZMod 3) = 2 := by
    have h6 := sum_range_sq_mul_six (v₁ m)
    have h9 := v₁_mod_nine_of_mod_three_eq_two m hm3
    have hv1_pos : 1 ≤ v₁ m := v₁_pos m
    set S := ∑ r ∈ Finset.range (v₁ m), r ^ 2
    have h2S : 2 * S = (v₁ m - 1) * (v₁ m / 3) * (2 * v₁ m - 1) := by
      have hv3 : 3 * (v₁ m / 3) = v₁ m := Nat.mul_div_cancel' h3
      have : 6 * S = 3 * ((v₁ m - 1) * (v₁ m / 3) * (2 * v₁ m - 1)) := by
        calc 6 * S = (v₁ m - 1) * v₁ m * (2 * v₁ m - 1) := h6
          _ = (v₁ m - 1) * (3 * (v₁ m / 3)) * (2 * v₁ m - 1) := by rw [hv3]
          _ = 3 * ((v₁ m - 1) * (v₁ m / 3) * (2 * v₁ m - 1)) := by ring
      omega
    have hmod3 : (2 * S) % 3 = 1 := by
      rw [h2S]
      have h1 : (v₁ m - 1) % 3 = 2 := by omega
      have h2 : (v₁ m / 3) % 3 = 1 := by omega
      have h3' : (2 * v₁ m - 1) % 3 = 2 := by omega
      rw [Nat.mul_mod, Nat.mul_mod (v₁ m - 1), h1, h2, h3']
    have hSmod3 : S % 3 = 2 := by omega
    rw [← ZMod.natCast_mod S 3, hSmod3]
    rfl
  rw [hrhs2] at hmaster
  have hsum1 : ∑ y ∈ KSet (baerSubplane D),
      zSq hm h3 hD hcard hm_fix y *
        ((fiberWeight (baerSubplane D) (y + d) + fiberWeight (baerSubplane D) (y - d) : ℕ) : ZMod 3) = 1 := by
    have hcop23 : Nat.Coprime 2 3 := by decide
    apply SidonSize4.mul_left_injective_zmod hcop23
    simpa using hmaster
  obtain ⟨hx₀_ne, hfx₀, _, h0K, _⟩ := huang_schmidt_lemma14 hm hm3 hD hcard hm_fix
  have hz0 : zSq hm h3 hD hcard hm_fix 0 = 1 := by
    rw [← hfx₀, zSq_graphFun hm h3 hD hcard hm_fix hx₀_ne]
    rw [map_natCast]
    have hq3 : (v₁ m / 3) % 3 = 1 := v₁_div_three_mod_three m hm3
    rw [← ZMod.natCast_mod (v₁ m / 3) 3, hq3]
    norm_num
  rw [← Finset.add_sum_erase _ _ h0K, hz0, one_mul, zero_add, zero_sub] at hsum1
  linear_combination hsum1

/-- The orbit weight triple `(c₀, c₁, c₂)` for an `⟨m⟩`-orbit `(y, m*y, m²*y)` and difference `d`. -/
def orbitTriple {m : ℕ} (D₀ : Finset (ZMod (v₂ m))) (d y : ZMod (v₂ m)) : ℕ × ℕ × ℕ :=
  (fiberWeight D₀ (y + d) + fiberWeight D₀ (y - d),
   fiberWeight D₀ ((m : ZMod (v₂ m)) * y + d) + fiberWeight D₀ ((m : ZMod (v₂ m)) * y - d),
   fiberWeight D₀ ((m : ZMod (v₂ m)) ^ 2 * y + d) + fiberWeight D₀ ((m : ZMod (v₂ m)) ^ 2 * y - d))

/-- A finite set `Y_reps` is a complete set of `⟨m⟩`-orbit representatives of `S ⊆ ZMod (v₂ m)`
if every `y ∈ S` has a unique representation `y = m^k * y₀` with `y₀ ∈ Y_reps` and `k : Fin 3`. -/
def IsOrbitReps {m : ℕ} (S Y_reps : Finset (ZMod (v₂ m))) : Prop :=
  (∀ y₀ ∈ Y_reps, ∀ k : Fin 3, (m : ZMod (v₂ m)) ^ (k : ℕ) * y₀ ∈ S) ∧
  (∀ y ∈ S, ∃! p : ZMod (v₂ m) × Fin 3, p.1 ∈ Y_reps ∧ (m : ZMod (v₂ m)) ^ (p.2 : ℕ) * p.1 = y)

/-- **Orbit-Reduced Homogeneous Second-Moment Equation (`SQUARES_PROOF.md`, Eq. (20))**:
For `M ∣ v₁ m` with `Nat.Coprime 6 M`, `w = (m : ZMod M)²`, and any `⟨m⟩`-orbit representatives
`Y_reps` of `(KSet (baerSubplane D)).erase 0`,
`∑ y ∈ Y_reps, zSq y * (c₀ + w * c₁ + w² * c₂) = 0` in `ZMod M`. -/
@[category API, AMS 5 11]
theorem second_moment_orbit_homogeneous {m M : ℕ} (hm : 1 ≤ m) (hM : M ∣ v₁ m)
    (hcop6 : Nat.Coprime 6 M)
    {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))} (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
    {Y_reps : Finset (ZMod (v₂ m))}
    (hreps : IsOrbitReps ((KSet (baerSubplane D)).erase 0) Y_reps)
    {d : ZMod (v₂ m)} (hd : d ≠ 0) :
    let w : ZMod M := (m : ZMod M) ^ 2
    ∑ y ∈ Y_reps,
      zSq hm hM hD hcard hm_fix y *
        (((orbitTriple (baerSubplane D) d y).1 : ZMod M) +
          w * ((orbitTriple (baerSubplane D) d y).2.1 : ZMod M) +
          w ^ 2 * ((orbitTriple (baerSubplane D) d y).2.2 : ZMod M)) = 0 := by
  have hhom := second_moment_homogeneous hm hM hcop6 hD hcard hm_fix hd
  have hz0_zero : zSq hm hM hD hcard hm_fix 0 = 0 := by
    by_cases h0K : (0 : ZMod (v₂ m)) ∈ KSet (baerSubplane D)
    · obtain ⟨x, hx0, hfx⟩ := bruck_result10_surj hm hD hcard hm_fix 0 h0K
      have hmx_eq : graphFun hm hD hcard hm_fix ((m : ZMod (v₁ m)) * x) =
          graphFun hm hD hcard hm_fix x := by
        rw [bruck_result8_mul_m hm hD hcard hm_fix hx0, hfx, mul_zero]
      have hmx0 : (m : ZMod (v₁ m)) * x ≠ 0 := fun h0 =>
        hx0 (SidonSize4.mul_left_injective_zmod (coprime_m_v₁ m hm) (by simpa using h0))
      have hmx_neg : (m : ZMod (v₁ m)) * x = -x := by
        rcases (bruck_result10_two_to_one hm hD hcard hm_fix hx0 hmx0).mp hmx_eq.symm with h | h
        · exact (domain_mul_m_ne_self hm hx0 h).elim
        · exact h
      obtain ⟨hm3, hx_eq⟩ := (domain_mul_m_eq_neg_iff hm hx0).mp hmx_neg
      have hdiv3 : 3 ∣ v₁ m := (three_dvd_v₁_iff m hm).mpr hm3
      have hcop3M : Nat.Coprime 3 M := Nat.Coprime.coprime_dvd_left (by decide : 3 ∣ 6) hcop6
      have hM_div3 : M ∣ v₁ m / 3 := by
        have h1 : M ∣ 3 * (v₁ m / 3) := by rwa [Nat.mul_div_cancel' hdiv3]
        exact hcop3M.symm.dvd_of_dvd_mul_left h1
      have hcast0 : ZMod.castHom hM (ZMod M) ((v₁ m / 3 : ℕ) : ZMod (v₁ m)) = 0 := by
        rw [map_natCast]
        exact (ZMod.natCast_eq_zero_iff _ _).mpr hM_div3
      rw [← hfx, zSq_graphFun hm hM hD hcard hm_fix hx0]
      rcases hx_eq with rfl | rfl
      · rw [hcast0]; ring
      · rw [map_neg, hcast0]; ring
    · unfold zSq; rw [dif_neg h0K]
  have hhom_erase : ∑ y ∈ (KSet (baerSubplane D)).erase 0,
      zSq hm hM hD hcard hm_fix y *
        ((fiberWeight (baerSubplane D) (y + d) + fiberWeight (baerSubplane D) (y - d) : ℕ) : ZMod M) = 0 := by
    by_cases h0K : (0 : ZMod (v₂ m)) ∈ KSet (baerSubplane D)
    · rw [← Finset.add_sum_erase _ _ h0K, hz0_zero, zero_mul, zero_add] at hhom
      exact hhom
    · rwa [Finset.erase_eq_of_notMem h0K]
  rw [← hhom_erase]
  have hbij : ∑ y ∈ (KSet (baerSubplane D)).erase 0,
        zSq hm hM hD hcard hm_fix y *
          ((fiberWeight (baerSubplane D) (y + d) + fiberWeight (baerSubplane D) (y - d) : ℕ) : ZMod M) =
      ∑ p ∈ Y_reps ×ˢ (Finset.univ : Finset (Fin 3)),
        zSq hm hM hD hcard hm_fix ((m : ZMod (v₂ m)) ^ (p.2 : ℕ) * p.1) *
          ((fiberWeight (baerSubplane D) ((m : ZMod (v₂ m)) ^ (p.2 : ℕ) * p.1 + d) +
            fiberWeight (baerSubplane D) ((m : ZMod (v₂ m)) ^ (p.2 : ℕ) * p.1 - d) : ℕ) : ZMod M) := by
    symm
    apply Finset.sum_nbij' (fun p => (m : ZMod (v₂ m)) ^ (p.2 : ℕ) * p.1)
      (fun y => if hy : y ∈ (KSet (baerSubplane D)).erase 0 then Classical.choose (hreps.2 y hy) else (0, 0))
    · intro p hp
      rcases mem_product.mp hp with ⟨hy₀, _⟩
      exact hreps.1 p.1 hy₀ p.2
    · intro y hy
      rw [dif_pos hy]
      exact mem_product.mpr ⟨(Classical.choose_spec (hreps.2 y hy)).1.1, mem_univ _⟩
    · intro p hp
      rcases mem_product.mp hp with ⟨hy₀, _⟩
      have hmem := hreps.1 p.1 hy₀ p.2
      rw [dif_pos hmem]
      exact ((Classical.choose_spec (hreps.2 _ hmem)).2 p ⟨hy₀, rfl⟩).symm
    · intro y hy
      rw [dif_pos hy]
      exact (Classical.choose_spec (hreps.2 y hy)).1.2
    · intro _ _; rfl
  rw [hbij, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro y _
  rw [Fin.sum_univ_three]
  have hz1 := zSq_mul_m hm hM hD hcard hm_fix y
  have hz2 : zSq hm hM hD hcard hm_fix ((m : ZMod (v₂ m)) ^ 2 * y) =
      ((m : ZMod M) ^ 2) ^ 2 * zSq hm hM hD hcard hm_fix y := by
    calc zSq hm hM hD hcard hm_fix ((m : ZMod (v₂ m)) ^ 2 * y)
        = zSq hm hM hD hcard hm_fix ((m : ZMod (v₂ m)) * ((m : ZMod (v₂ m)) * y)) := by ring_nf
      _ = (m : ZMod M) ^ 2 * zSq hm hM hD hcard hm_fix ((m : ZMod (v₂ m)) * y) :=
            zSq_mul_m hm hM hD hcard hm_fix _
      _ = ((m : ZMod M) ^ 2) ^ 2 * zSq hm hM hD hcard hm_fix y := by rw [hz1]; ring
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, one_mul, pow_one, hz1, hz2, orbitTriple]
  push_cast
  ring

/-- **Orbit-Reduced Mod-3 Second-Moment Equation (`SQUARES_PROOF.md`, Eq. (21))**:
When `m % 3 = 2`, for any `⟨m⟩`-orbit representatives `Y_reps` of `(KSet (baerSubplane D)).erase 0`,
`∑ y ∈ Y_reps, zSq y * (c₀ + c₁ + c₂) = 1 - (T(d) + T(-d))` in `ZMod 3`. -/
@[category API, AMS 5 11]
theorem second_moment_orbit_mod_three {m : ℕ} (hm : 1 ≤ m) (hm3 : m % 3 = 2)
    {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))} (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
    {Y_reps : Finset (ZMod (v₂ m))}
    (hreps : IsOrbitReps ((KSet (baerSubplane D)).erase 0) Y_reps)
    {d : ZMod (v₂ m)} (hd : d ≠ 0) :
    let h3 : 3 ∣ v₁ m := (three_dvd_v₁_iff m hm).mpr hm3
    ∑ y ∈ Y_reps,
      zSq hm h3 hD hcard hm_fix y *
        (((orbitTriple (baerSubplane D) d y).1 : ZMod 3) +
          ((orbitTriple (baerSubplane D) d y).2.1 : ZMod 3) +
          ((orbitTriple (baerSubplane D) d y).2.2 : ZMod 3)) =
      1 - ((fiberWeight (baerSubplane D) d + fiberWeight (baerSubplane D) (-d) : ℕ) : ZMod 3) := by
  have h3 : 3 ∣ v₁ m := (three_dvd_v₁_iff m hm).mpr hm3
  have hm_sq_mod3 : (m : ZMod 3) ^ 2 = 1 := by
    rw [← ZMod.natCast_mod m 3, hm3]
    decide
  have hmod3 := second_moment_mod_three hm hm3 hD hcard hm_fix hd
  rw [← hmod3]
  have hbij : ∑ y ∈ (KSet (baerSubplane D)).erase 0,
        zSq hm h3 hD hcard hm_fix y *
          ((fiberWeight (baerSubplane D) (y + d) + fiberWeight (baerSubplane D) (y - d) : ℕ) : ZMod 3) =
      ∑ p ∈ Y_reps ×ˢ (Finset.univ : Finset (Fin 3)),
        zSq hm h3 hD hcard hm_fix ((m : ZMod (v₂ m)) ^ (p.2 : ℕ) * p.1) *
          ((fiberWeight (baerSubplane D) ((m : ZMod (v₂ m)) ^ (p.2 : ℕ) * p.1 + d) +
            fiberWeight (baerSubplane D) ((m : ZMod (v₂ m)) ^ (p.2 : ℕ) * p.1 - d) : ℕ) : ZMod 3) := by
    symm
    apply Finset.sum_nbij' (fun p => (m : ZMod (v₂ m)) ^ (p.2 : ℕ) * p.1)
      (fun y => if hy : y ∈ (KSet (baerSubplane D)).erase 0 then Classical.choose (hreps.2 y hy) else (0, 0))
    · intro p hp
      rcases mem_product.mp hp with ⟨hy₀, _⟩
      exact hreps.1 p.1 hy₀ p.2
    · intro y hy
      rw [dif_pos hy]
      exact mem_product.mpr ⟨(Classical.choose_spec (hreps.2 y hy)).1.1, mem_univ _⟩
    · intro p hp
      rcases mem_product.mp hp with ⟨hy₀, _⟩
      have hmem := hreps.1 p.1 hy₀ p.2
      rw [dif_pos hmem]
      exact ((Classical.choose_spec (hreps.2 _ hmem)).2 p ⟨hy₀, rfl⟩).symm
    · intro y hy
      rw [dif_pos hy]
      exact (Classical.choose_spec (hreps.2 y hy)).1.2
    · intro _ _; rfl
  rw [hbij, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro y _
  rw [Fin.sum_univ_three]
  have hz1 : zSq hm h3 hD hcard hm_fix ((m : ZMod (v₂ m)) * y) = zSq hm h3 hD hcard hm_fix y := by
    rw [zSq_mul_m, hm_sq_mod3, one_mul]
  have hz2 : zSq hm h3 hD hcard hm_fix ((m : ZMod (v₂ m)) ^ 2 * y) = zSq hm h3 hD hcard hm_fix y := by
    calc zSq hm h3 hD hcard hm_fix ((m : ZMod (v₂ m)) ^ 2 * y)
        = zSq hm h3 hD hcard hm_fix ((m : ZMod (v₂ m)) * ((m : ZMod (v₂ m)) * y)) := by ring_nf
      _ = zSq hm h3 hD hcard hm_fix ((m : ZMod (v₂ m)) * y) := by rw [zSq_mul_m, hm_sq_mod3, one_mul]
      _ = zSq hm h3 hD hcard hm_fix y := hz1
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, one_mul, pow_one, hz1, hz2, orbitTriple]
  push_cast
  ring

/-- **Row Redundancy under Negation (`SQUARES_PROOF.md`, §3.4)**:
Replacing `d` by `-d` leaves the orbit triple `(c₀, c₁, c₂)` identical. -/
@[category API, AMS 5 11]
lemma orbitTriple_neg {m : ℕ} (D₀ : Finset (ZMod (v₂ m))) (d y : ZMod (v₂ m)) :
    orbitTriple D₀ (-d) y = orbitTriple D₀ d y := by
  unfold orbitTriple
  have h : ∀ z : ZMod (v₂ m),
      fiberWeight D₀ (z + -d) + fiberWeight D₀ (z - -d) =
        fiberWeight D₀ (z + d) + fiberWeight D₀ (z - d) := fun z => by
    rw [sub_neg_eq_add, ← sub_eq_add_neg, add_comm]
  exact Prod.ext (h y) (Prod.ext (h ((m : ZMod (v₂ m)) * y)) (h ((m : ZMod (v₂ m)) ^ 2 * y)))

/-- **Row Redundancy under `m`-Multiplication (`SQUARES_PROOF.md`, §3.4)**:
For an `m`-fixed `D₀`, replacing `d` by `m * d` cyclically shifts `(c₀, c₁, c₂) ↦ (c₂, c₀, c₁)`. -/
@[category API, AMS 5 11]
lemma orbitTriple_mul_m {m : ℕ} {D₀ : Finset (ZMod (v₂ m))}
    (hD₀m : ∀ z ∈ D₀, (m : ZMod (v₂ m)) * z ∈ D₀) (d y : ZMod (v₂ m)) :
    orbitTriple D₀ ((m : ZMod (v₂ m)) * d) y =
      ((orbitTriple D₀ d y).2.2, (orbitTriple D₀ d y).1, (orbitTriple D₀ d y).2.1) := by
  unfold orbitTriple
  have hm3 : (m : ZMod (v₂ m)) ^ 3 = 1 := m_cube_mod_v₂ m
  have h1 : fiberWeight D₀ (y + (m : ZMod (v₂ m)) * d) =
      fiberWeight D₀ ((m : ZMod (v₂ m)) ^ 2 * y + d) := by
    have heq : (m : ZMod (v₂ m)) * ((m : ZMod (v₂ m)) ^ 2 * y + d) =
        y + (m : ZMod (v₂ m)) * d := by
      calc (m : ZMod (v₂ m)) * ((m : ZMod (v₂ m)) ^ 2 * y + d)
          = (m : ZMod (v₂ m)) ^ 3 * y + (m : ZMod (v₂ m)) * d := by ring
        _ = y + (m : ZMod (v₂ m)) * d := by rw [hm3, one_mul]
    rw [← heq, fiberWeight_mul_m hD₀m]
  have h2 : fiberWeight D₀ (y - (m : ZMod (v₂ m)) * d) =
      fiberWeight D₀ ((m : ZMod (v₂ m)) ^ 2 * y - d) := by
    have heq : (m : ZMod (v₂ m)) * ((m : ZMod (v₂ m)) ^ 2 * y - d) =
        y - (m : ZMod (v₂ m)) * d := by
      calc (m : ZMod (v₂ m)) * ((m : ZMod (v₂ m)) ^ 2 * y - d)
          = (m : ZMod (v₂ m)) ^ 3 * y - (m : ZMod (v₂ m)) * d := by ring
        _ = y - (m : ZMod (v₂ m)) * d := by rw [hm3, one_mul]
    rw [← heq, fiberWeight_mul_m hD₀m]
  have h3 : fiberWeight D₀ ((m : ZMod (v₂ m)) * y + (m : ZMod (v₂ m)) * d) =
      fiberWeight D₀ (y + d) := by
    rw [← mul_add, fiberWeight_mul_m hD₀m]
  have h4 : fiberWeight D₀ ((m : ZMod (v₂ m)) * y - (m : ZMod (v₂ m)) * d) =
      fiberWeight D₀ (y - d) := by
    rw [← mul_sub, fiberWeight_mul_m hD₀m]
  have h5 : fiberWeight D₀ ((m : ZMod (v₂ m)) ^ 2 * y + (m : ZMod (v₂ m)) * d) =
      fiberWeight D₀ ((m : ZMod (v₂ m)) * y + d) := by
    have heq : (m : ZMod (v₂ m)) ^ 2 * y + (m : ZMod (v₂ m)) * d =
        (m : ZMod (v₂ m)) * ((m : ZMod (v₂ m)) * y + d) := by ring
    rw [heq, fiberWeight_mul_m hD₀m]
  have h6 : fiberWeight D₀ ((m : ZMod (v₂ m)) ^ 2 * y - (m : ZMod (v₂ m)) * d) =
      fiberWeight D₀ ((m : ZMod (v₂ m)) * y - d) := by
    have heq : (m : ZMod (v₂ m)) ^ 2 * y - (m : ZMod (v₂ m)) * d =
        (m : ZMod (v₂ m)) * ((m : ZMod (v₂ m)) * y - d) := by ring
    rw [heq, fiberWeight_mul_m hD₀m]
  simp only [h1, h2, h3, h4, h5, h6]

/-- **Row Scaling under `d ↦ m * d` (`SQUARES_PROOF.md`, §3.4)**:
For any divisor `M ∣ v₁(m)` and `w = m² ∈ ZMod M`, the `m * d` matrix entry equals `w` times the
`d` matrix entry (and since `w` is a unit, the two rows define the exact same linear constraint). -/
@[category API, AMS 5 11]
lemma orbit_coeff_mul_m {m M : ℕ} (hm : 1 ≤ m) (hM : M ∣ v₁ m)
    {D₀ : Finset (ZMod (v₂ m))} (hD₀m : ∀ z ∈ D₀, (m : ZMod (v₂ m)) * z ∈ D₀)
    (d y : ZMod (v₂ m)) :
    let w : ZMod M := (m : ZMod M) ^ 2
    (((orbitTriple D₀ ((m : ZMod (v₂ m)) * d) y).1 : ZMod M) +
      w * ((orbitTriple D₀ ((m : ZMod (v₂ m)) * d) y).2.1 : ZMod M) +
      w ^ 2 * ((orbitTriple D₀ ((m : ZMod (v₂ m)) * d) y).2.2 : ZMod M)) =
      w * (((orbitTriple D₀ d y).1 : ZMod M) +
        w * ((orbitTriple D₀ d y).2.1 : ZMod M) +
        w ^ 2 * ((orbitTriple D₀ d y).2.2 : ZMod M)) := by
  rw [orbitTriple_mul_m hD₀m d y]
  have hw0 : ((m : ZMod M) ^ 2) ^ 2 + (m : ZMod M) ^ 2 + 1 = 0 := w_sq_add_w_add_one m hm hM
  have hw3 : ((m : ZMod M) ^ 2) ^ 3 = 1 := by
    linear_combination (((m : ZMod M) ^ 2) - 1) * hw0
  dsimp only
  linear_combination -(((orbitTriple D₀ d y).2.2 : ZMod M)) * hw3

/-- **Fixed-Point Rows Vanish Identically (`SQUARES_PROOF.md`, §3.4)**:
If `m * d = d` in `ZMod (v₂ m)`, then `c₀ = c₁ = c₂`, so the homogeneous row coefficient
`c₀ + w c₁ + w² c₂` vanishes identically in `ZMod M` for every `M ∣ v₁(m)`. -/
@[category API, AMS 5 11]
lemma orbitTriple_fixed_vanish {m M : ℕ} (hm : 1 ≤ m) (hM : M ∣ v₁ m)
    {D₀ : Finset (ZMod (v₂ m))} (hD₀m : ∀ z ∈ D₀, (m : ZMod (v₂ m)) * z ∈ D₀)
    {d : ZMod (v₂ m)} (hmd : (m : ZMod (v₂ m)) * d = d) (y : ZMod (v₂ m)) :
    let w : ZMod M := (m : ZMod M) ^ 2
    (((orbitTriple D₀ d y).1 : ZMod M) +
      w * ((orbitTriple D₀ d y).2.1 : ZMod M) +
      w ^ 2 * ((orbitTriple D₀ d y).2.2 : ZMod M)) = 0 := by
  have hshift := orbitTriple_mul_m hD₀m d y
  rw [hmd] at hshift
  have hc1 : (orbitTriple D₀ d y).1 = (orbitTriple D₀ d y).2.2 := congrArg Prod.fst hshift
  have hc2 : (orbitTriple D₀ d y).2.1 = (orbitTriple D₀ d y).1 :=
    congrArg (fun t => t.2.1) hshift
  rw [hc2, ← hc1]
  have hw0 := w_sq_add_w_add_one m hm hM
  dsimp only
  linear_combination ((orbitTriple D₀ d y).1 : ZMod M) * hw0

/-! ## Section 5: Exact Kernel Elimination over `ZMod (p^e)`, Lossless CRT Dilation Normalization,
and Residual Sign Symmetry (`SQUARES_PROOF.md`, Section 4) -/

/-- Matrix-vector product `(M *ᵥ z) i = ∑ j, M i j * z j` over any commutative ring `R`. -/
def matMulVec {R : Type*} [CommRing R] {α β : Type*} [Fintype β]
    (M : α → β → R) (z : β → R) : α → R :=
  fun i => ∑ j : β, M i j * z j

/-- Matrix-matrix product `(A * B) i k = ∑ j, A i j * B j k` over any commutative ring `R`. -/
def matMul {R : Type*} [CommRing R] {α β γ : Type*} [Fintype β]
    (A : α → β → R) (B : β → γ → R) : α → γ → R :=
  fun i k => ∑ j : β, A i j * B j k

@[category API, AMS 5 11]
lemma matMul_mulVec {R : Type*} [CommRing R] {α β γ : Type*} [Fintype β] [Fintype γ]
    (A : α → β → R) (B : β → γ → R) (z : γ → R) :
    matMulVec (matMul A B) z = matMulVec A (matMulVec B z) := by
  funext i
  unfold matMulVec matMul
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

@[category API, AMS 5 11]
lemma matMulVec_zero {R : Type*} [CommRing R] {α β : Type*} [Fintype β] (M : α → β → R) :
    matMulVec M (0 : β → R) = 0 := by
  funext i
  simp [matMulVec]

/-- **Lemma 4.1 (`SQUARES_PROOF.md`, Eq. (22)) — Exact Rank-1 Free Kernel over any `CommRing R`**:
In particular, over `R = ZMod (p^e)` for any prime power `p^e ∥ v₁(m)` (`p > 3`), if an invertible
row-operation matrix `U` (with left inverse `Uinv`) reduces `M` to `E = U * M` whose pivot rows
`rowOf c` (`c ≠ jStar`) form the identity on `{c | c ≠ jStar}` and whose remaining rows vanish
identically, then the **complete** kernel of `M` in `R^β` is the free rank-1 module
`{lam • v : lam ∈ R}` with no hidden torsion or missed solutions. -/
@[category API, AMS 5 11]
theorem unit_pivot_kernel_eq_span {R : Type*} [CommRing R] {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : α → β → R) (U Uinv : α → α → R)
    (hUinv : matMul Uinv U = fun i k => if i = k then (1 : R) else 0)
    (jStar : β) (rowOf : β → α)
    (hpivot : ∀ c : β, c ≠ jStar → ∀ k : β, k ≠ jStar →
      matMul U M (rowOf c) k = if k = c then 1 else 0)
    (hzero : ∀ i : α, i ∉ ((Finset.univ : Finset β).erase jStar).image rowOf →
      ∀ k : β, matMul U M i k = 0) :
    let v : β → R := fun c => if c = jStar then 1 else -(matMul U M (rowOf c) jStar)
    ∀ z : β → R, matMulVec M z = 0 ↔ ∃ lam : R, z = fun c => lam * v c := by
  intro v z
  set E := matMul U M
  constructor
  · intro hMz
    have hEz : matMulVec E z = 0 := by
      rw [matMul_mulVec, hMz, matMulVec_zero]
    refine ⟨z jStar, ?_⟩
    funext c
    by_cases hc : c = jStar
    · subst hc; simp [v]
    · have hrow : ∑ k : β, E (rowOf c) k * z k = 0 := congrFun hEz (rowOf c)
      rw [← Finset.add_sum_erase _ _ (mem_univ jStar)] at hrow
      have hsum_rest : ∑ k ∈ (Finset.univ : Finset β).erase jStar, E (rowOf c) k * z k = z c := by
        have hcongr : ∑ k ∈ (Finset.univ : Finset β).erase jStar, E (rowOf c) k * z k =
            ∑ k ∈ (Finset.univ : Finset β).erase jStar, (if k = c then z c else 0) := by
          apply Finset.sum_congr rfl
          intro k hk
          have hk_ne : k ≠ jStar := (mem_erase.mp hk).1
          rw [hpivot c hc k hk_ne]
          split_ifs with hkc
          · subst hkc; rw [one_mul]
          · rw [zero_mul]
        rw [hcongr, Finset.sum_ite_eq']
        simp [hc]
      rw [hsum_rest] at hrow
      simp only [v, hc, ↓reduceIte]
      linear_combination hrow
  · rintro ⟨lam, rfl⟩
    have hEz : matMulVec E (fun c => lam * v c) = 0 := by
      funext i
      change ∑ k : β, E i k * (lam * v k) = 0
      by_cases hi : i ∈ ((Finset.univ : Finset β).erase jStar).image rowOf
      · obtain ⟨c, hc_mem, rfl⟩ := mem_image.mp hi
        have hc : c ≠ jStar := (mem_erase.mp hc_mem).1
        rw [← Finset.add_sum_erase _ _ (mem_univ jStar)]
        have hsum_rest : ∑ k ∈ (Finset.univ : Finset β).erase jStar,
            E (rowOf c) k * (lam * v k) = lam * v c := by
          have hcongr : ∑ k ∈ (Finset.univ : Finset β).erase jStar,
              E (rowOf c) k * (lam * v k) =
              ∑ k ∈ (Finset.univ : Finset β).erase jStar,
                (if k = c then lam * v c else 0) := by
            apply Finset.sum_congr rfl
            intro k hk
            have hk_ne : k ≠ jStar := (mem_erase.mp hk).1
            rw [hpivot c hc k hk_ne]
            split_ifs with hkc
            · subst hkc; rw [one_mul]
            · rw [zero_mul]
          rw [hcongr, Finset.sum_ite_eq']
          simp [hc]
        rw [hsum_rest]
        simp only [v, ↓reduceIte, hc]
        ring
      · exact Finset.sum_eq_zero fun k _ => by rw [hzero i hi k, zero_mul]
    have hleft : matMulVec (matMul Uinv U) (matMulVec M (fun c => lam * v c)) =
        matMulVec M (fun c => lam * v c) := by
      rw [hUinv]
      funext i
      change ∑ j : α, (if i = j then (1 : R) else 0) * matMulVec M (fun c => lam * v c) j = _
      simp
    calc matMulVec M (fun c => lam * v c)
        = matMulVec (matMul Uinv U) (matMulVec M (fun c => lam * v c)) := hleft.symm
      _ = matMulVec Uinv (matMulVec U (matMulVec M (fun c => lam * v c))) := matMul_mulVec _ _ _
      _ = matMulVec Uinv (matMulVec E (fun c => lam * v c)) :=
            congrArg (matMulVec Uinv) (matMul_mulVec U M _).symm
      _ = matMulVec Uinv 0 := by rw [hEz]
      _ = 0 := matMulVec_zero _

/-- Corollary of Lemma 4.1: rescaling the generator `v` by `(v i₀)⁻¹` at any unit coordinate `i₀`
normalizes `v' i₀ = 1` without changing the kernel `{lam • v' : lam ∈ R}`. -/
@[category API, AMS 5 11]
lemma unit_pivot_kernel_normalized {R : Type*} [CommRing R] {β : Type*}
    {v : β → R} {i₀ : β} (u : Rˣ) (hu : v i₀ = (u : R)) :
    let v' : β → R := fun c => (u⁻¹ : Rˣ) * v c
    v' i₀ = 1 ∧ ∀ z : β → R, (∃ lam : R, z = fun c => lam * v c) ↔
      ∃ lam' : R, z = fun c => lam' * v' c := by
  intro v'
  refine ⟨by simp [v', hu], fun z => ⟨?_, ?_⟩⟩
  · rintro ⟨lam, rfl⟩
    refine ⟨lam * (u : R), ?_⟩
    funext c
    simp only [v']
    rw [mul_assoc, ← mul_assoc (u : R), Units.mul_inv, one_mul]
  · rintro ⟨lam', rfl⟩
    refine ⟨lam' * (u⁻¹ : Rˣ), ?_⟩
    funext c
    simp only [v']
    ring

/-- Dilate the first (`ZMod (v₁ m)`) coordinate of a product PDS by a unit `u : (ZMod (v₁ m))ˣ`,
leaving the second (`ZMod (v₂ m)`) coordinate (and hence the Baer subplane) fixed. -/
def dilateFst {m : ℕ} (u : (ZMod (v₁ m))ˣ) (D : Finset (ZMod (v₁ m) × ZMod (v₂ m))) :
    Finset (ZMod (v₁ m) × ZMod (v₂ m)) :=
  D.image (fun p => ((u : ZMod (v₁ m)) * p.1, p.2))

@[category API, AMS 5 11]
lemma dilateFst_isProdPDS {m : ℕ} (u : (ZMod (v₁ m))ˣ)
    {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))} (hD : IsProdPDS D) :
    IsProdPDS (dilateFst u D) := by
  have h := isProdPDS_affine hD u (1 : (ZMod (v₂ m))ˣ) 0 0
  have heq : D.image (fun p => ((u : ZMod (v₁ m)) * p.1 + 0,
      ((1 : (ZMod (v₂ m))ˣ) : ZMod (v₂ m)) * p.2 + 0)) = dilateFst u D := by
    unfold dilateFst
    congr 1; funext p; simp
  rwa [← heq]

@[category API, AMS 5 11]
lemma dilateFst_card {m : ℕ} (u : (ZMod (v₁ m))ˣ)
    (D : Finset (ZMod (v₁ m) × ZMod (v₂ m))) :
    (dilateFst u D).card = D.card := by
  unfold dilateFst
  apply Finset.card_image_of_injective
  intro p q h
  dsimp only at h
  have h1 : (u : ZMod (v₁ m)) * p.1 = (u : ZMod (v₁ m)) * q.1 := (Prod.mk.inj h).1
  have hp1 : p.1 = q.1 := by
    calc p.1 = (u⁻¹ : (ZMod (v₁ m))ˣ) * ((u : ZMod (v₁ m)) * p.1) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (u⁻¹ : (ZMod (v₁ m))ˣ) * ((u : ZMod (v₁ m)) * q.1) := by rw [h1]
      _ = q.1 := by rw [← mul_assoc, Units.inv_mul, one_mul]
  exact Prod.ext hp1 (Prod.mk.inj h).2

@[category API, AMS 5 11]
lemma dilateFst_mul_fixed {m : ℕ} (u : (ZMod (v₁ m))ˣ)
    {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))} {k : ℕ}
    (hk_fix : ∀ x y, (x, y) ∈ D → ((k : ZMod (v₁ m)) * x, (k : ZMod (v₂ m)) * y) ∈ D) :
    ∀ x y, (x, y) ∈ dilateFst u D → ((k : ZMod (v₁ m)) * x, (k : ZMod (v₂ m)) * y) ∈ dilateFst u D := by
  intro x y hxy
  obtain ⟨⟨x₀, y₀⟩, hmem, heq⟩ := mem_image.mp hxy
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
  refine mem_image.mpr ⟨((k : ZMod (v₁ m)) * x₀, (k : ZMod (v₂ m)) * y₀), hk_fix x₀ y₀ hmem, ?_⟩
  apply Prod.ext
  · dsimp only; ring
  · rfl

@[category API, AMS 5 11]
lemma dilateFst_baerSubplane {m : ℕ} (u : (ZMod (v₁ m))ˣ)
    (D : Finset (ZMod (v₁ m) × ZMod (v₂ m))) :
    baerSubplane (dilateFst u D) = baerSubplane D := by
  apply Finset.ext; intro y
  rw [mem_baerSubplane, mem_baerSubplane]
  unfold dilateFst
  rw [mem_image]
  constructor
  · rintro ⟨⟨x, y'⟩, hmem, heq⟩
    rcases Prod.mk.inj heq with ⟨hx0, rfl⟩
    have hx : x = 0 := by
      calc x = (u⁻¹ : (ZMod (v₁ m))ˣ) * ((u : ZMod (v₁ m)) * x) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = (u⁻¹ : (ZMod (v₁ m))ˣ) * 0 := by rw [hx0]
        _ = 0 := mul_zero _
    subst hx; exact hmem
  · intro hmem
    exact ⟨(0, y), hmem, Prod.ext (mul_zero _) rfl⟩

@[category API, AMS 5 11]
lemma dilateFst_graphFun {m : ℕ} (hm : 1 ≤ m) (u : (ZMod (v₁ m))ˣ)
    {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))} (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
    {x : ZMod (v₁ m)} (hx : x ≠ 0) :
    graphFun hm (dilateFst_isProdPDS u hD) (by rw [dilateFst_card, hcard])
      (dilateFst_mul_fixed u hm_fix) ((u : ZMod (v₁ m)) * x) =
      graphFun hm hD hcard hm_fix x := by
  have hux : (u : ZMod (v₁ m)) * x ≠ 0 := by
    intro h0
    apply hx
    calc x = (u⁻¹ : (ZMod (v₁ m))ˣ) * ((u : ZMod (v₁ m)) * x) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = 0 := by rw [h0, mul_zero]
  have hmem : ((u : ZMod (v₁ m)) * x, graphFun hm hD hcard hm_fix x) ∈ dilateFst u D :=
    mem_image.mpr ⟨(x, graphFun hm hD hcard hm_fix x), graphFun_mem hm hD hcard hm_fix hx, rfl⟩
  exact ((mem_iff_eq_graphFun hm (dilateFst_isProdPDS u hD) (by rw [dilateFst_card, hcard])
    (dilateFst_mul_fixed u hm_fix) hux _).mp hmem).symm

/-- Scaling `D` by `(u, 1)` multiplies `zSq` modulo any `M ∣ v₁(m)` by `(π u)²`. -/
@[category API, AMS 5 11]
lemma dilateFst_zSq {m M : ℕ} (hm : 1 ≤ m) (hM : M ∣ v₁ m) (u : (ZMod (v₁ m))ˣ)
    {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))} (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
    (y : ZMod (v₂ m)) :
    zSq hm hM (dilateFst_isProdPDS u hD) (by rw [dilateFst_card, hcard])
      (dilateFst_mul_fixed u hm_fix) y =
      (ZMod.castHom hM (ZMod M) (u : ZMod (v₁ m))) ^ 2 * zSq hm hM hD hcard hm_fix y := by
  by_cases hyK : y ∈ KSet (baerSubplane D)
  · obtain ⟨x, hx0, hfx⟩ := bruck_result10_surj hm hD hcard hm_fix y hyK
    have hux : (u : ZMod (v₁ m)) * x ≠ 0 := by
      intro h0
      apply hx0
      calc x = (u⁻¹ : (ZMod (v₁ m))ˣ) * ((u : ZMod (v₁ m)) * x) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = 0 := by rw [h0, mul_zero]
    have hfx' : graphFun hm (dilateFst_isProdPDS u hD) (by rw [dilateFst_card, hcard])
        (dilateFst_mul_fixed u hm_fix) ((u : ZMod (v₁ m)) * x) = y := by
      rw [dilateFst_graphFun hm u hD hcard hm_fix hx0, hfx]
    conv_lhs => rw [← hfx']
    conv_rhs => rw [← hfx]
    rw [zSq_graphFun hm hM _ _ _ hux, zSq_graphFun hm hM _ _ _ hx0, map_mul]
    ring
  · have hyK' : y ∉ KSet (baerSubplane (dilateFst u D)) := by
      rwa [dilateFst_baerSubplane]
    unfold zSq
    rw [dif_neg hyK', dif_neg hyK, mul_zero]

/-- For every `m ≥ 3`, `1 ∈ ZMod (v₁ m)` is nonzero, `f_D(1) ∈ K(D̄) \ {0}`, and `zSq (f_D 1) = 1`
modulo every `M ∣ v₁(m)`. This implies the kernel scalar `λ_p` in Theorem 4.2(1) is a unit. -/
@[category API, AMS 5 11]
lemma exists_unit_zSq {m M : ℕ} (hm3 : 3 ≤ m) (hM : M ∣ v₁ m)
    {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))} (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D) :
    let hm : 1 ≤ m := by omega
    graphFun hm hD hcard hm_fix 1 ∈ (KSet (baerSubplane D)).erase 0 ∧
      zSq hm hM hD hcard hm_fix (graphFun hm hD hcard hm_fix 1) = 1 := by
  have hm : 1 ≤ m := by omega
  have hv₁_gt : m + 1 < v₁ m := by
    unfold v₁
    have hle : m ≤ m ^ 2 := by nlinarith
    zify [hle]
    nlinarith
  have h1_ne : (1 : ZMod (v₁ m)) ≠ 0 := by
    intro h0
    have hdvd : v₁ m ∣ 1 := (ZMod.natCast_eq_zero_iff 1 (v₁ m)).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hf1_ne0 : graphFun hm hD hcard hm_fix 1 ≠ 0 := by
    intro hf0
    have hm1_ne : (m : ZMod (v₁ m)) * 1 ≠ 0 := by
      rw [mul_one]
      intro h0
      have hdvd : v₁ m ∣ m := (ZMod.natCast_eq_zero_iff m (v₁ m)).mp h0
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    have hfm : graphFun hm hD hcard hm_fix ((m : ZMod (v₁ m)) * 1) =
        graphFun hm hD hcard hm_fix 1 := by
      rw [bruck_result8_mul_m hm hD hcard hm_fix h1_ne, hf0, mul_zero]
    rcases (bruck_result10_two_to_one hm hD hcard hm_fix h1_ne hm1_ne).mp hfm.symm with h | h
    · exact domain_mul_m_ne_self hm h1_ne h
    · have hm1_zero : ((m + 1 : ℕ) : ZMod (v₁ m)) = 0 := by
        push_cast; linear_combination h
      have hdvd : v₁ m ∣ m + 1 := (ZMod.natCast_eq_zero_iff (m + 1) (v₁ m)).mp hm1_zero
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
  refine ⟨mem_erase.mpr ⟨hf1_ne0, graphFun_mem_KSet hm hD hcard hm_fix h1_ne⟩, ?_⟩
  rw [zSq_graphFun hm hM hD hcard hm_fix h1_ne, map_one, one_pow]

/-- Composition of `ZMod.castHom` ring homomorphisms. -/
@[category API, AMS 5 11]
lemma zmod_castHom_comp {a b c : ℕ} (hab : a ∣ b) (hbc : b ∣ c) (x : ZMod c) :
    ZMod.castHom hab (ZMod a) (ZMod.castHom hbc (ZMod b) x) =
      ZMod.castHom (hab.trans hbc) (ZMod a) x := by
  by_cases hc : c = 0
  · subst hc
    exact RingHom.congr_fun
      (RingHom.ext_int ((ZMod.castHom hab (ZMod a)).comp (ZMod.castHom hbc (ZMod b)))
        (ZMod.castHom (hab.trans hbc) (ZMod a))) x
  · have : NeZero c := ⟨hc⟩
    rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast, map_natCast]

/-- Two-factor CRT for units: given coprime `a, b` and units `u₁ ∈ (ZMod a)ˣ`, `u₂ ∈ (ZMod b)ˣ`,
there is a unit `U ∈ (ZMod (a * b))ˣ` projecting to `u₁` mod `a` and `u₂` mod `b`. -/
@[category API, AMS 5 11]
lemma exists_unit_crt_two {a b : ℕ} (hcop : Nat.Coprime a b)
    (u₁ : (ZMod a)ˣ) (u₂ : (ZMod b)ˣ) :
    ∃ U : (ZMod (a * b))ˣ,
      ZMod.castHom (dvd_mul_right a b) (ZMod a) (U : ZMod (a * b)) = (u₁ : ZMod a) ∧
      ZMod.castHom (dvd_mul_left b a) (ZMod b) (U : ZMod (a * b)) = (u₂ : ZMod b) := by
  let e := ZMod.chineseRemainder hcop
  have hfst : ∀ x : ZMod (a * b), ZMod.castHom (dvd_mul_right a b) (ZMod a) x = (e x).1 := fun x => by
    simp [e, ZMod.chineseRemainder, ZMod.castHom_apply, Prod.fst_zmod_cast]
  have hsnd : ∀ x : ZMod (a * b), ZMod.castHom (dvd_mul_left b a) (ZMod b) x = (e x).2 := fun x => by
    simp [e, ZMod.chineseRemainder, ZMod.castHom_apply, Prod.snd_zmod_cast]
  let U : (ZMod (a * b))ˣ :=
    ⟨e.symm ((u₁ : ZMod a), (u₂ : ZMod b)),
     e.symm ((u₁⁻¹ : (ZMod a)ˣ), (u₂⁻¹ : (ZMod b)ˣ)),
     by rw [← map_mul]; simp,
     by rw [← map_mul]; simp⟩
  refine ⟨U, ?_, ?_⟩
  · rw [hfst]
    exact congrArg Prod.fst (e.apply_symm_apply ((u₁ : ZMod a), (u₂ : ZMod b)))
  · rw [hsnd]
    exact congrArg Prod.snd (e.apply_symm_apply ((u₁ : ZMod a), (u₂ : ZMod b)))

/-- General finite-set CRT for units across pairwise coprime moduli. -/
@[category API, AMS 5 11]
lemma exists_unit_crt_finset {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℕ)
    {N : ℕ} (hN : N = ∏ i ∈ S, f i)
    (hcop : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.Coprime (f i) (f j))
    (u : ∀ i ∈ S, (ZMod (f i))ˣ) :
    ∃ U : (ZMod N)ˣ,
      ∀ i (hi : i ∈ S) (hdvd : f i ∣ N),
        ZMod.castHom hdvd (ZMod (f i)) (U : ZMod N) = (u i hi : ZMod (f i)) := by
  induction S using Finset.induction_on generalizing N with
  | empty =>
    exact ⟨1, fun _ hi => (Finset.notMem_empty _ hi).elim⟩
  | @insert a s ha ih =>
    have hN_mul : N = f a * ∏ i ∈ s, f i := by rw [hN, Finset.prod_insert ha]
    have hcop_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j) :=
      fun i hi j hj hij => hcop i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij
    obtain ⟨U_s, hU_s⟩ := ih rfl hcop_s (fun i hi => u i (mem_insert_of_mem hi))
    have hcop_a : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      Nat.coprime_prod_right_iff.mpr fun i hi =>
        hcop a (mem_insert_self a s) i (mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    subst hN_mul
    obtain ⟨U, hUa, hUs⟩ := exists_unit_crt_two hcop_a (u a (mem_insert_self a s)) U_s
    refine ⟨U, fun i hi hdvd => ?_⟩
    rcases mem_insert.mp hi with rfl | his
    · exact hUa
    · have hdiv_s : f i ∣ ∏ j ∈ s, f j := Finset.dvd_prod_of_mem f his
      rw [← zmod_castHom_comp hdiv_s (dvd_mul_left _ _), hUs, hU_s i his hdiv_s]

/-- Prime-power product factorization `∏ p ∈ n.primeFactors, p ^ n.factorization p = n`. -/
@[category API, AMS 5 11]
lemma prod_primeFactors_pow_factorization {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  rw [← Nat.support_factorization]
  exact Nat.prod_factorization_pow_eq_self hn

/-- **Theorem 4.2(1) (`SQUARES_PROOF.md`, Eq. (23)) — Lossless Simultaneous CRT Dilation
Normalization**:
For any `m ≥ 3` and any `m`-fixed product PDS `D` of order `m²`, suppose that for every prime
`p > 3` dividing `v₁(m)` (with exact prime-power divisor `q_p = p ^ (v₁ m).factorization p`),
we are given a normalized generator `v_p` with `v_p (y₀ p) = 1` at some `y₀ p ∈ K(D̄) \ {0}`
and a scalar `λ_p` such that `zSq D (mod q_p) = λ_p * v_p` on `K(D̄) \ {0}`.
Then there exists a unit dilation `u ∈ (ZMod (v₁ m))ˣ` such that `D' = dilateFst u D`:
1. is an `IsProdPDS` of cardinality `m² + 1` with the **same** Baer subplane `D₀ = baerSubplane D`,
2. preserves `k`-invariance for every multiplier `k` fixing `D` (in particular `p₀` and `m`),
3. achieves **exact** normalized squared coordinates `zSq D' (mod q_p) = v_p` simultaneously for
   all `p > 3` dividing `v₁(m)`,
4. leaves `zSq (mod 3)` completely unchanged whenever `3 ∣ v₁(m)`. -/
@[category API, AMS 5 11]
theorem simultaneous_crt_dilation_normalization {m : ℕ} (hm3 : 3 ≤ m)
    {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))} (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
    (v : ∀ p ∈ (v₁ m).primeFactors, p ≠ 3 → ZMod (v₂ m) → ZMod (p ^ (v₁ m).factorization p))
    (y₀ : ∀ p ∈ (v₁ m).primeFactors, p ≠ 3 → ZMod (v₂ m))
    (hy₀ : ∀ p (hp : p ∈ (v₁ m).primeFactors) (hp3 : p ≠ 3),
      y₀ p hp hp3 ∈ (KSet (baerSubplane D)).erase 0)
    (hv_norm : ∀ p (hp : p ∈ (v₁ m).primeFactors) (hp3 : p ≠ 3),
      v p hp hp3 (y₀ p hp hp3) = 1)
    (lam : ∀ p ∈ (v₁ m).primeFactors, p ≠ 3 → ZMod (p ^ (v₁ m).factorization p))
    (hspan : ∀ p (hp : p ∈ (v₁ m).primeFactors) (hp3 : p ≠ 3)
      (hdvd : p ^ (v₁ m).factorization p ∣ v₁ m),
      ∀ y ∈ (KSet (baerSubplane D)).erase 0,
        zSq (by omega : 1 ≤ m) hdvd hD hcard hm_fix y = lam p hp hp3 * v p hp hp3 y) :
    let hm : 1 ≤ m := by omega
    ∃ u : (ZMod (v₁ m))ˣ,
      IsProdPDS (dilateFst u D) ∧
      (dilateFst u D).card = m ^ 2 + 1 ∧
      baerSubplane (dilateFst u D) = baerSubplane D ∧
      (∀ k : ℕ, (∀ x y, (x, y) ∈ D → ((k : ZMod (v₁ m)) * x, (k : ZMod (v₂ m)) * y) ∈ D) →
        ∀ x y, (x, y) ∈ dilateFst u D →
          ((k : ZMod (v₁ m)) * x, (k : ZMod (v₂ m)) * y) ∈ dilateFst u D) ∧
      (∀ p (hp : p ∈ (v₁ m).primeFactors) (hp3 : p ≠ 3)
        (hdvd : p ^ (v₁ m).factorization p ∣ v₁ m),
        ∀ y ∈ (KSet (baerSubplane D)).erase 0,
          zSq hm hdvd (dilateFst_isProdPDS u hD) (by rw [dilateFst_card, hcard])
            (dilateFst_mul_fixed u hm_fix) y = v p hp hp3 y) ∧
      (∀ (h3 : 3 ∣ v₁ m) (y : ZMod (v₂ m)),
        zSq hm h3 (dilateFst_isProdPDS u hD) (by rw [dilateFst_card, hcard])
          (dilateFst_mul_fixed u hm_fix) y = zSq hm h3 hD hcard hm_fix y) := by
  intro hm
  have hv₁_ne : v₁ m ≠ 0 := Nat.ne_of_gt (v₁_pos m)
  have hprod : v₁ m = ∏ p ∈ (v₁ m).primeFactors, p ^ (v₁ m).factorization p :=
    (prod_primeFactors_pow_factorization hv₁_ne).symm
  -- Step 1: For each prime p ∣ v₁(m) with p ≠ 3, construct a unit a_p with a_p² = lam p
  have hex_local : ∀ p (hp : p ∈ (v₁ m).primeFactors),
      ∃ u_loc : (ZMod (p ^ (v₁ m).factorization p))ˣ,
        ∀ (hp3 : p ≠ 3),
          ((u_loc : ZMod (p ^ (v₁ m).factorization p)) ^ 2) * lam p hp hp3 = 1 := by
    intro p hp
    by_cases hp3 : p = 3
    · exact ⟨1, fun h => (h hp3).elim⟩
    · have hdvd : p ^ (v₁ m).factorization p ∣ v₁ m := by
        conv_rhs => rw [hprod]
        exact Finset.dvd_prod_of_mem (fun q => q ^ (v₁ m).factorization q) hp
      obtain ⟨hf1_mem, hf1_sq⟩ := exists_unit_zSq hm3 hdvd hD hcard hm_fix
      have hlam_unit : IsUnit (lam p hp hp3) := by
        have h1 := hspan p hp hp3 hdvd _ hf1_mem
        rw [hf1_sq] at h1
        exact isUnit_of_mul_isUnit_left (by rw [← h1]; exact isUnit_one)
      have hy₀K : y₀ p hp hp3 ∈ KSet (baerSubplane D) := (mem_erase.mp (hy₀ p hp hp3)).2
      obtain ⟨x₀, hx₀_ne, hfx₀⟩ := bruck_result10_surj hm hD hcard hm_fix (y₀ p hp hp3) hy₀K
      have hlam_sq : (ZMod.castHom hdvd (ZMod (p ^ (v₁ m).factorization p)) x₀) ^ 2 =
          lam p hp hp3 := by
        have h1 := hspan p hp hp3 hdvd (y₀ p hp hp3) (hy₀ p hp hp3)
        rw [hv_norm p hp hp3, mul_one, ← hfx₀, zSq_graphFun hm hdvd hD hcard hm_fix hx₀_ne] at h1
        exact h1
      have hx₀_unit : IsUnit (ZMod.castHom hdvd (ZMod (p ^ (v₁ m).factorization p)) x₀) := by
        rw [sq] at hlam_sq
        exact isUnit_of_mul_isUnit_left (hlam_sq.symm ▸ hlam_unit)
      let a_p : (ZMod (p ^ (v₁ m).factorization p))ˣ := hx₀_unit.unit
      have ha_sq : (a_p : ZMod (p ^ (v₁ m).factorization p)) ^ 2 = lam p hp hp3 := hlam_sq
      refine ⟨a_p⁻¹, fun _ => ?_⟩
      rw [← ha_sq]
      calc ((a_p⁻¹ : (ZMod (p ^ (v₁ m).factorization p))ˣ) :
              ZMod (p ^ (v₁ m).factorization p)) ^ 2 *
            (a_p : ZMod (p ^ (v₁ m).factorization p)) ^ 2
          = (((a_p⁻¹ : (ZMod (p ^ (v₁ m).factorization p))ˣ) :
              ZMod (p ^ (v₁ m).factorization p)) *
            (a_p : ZMod (p ^ (v₁ m).factorization p))) ^ 2 := by ring
        _ = 1 ^ 2 := by rw [Units.inv_mul]
        _ = 1 := one_pow 2
  -- Step 2: Combine all local units via CRT into a single global unit u ∈ (ZMod (v₁ m))ˣ
  have hcop : ∀ p ∈ (v₁ m).primeFactors, ∀ q ∈ (v₁ m).primeFactors, p ≠ q →
      Nat.Coprime (p ^ (v₁ m).factorization p) (q ^ (v₁ m).factorization q) := by
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
  obtain ⟨u, hu⟩ := exists_unit_crt_finset (v₁ m).primeFactors
    (fun p => p ^ (v₁ m).factorization p) hprod hcop (fun p hp => Classical.choose (hex_local p hp))
  refine ⟨u, dilateFst_isProdPDS u hD, by rw [dilateFst_card, hcard],
    dilateFst_baerSubplane u D, fun k hk => dilateFst_mul_fixed u hk, ?_, ?_⟩
  · intro p hp hp3 hdvd y hy
    rw [dilateFst_zSq hm hdvd u hD hcard hm_fix y, hu p hp hdvd, hspan p hp hp3 hdvd y hy,
      ← mul_assoc, Classical.choose_spec (hex_local p hp) hp3, one_mul]
  · intro h3 y
    rw [dilateFst_zSq hm h3 u hD hcard hm_fix y]
    -- Every unit in ZMod 3 squares to 1
    have hu3_unit : IsUnit (ZMod.castHom h3 (ZMod 3) (u : ZMod (v₁ m))) :=
      Units.isUnit (Units.map (ZMod.castHom h3 (ZMod 3)).toMonoidHom u)
    have hsq1 : (ZMod.castHom h3 (ZMod 3) (u : ZMod (v₁ m))) ^ 2 = 1 := by
      have hne0 : ZMod.castHom h3 (ZMod 3) (u : ZMod (v₁ m)) ≠ 0 := by
        intro h0; rw [h0] at hu3_unit; exact not_isUnit_zero hu3_unit
      generalize hz : ZMod.castHom h3 (ZMod 3) (u : ZMod (v₁ m)) = z at hne0 ⊢
      fin_cases z
      · exact (hne0 rfl).elim
      · decide
      · decide
    rw [hsq1, one_mul]

/-- For any odd prime `p` and `e ≥ 1`, the only square roots of `1` in `ZMod (p^e)` are `±1`. -/
@[category API, AMS 5 11]
lemma zmod_prime_pow_sq_eq_one_iff {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e)
    (x : ZMod (p ^ e)) :
    x ^ 2 = 1 ↔ x = 1 ∨ x = -1 := by
  have hpe_pos : 0 < p ^ e := Nat.pow_pos hp.pos
  have hpe_ge3 : 3 ≤ p ^ e := by
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
  have : NeZero (p ^ e) := ⟨Nat.ne_of_gt hpe_pos⟩
  constructor
  · intro hsq
    set r := x.val
    have hr_ne0 : r ≠ 0 := by
      intro h0
      have hx0 : x = 0 := by
        rw [← ZMod.natCast_zmod_val x]
        change (r : ZMod (p ^ e)) = 0
        rw [h0]; simp
      rw [hx0, zero_pow (by decide : 2 ≠ 0)] at hsq
      have h10 : (1 : ZMod (p ^ e)) = 0 := hsq.symm
      have hdvd : p ^ e ∣ 1 := (ZMod.natCast_eq_zero_iff 1 (p ^ e)).mp (by simpa using h10)
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr_ne0
    have hprod0 : (((r - 1) * (r + 1) : ℕ) : ZMod (p ^ e)) = 0 := by
      rw [Nat.cast_mul, Nat.cast_sub hr1, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
      linear_combination hsq
    have hpe_dvd : p ^ e ∣ (r - 1) * (r + 1) := (ZMod.natCast_eq_zero_iff _ _).mp hprod0
    have hp_dvd : p ∣ (r - 1) * (r + 1) := (dvd_pow_self p (by omega : e ≠ 0)).trans hpe_dvd
    have hnot_both : ¬ (p ∣ r - 1 ∧ p ∣ r + 1) := by
      rintro ⟨h1, h2⟩
      have hsub : p ∣ (r + 1) - (r - 1) := Nat.dvd_sub h2 h1
      have h2eq : (r + 1) - (r - 1) = 2 := by omega
      rw [h2eq] at hsub
      have hle := Nat.le_of_dvd (by omega) hsub
      have := hp.two_le
      omega
    rcases hp.dvd_mul.mp hp_dvd with h1 | h2
    · left
      have hndvd : ¬ p ∣ r + 1 := fun h2 => hnot_both ⟨h1, h2⟩
      have hcop : Nat.Coprime (p ^ e) (r + 1) := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e
      have hdvd1 : p ^ e ∣ r - 1 := hcop.dvd_of_dvd_mul_right hpe_dvd
      have h0 : ((r - 1 : ℕ) : ZMod (p ^ e)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd1
      rw [Nat.cast_sub hr1, Nat.cast_one, ZMod.natCast_zmod_val] at h0
      exact sub_eq_zero.mp h0
    · right
      have hndvd : ¬ p ∣ r - 1 := fun h1 => hnot_both ⟨h1, h2⟩
      have hcop : Nat.Coprime (p ^ e) (r - 1) := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e
      have hdvd2 : p ^ e ∣ r + 1 := hcop.dvd_of_dvd_mul_left hpe_dvd
      have h0 : ((r + 1 : ℕ) : ZMod (p ^ e)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd2
      rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] at h0
      exact eq_neg_of_add_eq_zero_left h0
  · rintro (rfl | rfl) <;> ring

/-- For an odd prime `p` and `e ≥ 1`, there are exactly `2` units `u ∈ (ZMod (p^e))ˣ` with `u² = 1`. -/
@[category API, AMS 5 11]
lemma card_units_sq_eq_one_prime_pow {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) :
    letI : NeZero (p ^ e) := ⟨Nat.ne_of_gt (Nat.pow_pos hp.pos)⟩
    ((Finset.univ : Finset (ZMod (p ^ e))ˣ).filter (fun u => u ^ 2 = 1)).card = 2 := by
  have : NeZero (p ^ e) := ⟨Nat.ne_of_gt (Nat.pow_pos hp.pos)⟩
  have hpe_ge3 : 3 ≤ p ^ e := by
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
  have hset : (Finset.univ : Finset (ZMod (p ^ e))ˣ).filter (fun u => u ^ 2 = 1) = {1, -1} := by
    apply Finset.ext; intro u
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro hsq
      have hval : (u : ZMod (p ^ e)) ^ 2 = 1 := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hsq
      rcases (zmod_prime_pow_sq_eq_one_iff hp hp2 he (u : ZMod (p ^ e))).mp hval with h1 | h2
      · left; exact Units.ext h1
      · right; exact Units.ext (by simpa using h2)
    · rintro (rfl | rfl) <;> simp
  have hne : (1 : (ZMod (p ^ e))ˣ) ≠ -1 := by
    intro heq
    have hval : (1 : ZMod (p ^ e)) = -1 := by simpa using congrArg Units.val heq
    have h20 : ((2 : ℕ) : ZMod (p ^ e)) = 0 := by push_cast; linear_combination hval
    have hdvd : p ^ e ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (p ^ e)).mp h20
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  rw [hset, Finset.card_pair hne]

/-- Multiplicativity of `|{u ∈ (ZMod n)ˣ : u² = 1}|` across coprime moduli via CRT. -/
@[category API, AMS 5 11]
lemma card_units_sq_eq_one_mul {a b : ℕ} [NeZero a] [NeZero b] (hcop : Nat.Coprime a b) :
    ((Finset.univ : Finset (ZMod (a * b))ˣ).filter (fun u => u ^ 2 = 1)).card =
      ((Finset.univ : Finset (ZMod a)ˣ).filter (fun u => u ^ 2 = 1)).card *
        ((Finset.univ : Finset (ZMod b)ˣ).filter (fun u => u ^ 2 = 1)).card := by
  let e := ZMod.chineseRemainder hcop
  let toProd : (ZMod (a * b))ˣ → (ZMod a)ˣ × (ZMod b)ˣ := fun u =>
    (⟨(e (u : ZMod (a * b))).1, (e ((u⁻¹ : (ZMod (a * b))ˣ) : ZMod (a * b))).1,
      by rw [← Prod.fst_mul, ← map_mul, Units.mul_inv, map_one]; rfl,
      by rw [← Prod.fst_mul, ← map_mul, Units.inv_mul, map_one]; rfl⟩,
     ⟨(e (u : ZMod (a * b))).2, (e ((u⁻¹ : (ZMod (a * b))ˣ) : ZMod (a * b))).2,
      by rw [← Prod.snd_mul, ← map_mul, Units.mul_inv, map_one]; rfl,
      by rw [← Prod.snd_mul, ← map_mul, Units.inv_mul, map_one]; rfl⟩)
  let fromProd : (ZMod a)ˣ × (ZMod b)ˣ → (ZMod (a * b))ˣ := fun p =>
    ⟨e.symm ((p.1 : ZMod a), (p.2 : ZMod b)),
     e.symm ((p.1⁻¹ : (ZMod a)ˣ), (p.2⁻¹ : (ZMod b)ˣ)),
     by rw [← map_mul]; simp,
     by rw [← map_mul]; simp⟩
  rw [← Finset.card_product]
  apply Finset.card_nbij' toProd fromProd
  · intro u hu
    have hsq : u ^ 2 = 1 := (mem_filter.mp hu).2
    have hval : (u : ZMod (a * b)) * (u : ZMod (a * b)) = 1 := by
      simpa [sq, Units.val_mul] using congrArg Units.val hsq
    have he2 : e (u : ZMod (a * b)) * e (u : ZMod (a * b)) = 1 := by
      rw [← map_mul, hval, map_one]
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    · exact Units.ext (by simpa [toProd, sq] using congrArg Prod.fst he2)
    · exact Units.ext (by simpa [toProd, sq] using congrArg Prod.snd he2)
  · intro p hp
    rcases mem_product.mp hp with ⟨hp1, hp2⟩
    have h1 : (p.1 : ZMod a) * (p.1 : ZMod a) = 1 := by
      simpa [sq, Units.val_mul] using congrArg Units.val (mem_filter.mp hp1).2
    have h2 : (p.2 : ZMod b) * (p.2 : ZMod b) = 1 := by
      simpa [sq, Units.val_mul] using congrArg Units.val (mem_filter.mp hp2).2
    refine mem_filter.mpr ⟨mem_univ _, Units.ext ?_⟩
    show e.symm ((p.1 : ZMod a), (p.2 : ZMod b)) ^ 2 = 1
    rw [sq, ← map_mul]
    have hprod1 : ((p.1 : ZMod a), (p.2 : ZMod b)) * ((p.1 : ZMod a), (p.2 : ZMod b)) = 1 :=
      Prod.ext h1 h2
    rw [hprod1, map_one]
  · intro u _
    apply Units.ext
    show e.symm ((e u).1, (e u).2) = (u : ZMod (a * b))
    rw [Prod.mk.eta, e.symm_apply_apply]
  · intro p _
    apply Prod.ext
    · exact Units.ext (congrArg Prod.fst (e.apply_symm_apply ((p.1 : ZMod a), (p.2 : ZMod b))))
    · exact Units.ext (congrArg Prod.snd (e.apply_symm_apply ((p.1 : ZMod a), (p.2 : ZMod b))))

/-- For every odd positive integer `n`, the number of solutions to `u² = 1` in `(ZMod n)ˣ` equals
`2 ^ ω(n)` where `ω(n) = n.primeFactors.card`. -/
@[category API, AMS 5 11]
theorem card_units_sq_eq_one_odd {n : ℕ} (hn : Odd n) :
    letI : NeZero n := ⟨by rcases hn with ⟨k, rfl⟩; omega⟩
    ((Finset.univ : Finset (ZMod n)ˣ).filter (fun u => u ^ 2 = 1)).card =
      2 ^ n.primeFactors.card := by
  have hn_ne : n ≠ 0 := by rcases hn with ⟨k, rfl⟩; omega
  have hmain : ∀ (S : Finset ℕ) (e : ℕ → ℕ),
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ 1 ≤ e p) →
      ∀ (N : ℕ) (_ : NeZero N), N = ∏ p ∈ S, p ^ e p →
        ((Finset.univ : Finset (ZMod N)ˣ).filter (fun u => u ^ 2 = 1)).card = 2 ^ S.card := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro e _ N _ hN
      simp only [Finset.prod_empty, Finset.card_empty, pow_zero] at hN ⊢
      subst hN
      have hset : (Finset.univ : Finset (ZMod 1)ˣ).filter (fun u => u ^ 2 = 1) = {1} := by
        apply Finset.ext; intro u
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun _ => Subsingleton.elim u 1, fun h => by rw [h]; simp⟩
      rw [hset, Finset.card_singleton]
    | @insert p s hp ih =>
      intro e hspec N _ hN
      rw [Finset.prod_insert hp] at hN
      set M := ∏ q ∈ s, q ^ e q
      have hp_spec := hspec p (mem_insert_self p s)
      have hpe_ne : p ^ e p ≠ 0 := Nat.ne_of_gt (Nat.pow_pos hp_spec.1.pos)
      have hM_ne : M ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro q hq
        exact Nat.ne_of_gt (Nat.pow_pos (hspec q (mem_insert_of_mem hq)).1.pos)
      have : NeZero (p ^ e p) := ⟨hpe_ne⟩
      have : NeZero M := ⟨hM_ne⟩
      have hcop : Nat.Coprime (p ^ e p) M :=
        Nat.coprime_prod_right_iff.mpr fun q hq =>
          ((Nat.coprime_primes hp_spec.1 (hspec q (mem_insert_of_mem hq)).1).mpr
            (fun h => hp (h ▸ hq))).pow _ _
      subst hN
      rw [card_units_sq_eq_one_mul hcop,
        card_units_sq_eq_one_prime_pow hp_spec.1 hp_spec.2.1 hp_spec.2.2,
        ih e (fun q hq => hspec q (mem_insert_of_mem hq)) M inferInstance rfl,
        Finset.card_insert_of_notMem hp, pow_succ']
  have : NeZero n := ⟨hn_ne⟩
  refine hmain n.primeFactors n.factorization ?_ n inferInstance
    (prod_primeFactors_pow_factorization hn_ne).symm
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    rcases hn with ⟨k, rfl⟩
    omega
  have he1 : 1 ≤ n.factorization p :=
    (hp_prime.dvd_iff_one_le_factorization hn_ne).mp hp_dvd
  exact ⟨hp_prime, hp_ne2, he1⟩

/-- Two `ZMod (v₁ m)`-unit dilations of an `m`-fixed PDS `D` (`m ≥ 3`) coincide as sets if and
only if `u₂ = ±u₁`. -/
@[category API, AMS 5 11]
lemma dilateFst_eq_iff {m : ℕ} (hm3 : 3 ≤ m)
    {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))} (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
    (u₁ u₂ : (ZMod (v₁ m))ˣ) :
    dilateFst u₁ D = dilateFst u₂ D ↔ u₂ = u₁ ∨ u₂ = -u₁ := by
  have hm : 1 ≤ m := by omega
  have hv₁_gt1 : 1 < v₁ m := by
    unfold v₁
    have hle : m ≤ m ^ 2 := by nlinarith
    zify [hle]
    nlinarith
  have h1_ne : (1 : ZMod (v₁ m)) ≠ 0 := by
    intro h0
    have hdvd : v₁ m ∣ 1 := (ZMod.natCast_eq_zero_iff 1 (v₁ m)).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  constructor
  · intro heq
    have hmem1 : ((u₁ : ZMod (v₁ m)), graphFun hm hD hcard hm_fix 1) ∈ dilateFst u₁ D := by
      refine mem_image.mpr ⟨(1, graphFun hm hD hcard hm_fix 1),
        graphFun_mem hm hD hcard hm_fix h1_ne, ?_⟩
      simp
    rw [heq] at hmem1
    obtain ⟨⟨x, y⟩, hxyD, hxy_eq⟩ := mem_image.mp hmem1
    rcases Prod.mk.inj hxy_eq with ⟨hx_eq, hy_eq⟩
    have hx_val : x = (u₂⁻¹ : (ZMod (v₁ m))ˣ) * (u₁ : ZMod (v₁ m)) := by
      calc x = (u₂⁻¹ : (ZMod (v₁ m))ˣ) * ((u₂ : ZMod (v₁ m)) * x) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = (u₂⁻¹ : (ZMod (v₁ m))ˣ) * (u₁ : ZMod (v₁ m)) := by rw [hx_eq]
    have hx_ne : x ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hx_eq
      have h10 : (1 : ZMod (v₁ m)) = 0 := by
        calc (1 : ZMod (v₁ m)) = (u₁⁻¹ : (ZMod (v₁ m))ˣ) * (u₁ : ZMod (v₁ m)) :=
              (Units.inv_mul u₁).symm
          _ = (u₁⁻¹ : (ZMod (v₁ m))ˣ) * 0 := by rw [hx_eq]
          _ = 0 := mul_zero _
      exact h1_ne h10
    have hfx : graphFun hm hD hcard hm_fix x = graphFun hm hD hcard hm_fix 1 := by
      rw [← hy_eq]
      exact ((mem_iff_eq_graphFun hm hD hcard hm_fix hx_ne y).mp hxyD).symm
    rcases (bruck_result10_two_to_one hm hD hcard hm_fix h1_ne hx_ne).mp hfx.symm with h | h
    · left
      apply Units.ext
      calc (u₂ : ZMod (v₁ m)) = (u₂ : ZMod (v₁ m)) * 1 := (mul_one _).symm
        _ = (u₂ : ZMod (v₁ m)) * x := by rw [h]
        _ = (u₁ : ZMod (v₁ m)) := hx_eq
    · right
      apply Units.ext
      show (u₂ : ZMod (v₁ m)) = -(u₁ : ZMod (v₁ m))
      calc (u₂ : ZMod (v₁ m)) = -((u₂ : ZMod (v₁ m)) * (-1)) := by ring
        _ = -((u₂ : ZMod (v₁ m)) * x) := by rw [h]
        _ = -(u₁ : ZMod (v₁ m)) := by rw [hx_eq]
  · rintro (rfl | rfl)
    · rfl
    · apply Finset.ext; rintro ⟨x, y⟩
      unfold dilateFst
      simp only [mem_image, Prod.exists, Prod.mk.injEq, Units.val_neg]
      have hnegD : ∀ a b, (a, b) ∈ D ↔ (-a, b) ∈ D := fun a b => by
        by_cases ha : a = 0
        · subst ha; simp
        · have hna : -a ≠ 0 := neg_ne_zero.mpr ha
          rw [mem_iff_eq_graphFun hm hD hcard hm_fix ha b,
            mem_iff_eq_graphFun hm hD hcard hm_fix hna b,
            bruck_result8_neg hm hD hcard hm_fix ha]
      constructor
      · rintro ⟨a, b, hab, rfl, rfl⟩
        exact ⟨-a, b, (hnegD a b).mp hab, by ring, rfl⟩
      · rintro ⟨a, b, hab, rfl, rfl⟩
        exact ⟨-a, b, (hnegD a b).mp hab, by ring, rfl⟩

/-- Equivalent statement for graph functions: `f_{D^{(u₁)}} = f_{D^{(u₂)}}` on `ZMod (v₁ m) \ {0}`
if and only if `u₂ = ±u₁`. -/
@[category API, AMS 5 11]
lemma dilateFst_graphFun_eq_iff {m : ℕ} (hm3 : 3 ≤ m)
    {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))} (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
    (u₁ u₂ : (ZMod (v₁ m))ˣ) :
    let hm : 1 ≤ m := by omega
    (∀ x : ZMod (v₁ m), x ≠ 0 →
      graphFun hm (dilateFst_isProdPDS u₁ hD) (by rw [dilateFst_card, hcard])
        (dilateFst_mul_fixed u₁ hm_fix) x =
      graphFun hm (dilateFst_isProdPDS u₂ hD) (by rw [dilateFst_card, hcard])
        (dilateFst_mul_fixed u₂ hm_fix) x) ↔
      u₂ = u₁ ∨ u₂ = -u₁ := by
  intro hm
  rw [← dilateFst_eq_iff hm3 hD hcard hm_fix u₁ u₂]
  constructor
  · intro hfg
    rw [eq_mkBruckSet hm (dilateFst_isProdPDS u₁ hD) (by rw [dilateFst_card, hcard])
      (dilateFst_mul_fixed u₁ hm_fix),
      eq_mkBruckSet hm (dilateFst_isProdPDS u₂ hD) (by rw [dilateFst_card, hcard])
      (dilateFst_mul_fixed u₂ hm_fix),
      dilateFst_baerSubplane u₁ D, dilateFst_baerSubplane u₂ D]
    apply Finset.ext; rintro ⟨x, y⟩
    simp only [mem_mkBruckSet]
    constructor
    · rintro (h | ⟨hx, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hx, hfg x hx⟩
    · rintro (h | ⟨hx, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hx, (hfg x hx).symm⟩
  · intro hDeq x hx
    have hmem : (x, graphFun hm (dilateFst_isProdPDS u₁ hD) (by rw [dilateFst_card, hcard])
        (dilateFst_mul_fixed u₁ hm_fix) x) ∈ dilateFst u₂ D := by
      rw [← hDeq]
      exact graphFun_mem hm _ _ _ hx
    exact (mem_iff_eq_graphFun hm (dilateFst_isProdPDS u₂ hD) (by rw [dilateFst_card, hcard])
      (dilateFst_mul_fixed u₂ hm_fix) hx _).mp hmem

/-- **Theorem 4.2(2) (`SQUARES_PROOF.md`, Eq. (24)) — Exact Residual Sign-Symmetry Count**:
For any `m ≥ 3` and any `m`-fixed product PDS `D` of order `m²`, the subgroup
`S = {u ∈ (ZMod (v₁ m))ˣ : u² = 1}` preserves `baerSubplane D` and `zSq` modulo `v₁ m`,
has exact cardinality `2 ^ ω(v₁ m)`, and acts with kernel `{±1}` on `D`, producing exactly
`2 ^ (ω(v₁ m) - 1)` distinct normalized product PDSs `D^{(u)}` (and distinct graph functions). -/
@[category API, AMS 5 11]
theorem residual_sign_symmetry_count {m : ℕ} (hm3 : 3 ≤ m)
    {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))} (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D) :
    let S : Finset (ZMod (v₁ m))ˣ := Finset.univ.filter (fun u => u ^ 2 = 1)
    (∀ u ∈ S, ∀ (M : ℕ) (hM : M ∣ v₁ m) (y : ZMod (v₂ m)),
      zSq (by omega : 1 ≤ m) hM (dilateFst_isProdPDS u hD) (by rw [dilateFst_card, hcard])
        (dilateFst_mul_fixed u hm_fix) y = zSq (by omega : 1 ≤ m) hM hD hcard hm_fix y) ∧
    (S.image (fun u => dilateFst u D)).card = 2 ^ ((v₁ m).primeFactors.card - 1) := by
  intro S
  have hm : 1 ≤ m := by omega
  have hv₁_gt1 : 1 < v₁ m := by
    unfold v₁
    have hle : m ≤ m ^ 2 := by nlinarith
    zify [hle]
    nlinarith
  refine ⟨?_, ?_⟩
  · intro u hu M hM y
    rw [dilateFst_zSq hm hM u hD hcard hm_fix y]
    have hsq : (u : ZMod (v₁ m)) ^ 2 = 1 := by
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val (mem_filter.mp hu).2
    rw [← map_pow, hsq, map_one, one_mul]
  · have hS_card : S.card = 2 ^ (v₁ m).primeFactors.card :=
      card_units_sq_eq_one_odd (odd_v₁ m)
    have hfib : ∀ D' ∈ S.image (fun u => dilateFst u D),
        (S.filter (fun u => dilateFst u D = D')).card = 2 := by
      intro D' hD'
      obtain ⟨u₀, hu₀, rfl⟩ := mem_image.mp hD'
      have hnu₀ : -u₀ ∈ S := by
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [neg_sq]
        exact (mem_filter.mp hu₀).2
      have hne : u₀ ≠ -u₀ := by
        intro heq
        have hval : (u₀ : ZMod (v₁ m)) = -(u₀ : ZMod (v₁ m)) := by
          simpa using congrArg Units.val heq
        have hu₀_zero : (u₀ : ZMod (v₁ m)) = 0 :=
          eq_zero_of_two_mul_eq_zero (odd_v₁ m) (by linear_combination hval)
        have h10 : (1 : ZMod (v₁ m)) = 0 := by
          calc (1 : ZMod (v₁ m)) = (u₀⁻¹ : (ZMod (v₁ m))ˣ) * (u₀ : ZMod (v₁ m)) :=
                (Units.inv_mul u₀).symm
            _ = 0 := by rw [hu₀_zero, mul_zero]
        have hdvd : v₁ m ∣ 1 := (ZMod.natCast_eq_zero_iff 1 (v₁ m)).mp (by simpa using h10)
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      have hset : S.filter (fun u => dilateFst u D = dilateFst u₀ D) = {u₀, -u₀} := by
        apply Finset.ext; intro u
        simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨_, heq⟩
          exact (dilateFst_eq_iff hm3 hD hcard hm_fix u₀ u).mp heq.symm
        · rintro (rfl | rfl)
          · exact ⟨hu₀, rfl⟩
          · exact ⟨hnu₀, ((dilateFst_eq_iff hm3 hD hcard hm_fix u₀ (-u₀)).mpr (Or.inr rfl)).symm⟩
      rw [hset, Finset.card_pair hne]
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := fun u : (ZMod (v₁ m))ˣ => dilateFst u D)
      (s := S) (t := S.image (fun u => dilateFst u D))
      (fun u hu => mem_image_of_mem _ hu)
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hS_card] at hsum
    have hω_pos : 1 ≤ (v₁ m).primeFactors.card := by
      have hexp : (v₁ m).primeFactors.Nonempty :=
        Nat.nonempty_primeFactors.mpr hv₁_gt1
      exact Finset.card_pos.mpr hexp
    have hpow : 2 ^ (v₁ m).primeFactors.card = 2 * 2 ^ ((v₁ m).primeFactors.card - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hω_pos, pow_succ']
    omega

/-! ## Section 6: Exact Soundness & Completeness of the Backtracking Algorithm
(`SQUARES_PROOF.md`, Section 5) -/

/-- **Exhaustiveness of Candidate Domain Representatives & Orbit Forcing (`SQUARES_PROOF.md`, §5.1,
Eq. (25))**:
For any `m ≥ 1`, any `m`-fixed product PDS `D` of order `m²`, and any `y ∈ K(D̄)`:
1. There exists a **unique** integer representative `r ∈ {1, …, (v₁(m) - 1)/2}` such that
   `f_D(r) = y`.
2. That representative satisfies `r² = zSq y` in `ZMod (v₁ m)`.
3. Choosing `f_D(r) = y` uniquely forces `f_D(± m^k * r) = m^k * y` for all `k : ℕ`. -/
@[category API, AMS 5 11]
theorem candidate_rep_unique_and_orbit_forced {m : ℕ} (hm : 1 ≤ m)
    {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))} (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
    {y : ZMod (v₂ m)} (hy : y ∈ KSet (baerSubplane D)) :
    ∃! r : ℕ, r ∈ Finset.Icc 1 (v₁ m / 2) ∧
      graphFun hm hD hcard hm_fix (r : ZMod (v₁ m)) = y ∧
      ((r : ZMod (v₁ m))) ^ 2 = zSq hm (dvd_refl (v₁ m)) hD hcard hm_fix y ∧
      ∀ k : ℕ,
        graphFun hm hD hcard hm_fix ((m : ZMod (v₁ m)) ^ k * (r : ZMod (v₁ m))) =
          (m : ZMod (v₂ m)) ^ k * y ∧
        graphFun hm hD hcard hm_fix (-((m : ZMod (v₁ m)) ^ k * (r : ZMod (v₁ m)))) =
          (m : ZMod (v₂ m)) ^ k * y := by
  obtain ⟨x, hx0, hfx⟩ := bruck_result10_surj hm hD hcard hm_fix y hy
  obtain ⟨t, ht⟩ := odd_v₁ m
  have hv₁_half : v₁ m / 2 = t := by omega
  have hx_val_lt : x.val < v₁ m := x.val_lt
  have hx_val_pos : 1 ≤ x.val := by
    by_contra h0
    have hx0' : x.val = 0 := by omega
    apply hx0
    rw [← ZMod.natCast_zmod_val x, hx0']; simp
  have hcast_ne : ∀ r ∈ Finset.Icc 1 (v₁ m / 2), (r : ZMod (v₁ m)) ≠ 0 := by
    intro r hr h0
    rcases mem_Icc.mp hr with ⟨hr1, hr2⟩
    have hdvd : v₁ m ∣ r := (ZMod.natCast_eq_zero_iff r (v₁ m)).mp h0
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hex : ∃ r ∈ Finset.Icc 1 (v₁ m / 2),
      graphFun hm hD hcard hm_fix (r : ZMod (v₁ m)) = y := by
    by_cases hle : x.val ≤ v₁ m / 2
    · refine ⟨x.val, mem_Icc.mpr ⟨hx_val_pos, hle⟩, ?_⟩
      rwa [ZMod.natCast_zmod_val]
    · refine ⟨v₁ m - x.val, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      have hcast : ((v₁ m - x.val : ℕ) : ZMod (v₁ m)) = -x := by
        rw [Nat.cast_sub (le_of_lt hx_val_lt), ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
      rw [hcast, bruck_result8_neg hm hD hcard hm_fix hx0, hfx]
  obtain ⟨r, hr_mem, hfr⟩ := hex
  have hr_ne : (r : ZMod (v₁ m)) ≠ 0 := hcast_ne r hr_mem
  have hr_sq : ((r : ZMod (v₁ m))) ^ 2 = zSq hm (dvd_refl (v₁ m)) hD hcard hm_fix y := by
    rw [← hfr, zSq_graphFun hm (dvd_refl (v₁ m)) hD hcard hm_fix hr_ne]
    have hid : ZMod.castHom (dvd_refl (v₁ m)) (ZMod (v₁ m)) (r : ZMod (v₁ m)) = (r : ZMod (v₁ m)) := by
      rw [map_natCast]
    rw [hid]
  have horb : ∀ k : ℕ,
      graphFun hm hD hcard hm_fix ((m : ZMod (v₁ m)) ^ k * (r : ZMod (v₁ m))) =
        (m : ZMod (v₂ m)) ^ k * y ∧
      graphFun hm hD hcard hm_fix (-((m : ZMod (v₁ m)) ^ k * (r : ZMod (v₁ m)))) =
        (m : ZMod (v₂ m)) ^ k * y := by
    intro k
    have hpos : graphFun hm hD hcard hm_fix ((m : ZMod (v₁ m)) ^ k * (r : ZMod (v₁ m))) =
        (m : ZMod (v₂ m)) ^ k * y := by
      induction k with
      | zero => simpa using hfr
      | succ k ih =>
        have hmk_ne : (m : ZMod (v₁ m)) ^ k * (r : ZMod (v₁ m)) ≠ 0 := by
          intro h0
          have hcop : Nat.Coprime (m ^ k) (v₁ m) := (coprime_m_v₁ m hm).pow_left k
          exact hr_ne (SidonSize4.mul_left_injective_zmod hcop (by simpa [Nat.cast_pow] using h0))
        calc graphFun hm hD hcard hm_fix ((m : ZMod (v₁ m)) ^ (k + 1) * (r : ZMod (v₁ m)))
            = graphFun hm hD hcard hm_fix ((m : ZMod (v₁ m)) * ((m : ZMod (v₁ m)) ^ k * (r : ZMod (v₁ m)))) := by
                ring_nf
          _ = (m : ZMod (v₂ m)) * graphFun hm hD hcard hm_fix ((m : ZMod (v₁ m)) ^ k * (r : ZMod (v₁ m))) :=
                bruck_result8_mul_m hm hD hcard hm_fix hmk_ne
          _ = (m : ZMod (v₂ m)) * ((m : ZMod (v₂ m)) ^ k * y) := by rw [ih]
          _ = (m : ZMod (v₂ m)) ^ (k + 1) * y := by ring
    have hmk_ne : (m : ZMod (v₁ m)) ^ k * (r : ZMod (v₁ m)) ≠ 0 := by
      intro h0
      have hcop : Nat.Coprime (m ^ k) (v₁ m) := (coprime_m_v₁ m hm).pow_left k
      exact hr_ne (SidonSize4.mul_left_injective_zmod hcop (by simpa [Nat.cast_pow] using h0))
    exact ⟨hpos, by rw [bruck_result8_neg hm hD hcard hm_fix hmk_ne, hpos]⟩
  refine ⟨r, ⟨hr_mem, hfr, hr_sq, horb⟩, ?_⟩
  rintro r' ⟨hr'_mem, hfr', _, _⟩
  have hr'_ne : (r' : ZMod (v₁ m)) ≠ 0 := hcast_ne r' hr'_mem
  rcases mem_Icc.mp hr_mem with ⟨hr1, hr2⟩
  rcases mem_Icc.mp hr'_mem with ⟨hr'1, hr'2⟩
  rcases (bruck_result10_two_to_one hm hD hcard hm_fix hr_ne hr'_ne).mp (hfr.trans hfr'.symm) with h | h
  · have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    exact hval
  · have hsum0 : ((r' + r : ℕ) : ZMod (v₁ m)) = 0 := by push_cast; linear_combination h
    have hdvd : v₁ m ∣ r' + r := (ZMod.natCast_eq_zero_iff _ _).mp hsum0
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega

/-- **Exact Soundness of `check_and_add` (`SQUARES_PROOF.md`, §5.3)**:
Every single pruning rejection in `certify_squares.py` / `certify_q64.py` (`check_and_add`) is a
strictly necessary condition for a valid `m`-fixed product PDS `D`:
for every `x, u ∈ ZMod (v₁ m) \ {0}` with `u ≠ x` and `u ≠ -x`, setting `d₁ = x - u` and
`d₂ = f_D(x) - f_D(u)`:
1. `d₁ ≠ 0` and `d₁ ≠ -d₁` (so `used_diff[d₁]` and `used_diff[-d₁]` are distinct sets on rollback),
2. `d₂ ≠ 0` (`d2 == 0` rejection is necessary),
3. `f_D(d₁) - d₂ ∉ baerSubplane D` (Type C vs. Type A collision rejection is necessary),
4. `f_D(d₁) + d₂ ∉ baerSubplane D` (Type C vs. Type B collision rejection is necessary),
5. `∀ x', u' ≠ 0, x' - u' = d₁ → x' ≠ x → f_D(x') - f_D(u') ≠ d₂` (`d2 ∈ used_diff[d1]` rejection
   is necessary). -/
@[category API, AMS 5 11]
theorem check_and_add_soundness {m : ℕ} (hm : 1 ≤ m)
    {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))} (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
    {x u : ZMod (v₁ m)} (hx : x ≠ 0) (hu : u ≠ 0) (hux : u ≠ x) (hunx : u ≠ -x) :
    let f := graphFun hm hD hcard hm_fix
    let D₀ := baerSubplane D
    let d₁ := x - u
    let d₂ := f x - f u
    d₁ ≠ 0 ∧
    d₁ ≠ -d₁ ∧
    d₂ ≠ 0 ∧
    f d₁ - d₂ ∉ D₀ ∧
    f d₁ + d₂ ∉ D₀ ∧
    (∀ x' u' : ZMod (v₁ m), x' ≠ 0 → u' ≠ 0 → x' - u' = d₁ → x' ≠ x → f x' - f u' ≠ d₂) := by
  intro f D₀ d₁ d₂
  obtain ⟨hBaer, hBaerCard⟩ := bruck_result6 hm hD hm_fix
  have hD_mk : IsProdPDS (mkBruckSet D₀ f) := by
    rwa [← eq_mkBruckSet hm hD hcard hm_fix]
  have hd₁ : d₁ ≠ 0 := sub_ne_zero.mpr hux.symm
  have hd₁_neg : d₁ ≠ -d₁ := fun h =>
    hd₁ (eq_zero_of_two_mul_eq_zero (odd_v₁ m) (by linear_combination h))
  have hd₂ : d₂ ≠ 0 := by
    intro h0
    have hfeq : f x = f u := sub_eq_zero.mp h0
    rcases (bruck_result10_two_to_one hm hD hcard hm_fix hx hu).mp hfeq with h | h
    · exact hux h
    · exact hunx h
  have hr9 := (bruck_result9_iff hm hBaer hBaerCard f).mp hD_mk d₁ hd₁
  have hu_nd₁ : u ≠ -d₁ := fun h => hx (by dsimp [d₁] at h; linear_combination h)
  have hu_add : u + d₁ = x := by dsimp [d₁]; ring
  refine ⟨hd₁, hd₁_neg, hd₂, ?_, ?_, ?_⟩
  · intro hmem
    have hAC := hr9.2.2.1 u hu hu_nd₁ (f d₁ - d₂) hmem
    apply hAC
    rw [hu_add]; dsimp [d₂]; ring
  · intro hmem
    have hBC := hr9.2.2.2 u hu hu_nd₁ (f d₁ + d₂) hmem
    have hneg : f (-d₁) = f d₁ := bruck_result8_neg hm hD hcard hm_fix hd₁
    apply hBC
    rw [hu_add, hneg]; dsimp [d₂]; ring
  · intro x' u' hx' hu' hdiff hne heq
    have hu'_nd₁ : u' ≠ -d₁ := fun h => hx' (by linear_combination hdiff + h)
    have hu'_add : u' + d₁ = x' := by linear_combination -hdiff
    have hCC := hr9.2.1 u' u hu' hu'_nd₁ hu hu_nd₁
    have hu'_eq : u' = u := hCC (by rw [hu'_add, hu_add]; exact heq)
    apply hne
    rw [← hu'_add, hu'_eq, hu_add]

/-- **Complete Characterization of Valid Backtracking Solutions (`SQUARES_PROOF.md`, §5.3 & §5.5)**:
Given any `m`-fixed PDS `D₀` of order `m` in `ZMod (v₂ m)` and any function
`f : ZMod (v₁ m) → ZMod (v₂ m)`, the Bruck set `mkBruckSet D₀ f` is a product PDS of cardinality
`m² + 1` (and hence lifts via `(crtEquiv m hm).symm` to a genuine `(V m, m² + 1, 1)` cyclic planar
difference set in `ZMod (V m)`) **if and only if** `f` satisfies the exact conditions enforced by
the backtracking algorithm (`f(-x) = f(x)`, `f(x) ∈ K(D₀)`, and the `check_and_add` difference
conditions for all `x, u ≠ 0` with `u ≠ ±x`). -/
@[category API, AMS 5 11]
theorem check_and_add_iff_isProdPDS {m : ℕ} (hm : 1 ≤ m)
    {D₀ : Finset (ZMod (v₂ m))} (hD₀ : Scratch329.IsZModPDS D₀) (hD₀_card : D₀.card = m + 1)
    (f : ZMod (v₁ m) → ZMod (v₂ m))
    (heven : ∀ x : ZMod (v₁ m), x ≠ 0 → f (-x) = f x) :
    IsProdPDS (mkBruckSet D₀ f) ↔
      (∀ x : ZMod (v₁ m), x ≠ 0 → f x ∈ KSet D₀) ∧
      (∀ x u : ZMod (v₁ m), x ≠ 0 → u ≠ 0 → u ≠ x → u ≠ -x →
        let d₁ := x - u
        let d₂ := f x - f u
        d₂ ≠ 0 ∧
        f d₁ - d₂ ∉ D₀ ∧
        f d₁ + d₂ ∉ D₀ ∧
        ∀ x' u' : ZMod (v₁ m), x' ≠ 0 → u' ≠ 0 → x' - u' = d₁ → x' ≠ x → f x' - f u' ≠ d₂) := by
  rw [bruck_result9_iff hm hD₀ hD₀_card f]
  constructor
  · intro hr9
    have hK : ∀ x : ZMod (v₁ m), x ≠ 0 → f x ∈ KSet D₀ := by
      intro x hx
      rw [mem_KSet]
      intro a ha b hb heq
      exact (hr9 x hx).1 a ha b hb (by rw [heven x hx]; linear_combination heq)
    refine ⟨hK, fun x u hx hu hux hunx => ?_⟩
    set d₁ := x - u
    set d₂ := f x - f u
    have hd₁ : d₁ ≠ 0 := sub_ne_zero.mpr hux.symm
    have hu_nd₁ : u ≠ -d₁ := fun h => hx (by dsimp [d₁] at h; linear_combination h)
    have hu_add : u + d₁ = x := by dsimp [d₁]; ring
    have hd₂ : d₂ ≠ 0 := by
      intro h0
      have hfeq : f x = f u := sub_eq_zero.mp h0
      -- Use Type C injectivity at d₁_mid = (x + u) / 2, or directly compare with (-d₁ / 2)
      obtain ⟨u2, hu2⟩ := (ZMod.isUnit_iff_coprime 2 (v₁ m)).mpr (coprime_two_v₁ m)
      let inv2 : ZMod (v₁ m) := (u2⁻¹ : (ZMod (v₁ m))ˣ)
      have h2inv : (2 : ZMod (v₁ m)) * inv2 = 1 := by
        show ((2 : ℕ) : ZMod (v₁ m)) * (u2⁻¹ : (ZMod (v₁ m))ˣ) = 1
        rw [← hu2, Units.mul_inv]
      let a : ZMod (v₁ m) := inv2 * (x + u)
      let b : ZMod (v₁ m) := inv2 * (x - u)
      have hab1 : b + a = x := by
        have : (2 : ZMod (v₁ m)) * (b + a - x) = 0 := by
          dsimp [a, b]; linear_combination (x + u + (x - u)) * h2inv
        exact sub_eq_zero.mp (eq_zero_of_two_mul_eq_zero (odd_v₁ m) this)
      have hab2 : -b + a = u := by
        have : (2 : ZMod (v₁ m)) * (-b + a - u) = 0 := by
          dsimp [a, b]; linear_combination (x + u - (x - u)) * h2inv
        exact sub_eq_zero.mp (eq_zero_of_two_mul_eq_zero (odd_v₁ m) this)
      have ha0 : a ≠ 0 := by
        intro ha
        have h1 : x + u = 0 := by
          have := congrArg (fun z => (2 : ZMod (v₁ m)) * z) ha
          dsimp [a] at this
          linear_combination this - (x + u) * h2inv
        exact hunx (eq_neg_of_add_eq_zero_right h1)
      have hb0 : b ≠ 0 := by
        intro hb
        have h1 : x - u = 0 := by
          have := congrArg (fun z => (2 : ZMod (v₁ m)) * z) hb
          dsimp [b] at this
          linear_combination this - (x - u) * h2inv
        exact hux (sub_eq_zero.mp h1).symm
      have hb_eq : b = -b := (hr9 a ha0).2.1 b (-b) hb0
        (fun h => hx (by rw [← hab1, h, neg_add_cancel]))
        (neg_ne_zero.mpr hb0)
        (fun h => hu (by rw [← hab2, h, neg_add_cancel]))
        (by rw [hab1, hab2, heven b hb0, hfeq])
      exact hb0 (eq_zero_of_two_mul_eq_zero (odd_v₁ m) (by linear_combination hb_eq))
    refine ⟨hd₂, ?_, ?_, ?_⟩
    · intro hmem
      exact (hr9 d₁ hd₁).2.2.1 u hu hu_nd₁ (f d₁ - d₂) hmem (by rw [hu_add]; dsimp [d₂]; ring)
    · intro hmem
      exact (hr9 d₁ hd₁).2.2.2 u hu hu_nd₁ (f d₁ + d₂) hmem
        (by rw [hu_add, heven d₁ hd₁]; dsimp [d₂]; ring)
    · intro x' u' hx' hu' hdiff hne heq
      have hu'_nd₁ : u' ≠ -d₁ := fun h => hx' (by linear_combination hdiff + h)
      have hu'_add : u' + d₁ = x' := by linear_combination -hdiff
      have hu'_eq : u' = u := (hr9 d₁ hd₁).2.1 u' u hu' hu'_nd₁ hu hu_nd₁
        (by rw [hu'_add, hu_add]; exact heq)
      exact hne (by rw [← hu'_add, hu'_eq, hu_add])
  · rintro ⟨hK, hchk⟩ d₁ hd₁
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- Type A vs Type B: follows from f(d₁) ∈ K(D₀) and f(-d₁) = f(d₁)
      intro a ha b hb heq
      exact (mem_KSet.mp (hK d₁ hd₁)) a ha b hb (by rw [heven d₁ hd₁] at heq; linear_combination heq)
    · -- Type C vs Type C
      intro u₁ u₂ hu₁ hu₁nd hu₂ hu₂nd heq
      set x₁ := u₁ + d₁
      set x₂ := u₂ + d₁
      have hx₁ : x₁ ≠ 0 := fun h => hu₁nd (eq_neg_of_add_eq_zero_left h)
      have hx₂ : x₂ ≠ 0 := fun h => hu₂nd (eq_neg_of_add_eq_zero_left h)
      have hu₁x₁ : u₁ ≠ x₁ := fun h => hd₁ (by dsimp [x₁] at h; linear_combination -h)
      have hu₂x₂ : u₂ ≠ x₂ := fun h => hd₁ (by dsimp [x₂] at h; linear_combination -h)
      by_cases h1 : u₁ = -x₁
      · by_cases h2 : u₂ = -x₂
        · have h2u : (2 : ZMod (v₁ m)) * (u₁ - u₂) = 0 := by
            dsimp [x₁, x₂] at h1 h2; linear_combination h1 - h2
          exact sub_eq_zero.mp (eq_zero_of_two_mul_eq_zero (odd_v₁ m) h2u)
        · exfalso
          have hd₂_zero : f x₂ - f u₂ = 0 := by
            rw [← heq, h1, heven x₁ hx₁, sub_self]
          exact (hchk x₂ u₂ hx₂ hu₂ hu₂x₂ h2).1 hd₂_zero
      · by_contra hne
        have hxne : x₂ ≠ x₁ := fun h => hne (by dsimp [x₁, x₂] at h; linear_combination -h)
        exact (hchk x₁ u₁ hx₁ hu₁ hu₁x₁ h1).2.2.2 x₂ u₂ hx₂ hu₂
          (by dsimp [x₁, x₂]; ring) hxne heq.symm
    · -- Type A vs Type C
      intro u hu hund a ha heq
      set x := u + d₁
      have hx : x ≠ 0 := fun h => hund (eq_neg_of_add_eq_zero_left h)
      have hux : u ≠ x := fun h => hd₁ (by dsimp [x] at h; linear_combination -h)
      by_cases hunx : u = -x
      · have h0 : f d₁ = a := by
          rw [hunx, heven x hx, sub_self] at heq
          exact sub_eq_zero.mp heq.symm
        exact Finset.disjoint_left.mp (disjoint_baer_KSet D₀) (h0 ▸ ha) (hK d₁ hd₁)
      · have hmem : f (x - u) - (f x - f u) ∈ D₀ := by
          have hd_eq : x - u = d₁ := by dsimp [x]; ring
          rw [hd_eq]
          have ha_eq : f d₁ - (f x - f u) = a := by linear_combination -heq
          rwa [ha_eq]
        exact (hchk x u hx hu hux hunx).2.1 hmem
    · -- Type B vs Type C
      intro u hu hund b hb heq
      set x := u + d₁
      have hx : x ≠ 0 := fun h => hund (eq_neg_of_add_eq_zero_left h)
      have hux : u ≠ x := fun h => hd₁ (by dsimp [x] at h; linear_combination -h)
      by_cases hunx : u = -x
      · have h0 : f d₁ = b := by
          rw [hunx, heven x hx, sub_self, heven d₁ hd₁] at heq
          exact (sub_eq_zero.mp heq.symm).symm
        exact Finset.disjoint_left.mp (disjoint_baer_KSet D₀) (h0 ▸ hb) (hK d₁ hd₁)
      · have hmem : f (x - u) + (f x - f u) ∈ D₀ := by
          have hd_eq : x - u = d₁ := by dsimp [x]; ring
          rw [hd_eq]
          have hb_eq : f d₁ + (f x - f u) = b := by
            rw [heven d₁ hd₁] at heq; linear_combination heq
          rwa [hb_eq]
        exact (hchk x u hx hu hux hunx).2.2.1 hmem

/-- Lifting a valid backtracking solution `f` via CRT produces a genuine cyclic planar difference
set in `ZMod (V m)` of cardinality `m² + 1`. -/
@[category API, AMS 5 11]
theorem complete_assignment_isZModPDS {m : ℕ} (hm : 1 ≤ m)
    {D₀ : Finset (ZMod (v₂ m))} (hD₀ : Scratch329.IsZModPDS D₀) (hD₀_card : D₀.card = m + 1)
    (f : ZMod (v₁ m) → ZMod (v₂ m))
    (heven : ∀ x : ZMod (v₁ m), x ≠ 0 → f (-x) = f x)
    (hK : ∀ x : ZMod (v₁ m), x ≠ 0 → f x ∈ KSet D₀)
    (hchk : ∀ x u : ZMod (v₁ m), x ≠ 0 → u ≠ 0 → u ≠ x → u ≠ -x →
      let d₁ := x - u
      let d₂ := f x - f u
      d₂ ≠ 0 ∧
      f d₁ - d₂ ∉ D₀ ∧
      f d₁ + d₂ ∉ D₀ ∧
      ∀ x' u' : ZMod (v₁ m), x' ≠ 0 → u' ≠ 0 → x' - u' = d₁ → x' ≠ x → f x' - f u' ≠ d₂) :
    let B : Finset (ZMod (V m)) := (mkBruckSet D₀ f).image (crtEquiv m hm).symm
    Scratch329.IsZModPDS B ∧ B.card = m ^ 2 + 1 := by
  intro B
  have hprod : IsProdPDS (mkBruckSet D₀ f) :=
    (check_and_add_iff_isProdPDS hm hD₀ hD₀_card f heven).mpr ⟨hK, hchk⟩
  have hB_img : B.image (crtEquiv m hm) = mkBruckSet D₀ f := by
    apply Finset.ext; intro p
    simp only [B, mem_image]
    constructor
    · rintro ⟨z, ⟨q, hq, rfl⟩, rfl⟩
      simpa using hq
    · intro hp
      exact ⟨(crtEquiv m hm).symm p, ⟨p, hp, rfl⟩, (crtEquiv m hm).apply_symm_apply p⟩
  have hB_pds : Scratch329.IsZModPDS B := by
    rw [isZModPDS_iff_crt_isProdPDS hm B, hB_img]
    exact hprod
  have hB_card : B.card = m ^ 2 + 1 := by
    rw [Finset.card_image_of_injective _ (crtEquiv m hm).symm.injective]
    unfold mkBruckSet
    have hdisj : Disjoint (D₀.image (fun y => ((0 : ZMod (v₁ m)), y)))
        (((Finset.univ : Finset (ZMod (v₁ m))).erase 0).image (fun x => (x, f x))) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨y, _, rfl⟩ := mem_image.mp hp1
      obtain ⟨x, hx, heq⟩ := mem_image.mp hp2
      exact (mem_erase.mp hx).1 (congrArg Prod.fst heq)
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h),
      Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h),
      hD₀_card, Finset.card_erase_of_mem (mem_univ 0),
      Finset.card_univ, ZMod.card]
    unfold v₁
    have hle : m ≤ m ^ 2 := by nlinarith
    omega
  exact ⟨hB_pds, hB_card⟩

/-! ## Section 7: Generalization Theory — `p₀`-Invariant Reduction, Even-Power Square-Matrix
Collapse, and Unconditional Sign Rigidity -/

/-! ### 7.1 General Multiplier (`k = p₀`) Orbit Reduction -/

/-- If `k` fixes `D₀` and `Nat.Coprime k (v₂ m)`, then `KSet D₀` is `k`-invariant. -/
@[category API, AMS 5 11]
lemma mem_KSet_mul_k_iff {m k : ℕ} {D₀ : Finset (ZMod (v₂ m))}
    (hk_cop : Nat.Coprime k (v₂ m))
    (hD₀k : ∀ y ∈ D₀, (k : ZMod (v₂ m)) * y ∈ D₀) (y : ZMod (v₂ m)) :
    (k : ZMod (v₂ m)) * y ∈ KSet D₀ ↔ y ∈ KSet D₀ := by
  have hk_inj : Function.Injective (fun z : ZMod (v₂ m) => (k : ZMod (v₂ m)) * z) :=
    SidonSize4.mul_left_injective_zmod hk_cop
  have hD₀_img : D₀.image (fun z => (k : ZMod (v₂ m)) * z) = D₀ := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz; obtain ⟨w, hw, rfl⟩ := mem_image.mp hz; exact hD₀k w hw
    · rw [Finset.card_image_of_injective _ hk_inj]
  simp only [mem_KSet]
  constructor
  · intro h a ha b hb heq
    apply h ((k : ZMod (v₂ m)) * a) (hD₀k a ha) ((k : ZMod (v₂ m)) * b) (hD₀k b hb)
    calc 2 * ((k : ZMod (v₂ m)) * y) = (k : ZMod (v₂ m)) * (2 * y) := by ring
      _ = (k : ZMod (v₂ m)) * (a + b) := by rw [heq]
      _ = (k : ZMod (v₂ m)) * a + (k : ZMod (v₂ m)) * b := by ring
  · intro h a ha b hb heq
    have ha' : a ∈ D₀.image (fun z => (k : ZMod (v₂ m)) * z) := by rwa [hD₀_img]
    have hb' : b ∈ D₀.image (fun z => (k : ZMod (v₂ m)) * z) := by rwa [hD₀_img]
    obtain ⟨a₀, ha₀, rfl⟩ := mem_image.mp ha'
    obtain ⟨b₀, hb₀, rfl⟩ := mem_image.mp hb'
    apply h a₀ ha₀ b₀ hb₀
    apply hk_inj
    calc (k : ZMod (v₂ m)) * (2 * y) = 2 * ((k : ZMod (v₂ m)) * y) := by ring
      _ = (k : ZMod (v₂ m)) * a₀ + (k : ZMod (v₂ m)) * b₀ := heq
      _ = (k : ZMod (v₂ m)) * (a₀ + b₀) := by ring

/-- If `k` fixes `D₀` and `Nat.Coprime k (v₂ m)`, then `fiberWeight D₀` is `k`-invariant. -/
@[category API, AMS 5 11]
lemma fiberWeight_mul_k {m k : ℕ} {D₀ : Finset (ZMod (v₂ m))}
    (hk_cop : Nat.Coprime k (v₂ m))
    (hD₀k : ∀ y ∈ D₀, (k : ZMod (v₂ m)) * y ∈ D₀) (y : ZMod (v₂ m)) :
    fiberWeight D₀ ((k : ZMod (v₂ m)) * y) = fiberWeight D₀ y := by
  have hk_inj : Function.Injective (fun z : ZMod (v₂ m) => (k : ZMod (v₂ m)) * z) :=
    SidonSize4.mul_left_injective_zmod hk_cop
  have hD₀_img : D₀.image (fun z => (k : ZMod (v₂ m)) * z) = D₀ := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz; obtain ⟨w, hw, rfl⟩ := mem_image.mp hz; exact hD₀k w hw
    · rw [Finset.card_image_of_injective _ hk_inj]
  have hmemD : (k : ZMod (v₂ m)) * y ∈ D₀ ↔ y ∈ D₀ := by
    constructor
    · intro h
      have h' : (k : ZMod (v₂ m)) * y ∈ D₀.image (fun z => (k : ZMod (v₂ m)) * z) := by rwa [hD₀_img]
      obtain ⟨w, hw, hwy⟩ := mem_image.mp h'
      rwa [← hk_inj hwy]
    · exact hD₀k y
  unfold fiberWeight
  simp only [hmemD, mem_KSet_mul_k_iff hk_cop hD₀k]

/-- Iteration of `fiberWeight_mul_k`: `fiberWeight D₀ (k^t * y) = fiberWeight D₀ y`. -/
@[category API, AMS 5 11]
lemma fiberWeight_mul_k_pow {m k : ℕ} {D₀ : Finset (ZMod (v₂ m))}
    (hk_cop : Nat.Coprime k (v₂ m))
    (hD₀k : ∀ y ∈ D₀, (k : ZMod (v₂ m)) * y ∈ D₀) (t : ℕ) (y : ZMod (v₂ m)) :
    fiberWeight D₀ ((k : ZMod (v₂ m)) ^ t * y) = fiberWeight D₀ y := by
  induction t generalizing y with
  | zero => simp
  | succ t ih =>
    have hpow : (k : ZMod (v₂ m)) ^ (t + 1) * y =
        (k : ZMod (v₂ m)) * ((k : ZMod (v₂ m)) ^ t * y) := by ring
    rw [hpow, fiberWeight_mul_k hk_cop hD₀k, ih]

/-- Equivariance of `zSq` under any multiplier `k` fixing `D` (e.g., `k = p₀` when `m = p₀^r₀`):
`zSq (k * y) = k² * zSq y` in `ZMod M`. -/
@[category API, AMS 5 11]
lemma zSq_mul_k {m M k : ℕ} (hm : 1 ≤ m) (hM : M ∣ v₁ m)
    {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))} (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
    (hk₁ : Nat.Coprime k (v₁ m)) (hk₂ : Nat.Coprime k (v₂ m))
    (hk_fix : ∀ x y, (x, y) ∈ D → ((k : ZMod (v₁ m)) * x, (k : ZMod (v₂ m)) * y) ∈ D)
    (y : ZMod (v₂ m)) :
    zSq hm hM hD hcard hm_fix ((k : ZMod (v₂ m)) * y) =
      (k : ZMod M) ^ 2 * zSq hm hM hD hcard hm_fix y := by
  have hBaer_k : ∀ z ∈ baerSubplane D, (k : ZMod (v₂ m)) * z ∈ baerSubplane D := by
    intro z hz; rw [mem_baerSubplane] at hz ⊢; simpa using hk_fix 0 z hz
  by_cases hyK : y ∈ KSet (baerSubplane D)
  · obtain ⟨x, hx0, rfl⟩ := bruck_result10_surj hm hD hcard hm_fix y hyK
    have hkx0 : (k : ZMod (v₁ m)) * x ≠ 0 := fun h0 =>
      hx0 (SidonSize4.mul_left_injective_zmod hk₁ (by simpa using h0))
    rw [← bruck_result8_mul hm hD hcard hm_fix hk₁ hk_fix hx0,
      zSq_graphFun hm hM hD hcard hm_fix hkx0,
      zSq_graphFun hm hM hD hcard hm_fix hx0,
      map_mul, map_natCast, mul_pow]
  · have hkyK : (k : ZMod (v₂ m)) * y ∉ KSet (baerSubplane D) := by
      rwa [mem_KSet_mul_k_iff hk₂ hBaer_k]
    unfold zSq
    rw [dif_neg hkyK, dif_neg hyK, mul_zero]

/-- Iteration of `zSq_mul_k`: `zSq (k^t * y) = (k²)^t * zSq y` in `ZMod M`. -/
@[category API, AMS 5 11]
lemma zSq_mul_k_pow {m M k : ℕ} (hm : 1 ≤ m) (hM : M ∣ v₁ m)
    {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))} (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
    (hk₁ : Nat.Coprime k (v₁ m)) (hk₂ : Nat.Coprime k (v₂ m))
    (hk_fix : ∀ x y, (x, y) ∈ D → ((k : ZMod (v₁ m)) * x, (k : ZMod (v₂ m)) * y) ∈ D)
    (t : ℕ) (y : ZMod (v₂ m)) :
    zSq hm hM hD hcard hm_fix ((k : ZMod (v₂ m)) ^ t * y) =
      ((k : ZMod M) ^ 2) ^ t * zSq hm hM hD hcard hm_fix y := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hpow : (k : ZMod (v₂ m)) ^ (t + 1) * y =
        (k : ZMod (v₂ m)) * ((k : ZMod (v₂ m)) ^ t * y) := by ring
    rw [hpow, zSq_mul_k hm hM hD hcard hm_fix hk₁ hk₂ hk_fix, ih]
    ring

/-- **Short-Orbit Vanishing**: If `y` has `⟨k⟩`-orbit length dividing `L` (i.e. `k^L * y = y` in
`ZMod (v₂ m)`) and `(k²)^L - 1` is a unit in `ZMod M`, then `zSq y = 0` in `ZMod M`. -/
@[category API, AMS 5 11]
lemma zSq_eq_zero_of_orbit_length_unit {m M k L : ℕ} (hm : 1 ≤ m) (hM : M ∣ v₁ m)
    {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))} (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
    (hk₁ : Nat.Coprime k (v₁ m)) (hk₂ : Nat.Coprime k (v₂ m))
    (hk_fix : ∀ x y, (x, y) ∈ D → ((k : ZMod (v₁ m)) * x, (k : ZMod (v₂ m)) * y) ∈ D)
    {y : ZMod (v₂ m)} (hper : (k : ZMod (v₂ m)) ^ L * y = y)
    (hunit : IsUnit (((k : ZMod M) ^ 2) ^ L - 1)) :
    zSq hm hM hD hcard hm_fix y = 0 := by
  have h1 := zSq_mul_k_pow hm hM hD hcard hm_fix hk₁ hk₂ hk_fix L y
  rw [hper] at h1
  have h2 : (((k : ZMod M) ^ 2) ^ L - 1) * zSq hm hM hD hcard hm_fix y = 0 := by
    linear_combination -h1
  exact hunit.mul_right_eq_zero.mp h2

/-- A finite set `Y_reps` with orbit-length function `L : ZMod (v₂ m) → ℕ` is a complete set of
`⟨k⟩`-orbit representatives of `S ⊆ ZMod (v₂ m)` if `(y₀, t) ↦ k^t * y₀` (`y₀ ∈ Y_reps`,
`t < L y₀`) is a bijection onto `S`. -/
def IsGeneralOrbitReps {m : ℕ} (k : ℕ) (S Y_reps : Finset (ZMod (v₂ m)))
    (L : ZMod (v₂ m) → ℕ) : Prop :=
  (∀ y₀ ∈ Y_reps, ∀ t < L y₀, (k : ZMod (v₂ m)) ^ t * y₀ ∈ S) ∧
  (∀ y ∈ S, ∃! p : ZMod (v₂ m) × ℕ,
    p.1 ∈ Y_reps ∧ p.2 < L p.1 ∧ (k : ZMod (v₂ m)) ^ p.2 * p.1 = y)

/-- **`⟨k⟩`-Orbit-Reduced Homogeneous Second-Moment Equation (Lossless `p₀`-Invariant System)**:
For any multiplier `k` fixing `D` (such as `k = p₀` for a prime power `m = p₀^r₀`, proved in
`square_order_canonical_m_fixed` and `pin_baer_subplane`), any `M ∣ v₁ m` with `Nat.Coprime 6 M`,
and any `⟨k⟩`-orbit representatives `(Y_reps, L)` of `(KSet (baerSubplane D)).erase 0`,
`∑ y₀ ∈ Y_reps, zSq y₀ * ∑ t ∈ range (L y₀), (k²)^t * (T(k^t y₀ + d) + T(k^t y₀ - d)) = 0`
in `ZMod M`. -/
@[category API, AMS 5 11]
theorem second_moment_k_orbit_homogeneous {m M k : ℕ} (hm : 1 ≤ m) (hM : M ∣ v₁ m)
    (hcop6 : Nat.Coprime 6 M)
    {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))} (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
    (hk₁ : Nat.Coprime k (v₁ m)) (hk₂ : Nat.Coprime k (v₂ m))
    (hk_fix : ∀ x y, (x, y) ∈ D → ((k : ZMod (v₁ m)) * x, (k : ZMod (v₂ m)) * y) ∈ D)
    {Y_reps : Finset (ZMod (v₂ m))} {L : ZMod (v₂ m) → ℕ}
    (hreps : IsGeneralOrbitReps k ((KSet (baerSubplane D)).erase 0) Y_reps L)
    {d : ZMod (v₂ m)} (hd : d ≠ 0) :
    ∑ y₀ ∈ Y_reps,
      zSq hm hM hD hcard hm_fix y₀ *
        (∑ t ∈ Finset.range (L y₀),
          ((k : ZMod M) ^ 2) ^ t *
            ((fiberWeight (baerSubplane D) ((k : ZMod (v₂ m)) ^ t * y₀ + d) +
              fiberWeight (baerSubplane D) ((k : ZMod (v₂ m)) ^ t * y₀ - d) : ℕ) : ZMod M)) = 0 := by
  have hhom := second_moment_homogeneous hm hM hcop6 hD hcard hm_fix hd
  have hz0_zero : zSq hm hM hD hcard hm_fix 0 = 0 := by
    by_cases h0K : (0 : ZMod (v₂ m)) ∈ KSet (baerSubplane D)
    · obtain ⟨x, hx0, hfx⟩ := bruck_result10_surj hm hD hcard hm_fix 0 h0K
      have hmx_eq : graphFun hm hD hcard hm_fix ((m : ZMod (v₁ m)) * x) =
          graphFun hm hD hcard hm_fix x := by
        rw [bruck_result8_mul_m hm hD hcard hm_fix hx0, hfx, mul_zero]
      have hmx0 : (m : ZMod (v₁ m)) * x ≠ 0 := fun h0 =>
        hx0 (SidonSize4.mul_left_injective_zmod (coprime_m_v₁ m hm) (by simpa using h0))
      have hmx_neg : (m : ZMod (v₁ m)) * x = -x := by
        rcases (bruck_result10_two_to_one hm hD hcard hm_fix hx0 hmx0).mp hmx_eq.symm with h | h
        · exact (domain_mul_m_ne_self hm hx0 h).elim
        · exact h
      obtain ⟨hm3, hx_eq⟩ := (domain_mul_m_eq_neg_iff hm hx0).mp hmx_neg
      have hdiv3 : 3 ∣ v₁ m := (three_dvd_v₁_iff m hm).mpr hm3
      have hcop3M : Nat.Coprime 3 M := Nat.Coprime.coprime_dvd_left (by decide : 3 ∣ 6) hcop6
      have hM_div3 : M ∣ v₁ m / 3 := by
        have h1 : M ∣ 3 * (v₁ m / 3) := by rwa [Nat.mul_div_cancel' hdiv3]
        exact hcop3M.symm.dvd_of_dvd_mul_left h1
      have hcast0 : ZMod.castHom hM (ZMod M) ((v₁ m / 3 : ℕ) : ZMod (v₁ m)) = 0 := by
        rw [map_natCast]
        exact (ZMod.natCast_eq_zero_iff _ _).mpr hM_div3
      rw [← hfx, zSq_graphFun hm hM hD hcard hm_fix hx0]
      rcases hx_eq with rfl | rfl
      · rw [hcast0]; ring
      · rw [map_neg, hcast0]; ring
    · unfold zSq; rw [dif_neg h0K]
  have hhom_erase : ∑ y ∈ (KSet (baerSubplane D)).erase 0,
      zSq hm hM hD hcard hm_fix y *
        ((fiberWeight (baerSubplane D) (y + d) + fiberWeight (baerSubplane D) (y - d) : ℕ) : ZMod M) = 0 := by
    by_cases h0K : (0 : ZMod (v₂ m)) ∈ KSet (baerSubplane D)
    · rw [← Finset.add_sum_erase _ _ h0K, hz0_zero, zero_mul, zero_add] at hhom
      exact hhom
    · rwa [Finset.erase_eq_of_notMem h0K]
  rw [← hhom_erase]
  have hbij : ∑ y ∈ (KSet (baerSubplane D)).erase 0,
        zSq hm hM hD hcard hm_fix y *
          ((fiberWeight (baerSubplane D) (y + d) + fiberWeight (baerSubplane D) (y - d) : ℕ) : ZMod M) =
      ∑ s ∈ Y_reps.sigma (fun y₀ => Finset.range (L y₀)),
        zSq hm hM hD hcard hm_fix ((k : ZMod (v₂ m)) ^ s.2 * s.1) *
          ((fiberWeight (baerSubplane D) ((k : ZMod (v₂ m)) ^ s.2 * s.1 + d) +
            fiberWeight (baerSubplane D) ((k : ZMod (v₂ m)) ^ s.2 * s.1 - d) : ℕ) : ZMod M) := by
    symm
    apply Finset.sum_nbij' (fun s => (k : ZMod (v₂ m)) ^ s.2 * s.1)
      (fun y => if hy : y ∈ (KSet (baerSubplane D)).erase 0 then
        let p := Classical.choose (hreps.2 y hy)
        ⟨p.1, p.2⟩ else ⟨0, 0⟩)
    · intro s hs
      rcases mem_sigma.mp hs with ⟨hy₀, ht⟩
      exact hreps.1 s.1 hy₀ s.2 (mem_range.mp ht)
    · intro y hy
      rw [dif_pos hy]
      have hspec := (Classical.choose_spec (hreps.2 y hy)).1
      exact mem_sigma.mpr ⟨hspec.1, mem_range.mpr hspec.2.1⟩
    · intro s hs
      rcases mem_sigma.mp hs with ⟨hy₀, ht⟩
      have hmem := hreps.1 s.1 hy₀ s.2 (mem_range.mp ht)
      rw [dif_pos hmem]
      have huniq := (Classical.choose_spec (hreps.2 _ hmem)).2 (s.1, s.2)
        ⟨hy₀, mem_range.mp ht, rfl⟩
      cases s
      exact Sigma.ext (congrArg Prod.fst huniq.symm) (heq_of_eq (congrArg Prod.snd huniq.symm))
    · intro y hy
      rw [dif_pos hy]
      exact (Classical.choose_spec (hreps.2 y hy)).1.2.2
    · intro _ _; rfl
  rw [hbij, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro y₀ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [zSq_mul_k_pow hm hM hD hcard hm_fix hk₁ hk₂ hk_fix t y₀]
  ring

/-- **`⟨k⟩`-Orbit-Reduced Mod-3 Second-Moment Equation**:
When `m % 3 = 2` and `(k : ZMod 3)^2 = 1` (automatic for any `k = p₀` dividing `m`),
`∑ y₀ ∈ Y_reps, zSq y₀ * ∑ t ∈ range (L y₀), (T(k^t y₀ + d) + T(k^t y₀ - d)) = 1 - (T(d) + T(-d))`
in `ZMod 3`. -/
@[category API, AMS 5 11]
theorem second_moment_k_orbit_mod_three {m k : ℕ} (hm : 1 ≤ m) (hm3 : m % 3 = 2)
    (hk3 : (k : ZMod 3) ^ 2 = 1)
    {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))} (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
    (hk₁ : Nat.Coprime k (v₁ m)) (hk₂ : Nat.Coprime k (v₂ m))
    (hk_fix : ∀ x y, (x, y) ∈ D → ((k : ZMod (v₁ m)) * x, (k : ZMod (v₂ m)) * y) ∈ D)
    {Y_reps : Finset (ZMod (v₂ m))} {L : ZMod (v₂ m) → ℕ}
    (hreps : IsGeneralOrbitReps k ((KSet (baerSubplane D)).erase 0) Y_reps L)
    {d : ZMod (v₂ m)} (hd : d ≠ 0) :
    let h3 : 3 ∣ v₁ m := (three_dvd_v₁_iff m hm).mpr hm3
    ∑ y₀ ∈ Y_reps,
      zSq hm h3 hD hcard hm_fix y₀ *
        (∑ t ∈ Finset.range (L y₀),
          ((fiberWeight (baerSubplane D) ((k : ZMod (v₂ m)) ^ t * y₀ + d) +
            fiberWeight (baerSubplane D) ((k : ZMod (v₂ m)) ^ t * y₀ - d) : ℕ) : ZMod 3)) =
      1 - ((fiberWeight (baerSubplane D) d + fiberWeight (baerSubplane D) (-d) : ℕ) : ZMod 3) := by
  have h3 : 3 ∣ v₁ m := (three_dvd_v₁_iff m hm).mpr hm3
  have hmod3 := second_moment_mod_three hm hm3 hD hcard hm_fix hd
  rw [← hmod3]
  have hbij : ∑ y ∈ (KSet (baerSubplane D)).erase 0,
        zSq hm h3 hD hcard hm_fix y *
          ((fiberWeight (baerSubplane D) (y + d) + fiberWeight (baerSubplane D) (y - d) : ℕ) : ZMod 3) =
      ∑ s ∈ Y_reps.sigma (fun y₀ => Finset.range (L y₀)),
        zSq hm h3 hD hcard hm_fix ((k : ZMod (v₂ m)) ^ s.2 * s.1) *
          ((fiberWeight (baerSubplane D) ((k : ZMod (v₂ m)) ^ s.2 * s.1 + d) +
            fiberWeight (baerSubplane D) ((k : ZMod (v₂ m)) ^ s.2 * s.1 - d) : ℕ) : ZMod 3) := by
    symm
    apply Finset.sum_nbij' (fun s => (k : ZMod (v₂ m)) ^ s.2 * s.1)
      (fun y => if hy : y ∈ (KSet (baerSubplane D)).erase 0 then
        let p := Classical.choose (hreps.2 y hy)
        ⟨p.1, p.2⟩ else ⟨0, 0⟩)
    · intro s hs
      rcases mem_sigma.mp hs with ⟨hy₀, ht⟩
      exact hreps.1 s.1 hy₀ s.2 (mem_range.mp ht)
    · intro y hy
      rw [dif_pos hy]
      have hspec := (Classical.choose_spec (hreps.2 y hy)).1
      exact mem_sigma.mpr ⟨hspec.1, mem_range.mpr hspec.2.1⟩
    · intro s hs
      rcases mem_sigma.mp hs with ⟨hy₀, ht⟩
      have hmem := hreps.1 s.1 hy₀ s.2 (mem_range.mp ht)
      rw [dif_pos hmem]
      have huniq := (Classical.choose_spec (hreps.2 _ hmem)).2 (s.1, s.2)
        ⟨hy₀, mem_range.mp ht, rfl⟩
      cases s
      exact Sigma.ext (congrArg Prod.fst huniq.symm) (heq_of_eq (congrArg Prod.snd huniq.symm))
    · intro y hy
      rw [dif_pos hy]
      exact (Classical.choose_spec (hreps.2 y hy)).1.2.2
    · intro _ _; rfl
  rw [hbij, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro y₀ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [zSq_mul_k_pow hm h3 hD hcard hm_fix hk₁ hk₂ hk_fix t y₀, hk3, one_pow, one_mul]

/-! ### 7.2 Unconditional Baer-Subplane Avoidance & Even-Power Square-Matrix Collapse -/

/-- For any square order `m = s²`, the Baer modulus `v₂(s²) = s⁴ + s² + 1` equals `V(s)`. -/
@[category API, AMS 5 11]
lemma v₂_sq_eq_V (s : ℕ) : v₂ (s ^ 2) = V s := by
  unfold v₂ V; ring

/-- **Unconditional Baer-Subplane Avoidance for Square Orders**:
Let `s ≥ 1` and let `D₀ ⊆ ZMod (v₂ (s²))` be ANY `s`-fixed cyclic planar difference set of order
`s²` (not even assumed to be a Singer difference set). Let `H = {h ∈ ZMod (v₂ (s²)) | s³ * h = h}`
be the Baer-subplane subgroup of order `v₂(s)`. Then `H ∩ K(D₀) = ∅`: every `h ∈ H` satisfies
`2 * h ∈ D₀ + D₀`, hence `h ∉ KSet D₀`. -/
@[category API, AMS 5 11]
theorem baerSubplane_disjoint_KSet_of_sq {s : ℕ} (hs : 1 ≤ s)
    {D₀ : Finset (ZMod (v₂ (s ^ 2)))}
    (hD₀ : Scratch329.IsZModPDS D₀) (hcard : D₀.card = s ^ 2 + 1)
    (hs_fix : ∀ y ∈ D₀, (s : ZMod (v₂ (s ^ 2))) * y ∈ D₀)
    {h : ZMod (v₂ (s ^ 2))} (hh : (s : ZMod (v₂ (s ^ 2))) ^ 3 * h = h) :
    h ∉ KSet D₀ := by
  let eCongr : ZMod (v₂ (s ^ 2)) ≃+* ZMod (V s) := ZMod.ringEquivCongr (v₂_sq_eq_V s)
  let e : ZMod (v₂ (s ^ 2)) ≃+* ZMod (v₁ s) × ZMod (v₂ s) := eCongr.trans (crtEquiv s hs)
  let B : Finset (ZMod (V s)) := D₀.image eCongr
  let D : Finset (ZMod (v₁ s) × ZMod (v₂ s)) := D₀.image e
  have hD_eq : D = B.image (crtEquiv s hs) := by
    simp only [D, B, e, Finset.image_image]; rfl
  have hB_pds : Scratch329.IsZModPDS B := by
    intro d hd
    have hd' : eCongr.symm d ≠ 0 := fun h0 => hd (by simpa using congrArg eCongr h0)
    obtain ⟨⟨a, b⟩, ⟨ha, hb, hab, hsub⟩, huniq⟩ := hD₀ (eCongr.symm d) hd'
    refine ⟨(eCongr a, eCongr b),
      ⟨mem_image_of_mem _ ha, mem_image_of_mem _ hb,
        fun heq => hab (eCongr.injective heq), by rw [← map_sub, hsub, eCongr.apply_symm_apply]⟩, ?_⟩
    rintro ⟨a', b'⟩ ⟨ha', hb', hab', hsub'⟩
    obtain ⟨a₀, ha₀, rfl⟩ := mem_image.mp ha'
    obtain ⟨b₀, hb₀, rfl⟩ := mem_image.mp hb'
    have h0 := huniq (a₀, b₀) ⟨ha₀, hb₀, fun heq => hab' (congrArg eCongr heq),
      eCongr.injective (by rw [map_sub, hsub', eCongr.apply_symm_apply])⟩
    exact Prod.ext (congrArg (fun p => eCongr p.1) h0) (congrArg (fun p => eCongr p.2) h0)
  have hD_pds : IsProdPDS D := by
    rw [hD_eq]
    exact (isZModPDS_iff_crt_isProdPDS hs B).mp hB_pds
  have hD_card : D.card = s ^ 2 + 1 := by
    rw [Finset.card_image_of_injective _ e.injective, hcard]
  have hs_fix_D : ∀ x y, (x, y) ∈ D →
      ((s : ZMod (v₁ s)) * x, (s : ZMod (v₂ s)) * y) ∈ D := by
    intro x y hxy
    obtain ⟨z, hz, hz_eq⟩ := mem_image.mp hxy
    have hmul : e ((s : ZMod (v₂ (s ^ 2))) * z) =
        ((s : ZMod (v₁ s)) * x, (s : ZMod (v₂ s)) * y) := by
      rw [map_mul, map_natCast, hz_eq]; rfl
    rw [← hmul]
    exact mem_image_of_mem _ (hs_fix z hz)
  -- Show (e h).1 = 0 using s^3 = -1 in ZMod (v₁ s) and odd v₁ s
  have heh_mul : e ((s : ZMod (v₂ (s ^ 2))) ^ 3 * h) = e h := congrArg e hh
  have heh1 : (e h).1 = 0 := by
    have hfst : (RingHom.fst (ZMod (v₁ s)) (ZMod (v₂ s))) (e ((s : ZMod (v₂ (s ^ 2))) ^ 3 * h)) =
        (e h).1 := congrArg Prod.fst heh_mul
    simp only [map_mul, map_pow, map_natCast, RingHom.coe_fst] at hfst
    rw [m_cube_mod_v₁ s hs] at hfst
    exact eq_zero_of_two_mul_eq_zero (odd_v₁ s) (by linear_combination -hfst)
  -- Case split on whether (e h).2 ∈ KSet (baerSubplane D)
  intro hhK
  by_cases huK : (e h).2 ∈ KSet (baerSubplane D)
  · obtain ⟨x, hx0, hfx⟩ := bruck_result10_surj hs hD_pds hD_card hs_fix_D (e h).2 huK
    have hmem1 : (x, (e h).2) ∈ D := by
      rw [← hfx]; exact graphFun_mem hs hD_pds hD_card hs_fix_D hx0
    have hmem2 : (-x, (e h).2) ∈ D := by
      have hneg := bruck_result8_neg hs hD_pds hD_card hs_fix_D hx0
      rw [← hfx, ← hneg]
      exact graphFun_mem hs hD_pds hD_card hs_fix_D (neg_ne_zero.mpr hx0)
    obtain ⟨a, ha, ha_eq⟩ := mem_image.mp hmem1
    obtain ⟨b, hb, hb_eq⟩ := mem_image.mp hmem2
    apply (mem_KSet.mp hhK) a ha b hb
    apply e.injective
    rw [show (2 : ZMod (v₂ (s ^ 2))) * h = h + h by ring, map_add, map_add, ha_eq, hb_eq]
    apply Prod.ext
    · simp only [Prod.fst_add, heh1, add_zero, add_neg_cancel]
    · simp only [Prod.snd_add]
  · rw [mem_KSet] at huK
    push Not at huK
    obtain ⟨a₀, ha₀, b₀, hb₀, h2u⟩ := huK
    obtain ⟨a, ha, ha_eq⟩ := mem_image.mp (mem_baerSubplane.mp ha₀)
    obtain ⟨b, hb, hb_eq⟩ := mem_image.mp (mem_baerSubplane.mp hb₀)
    apply (mem_KSet.mp hhK) a ha b hb
    apply e.injective
    rw [show (2 : ZMod (v₂ (s ^ 2))) * h = h + h by ring, map_add, map_add, ha_eq, hb_eq]
    apply Prod.ext
    · simp only [Prod.fst_add, heh1, add_zero]
    · simp only [Prod.snd_add]; linear_combination h2u

/-- **Even-Power Square-Matrix Collapse (Identical Zero-Row Theorem)**:
For every even prime power `m = p₀^(2*k)` (`p₀ ≥ 1`, `k ≥ 1`), every divisor `M ∣ v₁ m`, every
`p₀`-fixed set `D₀ ⊆ ZMod (v₂ m)`, every `y₀ : ZMod (v₂ m)`, and every row index `d : ZMod (v₂ m)`
satisfying `p₀^(3*k) * d = d ∨ p₀^(3*k) * d = -d`, the `⟨p₀⟩`-orbit row coefficient of length `6*k`
in the Singer eigenspace `λ = p₀²` vanishes **identically** in `ZMod M`:
`∑ t ∈ range (6*k), (p₀²)^t * (T(p₀^t * y₀ + d) + T(p₀^t * y₀ - d)) = 0`. -/
@[category API, AMS 5 11]
theorem even_power_half_step_row_vanish {p₀ k M : ℕ} (hp₀ : 1 ≤ p₀)
    (hM : M ∣ v₁ (p₀ ^ (2 * k)))
    {D₀ : Finset (ZMod (v₂ (p₀ ^ (2 * k))))}
    (hp₀_cop : Nat.Coprime p₀ (v₂ (p₀ ^ (2 * k))))
    (hD₀p : ∀ z ∈ D₀, (p₀ : ZMod (v₂ (p₀ ^ (2 * k)))) * z ∈ D₀)
    {d : ZMod (v₂ (p₀ ^ (2 * k)))}
    (hd : (p₀ : ZMod (v₂ (p₀ ^ (2 * k)))) ^ (3 * k) * d = d ∨
          (p₀ : ZMod (v₂ (p₀ ^ (2 * k)))) ^ (3 * k) * d = -d)
    (y₀ : ZMod (v₂ (p₀ ^ (2 * k)))) :
    ∑ t ∈ Finset.range (6 * k),
      ((p₀ : ZMod M) ^ 2) ^ t *
        ((fiberWeight D₀ ((p₀ : ZMod (v₂ (p₀ ^ (2 * k)))) ^ t * y₀ + d) +
          fiberWeight D₀ ((p₀ : ZMod (v₂ (p₀ ^ (2 * k)))) ^ t * y₀ - d) : ℕ) : ZMod M) = 0 := by
  have hm : 1 ≤ p₀ ^ (2 * k) := Nat.one_le_pow _ _ hp₀
  have hlam_half : ((p₀ : ZMod M) ^ 2) ^ (3 * k) = -1 := by
    have hpow : ((p₀ : ZMod M) ^ 2) ^ (3 * k) = ((p₀ ^ (2 * k) : ℕ) : ZMod M) ^ 3 := by
      rw [Nat.cast_pow, ← pow_mul, ← pow_mul]
      congr 1; ring
    rw [hpow]
    have hc := congrArg (ZMod.castHom hM (ZMod M)) (m_cube_mod_v₁ (p₀ ^ (2 * k)) hm)
    simpa only [map_pow, map_natCast, map_neg, map_one] using hc
  have h6k : 6 * k = 3 * k + 3 * k := by omega
  rw [h6k, Finset.sum_range_add]
  have hshift : ∀ t : ℕ,
      ((p₀ : ZMod M) ^ 2) ^ (3 * k + t) *
        ((fiberWeight D₀ ((p₀ : ZMod (v₂ (p₀ ^ (2 * k)))) ^ (3 * k + t) * y₀ + d) +
          fiberWeight D₀ ((p₀ : ZMod (v₂ (p₀ ^ (2 * k)))) ^ (3 * k + t) * y₀ - d) : ℕ) : ZMod M) =
      -(((p₀ : ZMod M) ^ 2) ^ t *
        ((fiberWeight D₀ ((p₀ : ZMod (v₂ (p₀ ^ (2 * k)))) ^ t * y₀ + d) +
          fiberWeight D₀ ((p₀ : ZMod (v₂ (p₀ ^ (2 * k)))) ^ t * y₀ - d) : ℕ) : ZMod M)) := by
    intro t
    have hcoeff : ((p₀ : ZMod M) ^ 2) ^ (3 * k + t) = -(((p₀ : ZMod M) ^ 2) ^ t) := by
      rw [pow_add, hlam_half]; ring
    have hwt : fiberWeight D₀ ((p₀ : ZMod (v₂ (p₀ ^ (2 * k)))) ^ (3 * k + t) * y₀ + d) +
        fiberWeight D₀ ((p₀ : ZMod (v₂ (p₀ ^ (2 * k)))) ^ (3 * k + t) * y₀ - d) =
        fiberWeight D₀ ((p₀ : ZMod (v₂ (p₀ ^ (2 * k)))) ^ t * y₀ + d) +
        fiberWeight D₀ ((p₀ : ZMod (v₂ (p₀ ^ (2 * k)))) ^ t * y₀ - d) := by
      rcases hd with hd_pos | hd_neg
      · have ha : (p₀ : ZMod (v₂ (p₀ ^ (2 * k)))) ^ (3 * k + t) * y₀ + d =
            (p₀ : ZMod (v₂ (p₀ ^ (2 * k)))) ^ (3 * k) *
              ((p₀ : ZMod (v₂ (p₀ ^ (2 * k)))) ^ t * y₀ + d) := by
          rw [mul_add, hd_pos, pow_add]; ring
        have hb : (p₀ : ZMod (v₂ (p₀ ^ (2 * k)))) ^ (3 * k + t) * y₀ - d =
            (p₀ : ZMod (v₂ (p₀ ^ (2 * k)))) ^ (3 * k) *
              ((p₀ : ZMod (v₂ (p₀ ^ (2 * k)))) ^ t * y₀ - d) := by
          rw [mul_sub, hd_pos, pow_add]; ring
        rw [ha, hb, fiberWeight_mul_k_pow hp₀_cop hD₀p, fiberWeight_mul_k_pow hp₀_cop hD₀p]
      · have ha : (p₀ : ZMod (v₂ (p₀ ^ (2 * k)))) ^ (3 * k + t) * y₀ + d =
            (p₀ : ZMod (v₂ (p₀ ^ (2 * k)))) ^ (3 * k) *
              ((p₀ : ZMod (v₂ (p₀ ^ (2 * k)))) ^ t * y₀ - d) := by
          rw [mul_sub, hd_neg, sub_neg_eq_add, pow_add]; ring
        have hb : (p₀ : ZMod (v₂ (p₀ ^ (2 * k)))) ^ (3 * k + t) * y₀ - d =
            (p₀ : ZMod (v₂ (p₀ ^ (2 * k)))) ^ (3 * k) *
              ((p₀ : ZMod (v₂ (p₀ ^ (2 * k)))) ^ t * y₀ + d) := by
          rw [mul_add, hd_neg, ← sub_eq_add_neg, pow_add]; ring
        rw [ha, hb, fiberWeight_mul_k_pow hp₀_cop hD₀p, fiberWeight_mul_k_pow hp₀_cop hD₀p, add_comm]
    rw [hcoeff, hwt]; ring
  have hsum2 : ∑ t ∈ Finset.range (3 * k),
      ((p₀ : ZMod M) ^ 2) ^ (3 * k + t) *
        ((fiberWeight D₀ ((p₀ : ZMod (v₂ (p₀ ^ (2 * k)))) ^ (3 * k + t) * y₀ + d) +
          fiberWeight D₀ ((p₀ : ZMod (v₂ (p₀ ^ (2 * k)))) ^ (3 * k + t) * y₀ - d) : ℕ) : ZMod M) =
      -(∑ t ∈ Finset.range (3 * k),
        ((p₀ : ZMod M) ^ 2) ^ t *
          ((fiberWeight D₀ ((p₀ : ZMod (v₂ (p₀ ^ (2 * k)))) ^ t * y₀ + d) +
            fiberWeight D₀ ((p₀ : ZMod (v₂ (p₀ ^ (2 * k)))) ^ t * y₀ - d) : ℕ) : ZMod M)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun t _ => hshift t)
  rw [hsum2, add_neg_cancel]

/-! ### 7.3 Prime-`v₁` Zero-Backtracking Uniqueness Theorem (Lemma 2, Case `ω(v₁) = 1`) -/

/-- **Prime-`v₁` Rigidity**: Whenever `v₁(m) = m² - m + 1` is prime, any two `m`-fixed product
PDSs `D₁, D₂` of order `m²` with the same Baer subplane and the same squared coordinates
`zSq` on `K(D₀)` are **identically equal** (`D₂ = D₁`), with zero backtracking required. -/
@[category API, AMS 5 11]
theorem prime_v₁_unique_of_eq_zSq {m : ℕ} (hm : 1 ≤ m) (hprime : (v₁ m).Prime)
    {D₁ D₂ : Finset (ZMod (v₁ m) × ZMod (v₂ m))}
    (hD₁ : IsProdPDS D₁) (hcard₁ : D₁.card = m ^ 2 + 1)
    (hm₁ : ∀ x y, (x, y) ∈ D₁ → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D₁)
    (hD₂ : IsProdPDS D₂) (hcard₂ : D₂.card = m ^ 2 + 1)
    (hm₂ : ∀ x y, (x, y) ∈ D₂ → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D₂)
    (hBaer : baerSubplane D₂ = baerSubplane D₁)
    (hz : ∀ y ∈ KSet (baerSubplane D₁),
      zSq hm (dvd_refl (v₁ m)) hD₂ hcard₂ hm₂ y = zSq hm (dvd_refl (v₁ m)) hD₁ hcard₁ hm₁ y) :
    D₂ = D₁ := by
  have : Fact (v₁ m).Prime := ⟨hprime⟩
  have hfg : ∀ x : ZMod (v₁ m), x ≠ 0 →
      graphFun hm hD₂ hcard₂ hm₂ x = graphFun hm hD₁ hcard₁ hm₁ x := by
    intro x hx
    set y := graphFun hm hD₁ hcard₁ hm₁ x
    have hyK₁ : y ∈ KSet (baerSubplane D₁) := graphFun_mem_KSet hm hD₁ hcard₁ hm₁ hx
    have hyK₂ : y ∈ KSet (baerSubplane D₂) := hBaer ▸ hyK₁
    obtain ⟨x₂, hx₂, hfx₂⟩ := bruck_result10_surj hm hD₂ hcard₂ hm₂ y hyK₂
    have hsq : x₂ ^ 2 = x ^ 2 := by
      have h1 : zSq hm (dvd_refl (v₁ m)) hD₂ hcard₂ hm₂ y = x₂ ^ 2 := by
        rw [← hfx₂, zSq_graphFun hm (dvd_refl (v₁ m)) hD₂ hcard₂ hm₂ hx₂]; simp
      have h2 : zSq hm (dvd_refl (v₁ m)) hD₁ hcard₁ hm₁ y = x ^ 2 := by
        rw [show y = graphFun hm hD₁ hcard₁ hm₁ x from rfl,
          zSq_graphFun hm (dvd_refl (v₁ m)) hD₁ hcard₁ hm₁ hx]; simp
      exact h1.symm.trans ((hz y hyK₁).trans h2)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
    · exact hfx₂
    · rw [bruck_result8_neg hm hD₂ hcard₂ hm₂ hx] at hfx₂
      exact hfx₂
  rw [eq_mkBruckSet hm hD₂ hcard₂ hm₂, eq_mkBruckSet hm hD₁ hcard₁ hm₁, hBaer]
  unfold mkBruckSet
  congr 1
  apply Finset.ext; intro p
  simp only [mem_image, mem_erase, mem_univ, and_true]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, by rw [hfg x hx]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, by rw [hfg x hx]⟩

/-- **Prime-`v₁` Classification Criterion (Zero Backtracking)**:
When `m ≥ 3` and `v₁(m)` is prime, if the second-moment solution space mod `v₁(m)` is spanned by a
single normalized vector `v` (with `v y₀ = 1`), then ANY two `m`-fixed product PDSs `D₁, D₂` with
the same Baer subplane `D₀` (e.g. `D₁ = D_Singer` and arbitrary `D₂`) are equivalent by an explicit
first-coordinate dilation `u ∈ (ZMod (v₁ m))ˣ`: `dilateFst u D₂ = D₁`. -/
@[category API, AMS 5 11]
theorem prime_v₁_equiv_of_rank_one {m : ℕ} (hm3 : 3 ≤ m) (hprime : (v₁ m).Prime)
    {D₁ D₂ : Finset (ZMod (v₁ m) × ZMod (v₂ m))}
    (hD₁ : IsProdPDS D₁) (hcard₁ : D₁.card = m ^ 2 + 1)
    (hm₁ : ∀ x y, (x, y) ∈ D₁ → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D₁)
    (hD₂ : IsProdPDS D₂) (hcard₂ : D₂.card = m ^ 2 + 1)
    (hm₂ : ∀ x y, (x, y) ∈ D₂ → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D₂)
    (hBaer : baerSubplane D₂ = baerSubplane D₁)
    (v : ZMod (v₂ m) → ZMod (v₁ m)) (y₀ : ZMod (v₂ m))
    (hy₀ : y₀ ∈ (KSet (baerSubplane D₁)).erase 0) (hv_norm : v y₀ = 1)
    (lam₁ lam₂ : ZMod (v₁ m))
    (hspan₁ : ∀ y ∈ (KSet (baerSubplane D₁)).erase 0,
      zSq (by omega : 1 ≤ m) (dvd_refl (v₁ m)) hD₁ hcard₁ hm₁ y = lam₁ * v y)
    (hspan₂ : ∀ y ∈ (KSet (baerSubplane D₁)).erase 0,
      zSq (by omega : 1 ≤ m) (dvd_refl (v₁ m)) hD₂ hcard₂ hm₂ y = lam₂ * v y) :
    ∃ u : (ZMod (v₁ m))ˣ, dilateFst u D₂ = D₁ := by
  have hm : 1 ≤ m := by omega
  have hv₁_gt3 : 3 < v₁ m := by
    unfold v₁
    have hsq : m ^ 2 = m * m := sq m
    have h3m : 3 * m ≤ m * m := Nat.mul_le_mul_right m hm3
    omega
  have hv₁_ne3 : v₁ m ≠ 3 := by omega
  have hnot_div3 : ¬ (3 ∣ v₁ m) := fun h => hv₁_ne3 ((hprime.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
  have hm_mod3_ne2 : m % 3 ≠ 2 := fun h => hnot_div3 ((three_dvd_v₁_iff m hm).mpr h)
  -- Show 0 ∉ KSet (baerSubplane D₁) because m % 3 ≠ 2
  have h0_notK : (0 : ZMod (v₂ m)) ∉ KSet (baerSubplane D₁) := by
    intro h0K
    obtain ⟨x, hx0, hfx⟩ := bruck_result10_surj hm hD₁ hcard₁ hm₁ 0 h0K
    have hmx0 : (m : ZMod (v₁ m)) * x ≠ 0 := fun h0 =>
      hx0 (SidonSize4.mul_left_injective_zmod (coprime_m_v₁ m hm) (by simpa using h0))
    have hmx_eq : graphFun hm hD₁ hcard₁ hm₁ ((m : ZMod (v₁ m)) * x) =
        graphFun hm hD₁ hcard₁ hm₁ x := by
      rw [bruck_result8_mul_m hm hD₁ hcard₁ hm₁ hx0, hfx, mul_zero]
    rcases (bruck_result10_two_to_one hm hD₁ hcard₁ hm₁ hx0 hmx0).mp hmx_eq.symm with h | h
    · exact domain_mul_m_ne_self hm hx0 h
    · exact hm_mod3_ne2 ((domain_mul_m_eq_neg_iff hm hx0).mp h).1
  -- Extract units u₁, u₂ scaling D₁, D₂ so both have zSq = v on KSet (baerSubplane D₁)
  have hex_u : ∀ (D : Finset (ZMod (v₁ m) × ZMod (v₂ m)))
      (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
      (hm_fix : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
      (hB : baerSubplane D = baerSubplane D₁) (lam : ZMod (v₁ m))
      (hsp : ∀ y ∈ (KSet (baerSubplane D₁)).erase 0,
        zSq hm (dvd_refl (v₁ m)) hD hcard hm_fix y = lam * v y),
      ∃ u : (ZMod (v₁ m))ˣ, ∀ y ∈ KSet (baerSubplane D₁),
        zSq hm (dvd_refl (v₁ m)) (dilateFst_isProdPDS u hD) (by rw [dilateFst_card, hcard])
          (dilateFst_mul_fixed u hm_fix) y = v y := by
    intro D hD hcard hm_fix hB lam hsp
    obtain ⟨hf1_mem, hf1_sq⟩ := exists_unit_zSq hm3 (dvd_refl (v₁ m)) hD hcard hm_fix
    rw [hB] at hf1_mem
    have hlam_unit : IsUnit lam := by
      have h1 := hsp _ hf1_mem
      rw [hf1_sq] at h1
      exact isUnit_of_mul_isUnit_left (by rw [← h1]; exact isUnit_one)
    have hy₀K : y₀ ∈ KSet (baerSubplane D) := hB.symm ▸ (mem_erase.mp hy₀).2
    obtain ⟨x₀, hx₀, hfx₀⟩ := bruck_result10_surj hm hD hcard hm_fix y₀ hy₀K
    have hlam_sq : x₀ ^ 2 = lam := by
      have h1 := hsp y₀ hy₀
      rw [hv_norm, mul_one, ← hfx₀, zSq_graphFun hm (dvd_refl (v₁ m)) hD hcard hm_fix hx₀] at h1
      simpa using h1
    have hx₀_unit : IsUnit x₀ := by
      rw [sq] at hlam_sq
      exact isUnit_of_mul_isUnit_left (hlam_sq.symm ▸ hlam_unit)
    let a : (ZMod (v₁ m))ˣ := hx₀_unit.unit
    refine ⟨a⁻¹, fun y hyK => ?_⟩
    have hy_erase : y ∈ (KSet (baerSubplane D₁)).erase 0 :=
      mem_erase.mpr ⟨fun h0 => h0_notK (h0 ▸ hyK), hyK⟩
    rw [dilateFst_zSq hm (dvd_refl (v₁ m)) a⁻¹ hD hcard hm_fix y, hsp y hy_erase]
    simp only [ZMod.castHom_self, RingHom.id_apply]
    rw [← hlam_sq, ← mul_assoc]
    have hinv : ((a⁻¹ : (ZMod (v₁ m))ˣ) : ZMod (v₁ m)) ^ 2 * (x₀ ^ 2) = 1 := by
      calc ((a⁻¹ : (ZMod (v₁ m))ˣ) : ZMod (v₁ m)) ^ 2 * (x₀ ^ 2)
          = (((a⁻¹ : (ZMod (v₁ m))ˣ) : ZMod (v₁ m)) * (a : ZMod (v₁ m))) ^ 2 := by
            simp only [a, IsUnit.unit_spec]; ring
        _ = 1 ^ 2 := by rw [Units.inv_mul]
        _ = 1 := one_pow 2
    rw [hinv, one_mul]
  obtain ⟨u₁, hu₁⟩ := hex_u D₁ hD₁ hcard₁ hm₁ rfl lam₁ hspan₁
  obtain ⟨u₂, hu₂⟩ := hex_u D₂ hD₂ hcard₂ hm₂ hBaer lam₂ hspan₂
  have heq_dil : dilateFst u₂ D₂ = dilateFst u₁ D₁ := by
    apply prime_v₁_unique_of_eq_zSq hm hprime
      (dilateFst_isProdPDS u₁ hD₁) (by rw [dilateFst_card, hcard₁]) (dilateFst_mul_fixed u₁ hm₁)
      (dilateFst_isProdPDS u₂ hD₂) (by rw [dilateFst_card, hcard₂]) (dilateFst_mul_fixed u₂ hm₂)
    · rw [dilateFst_baerSubplane, dilateFst_baerSubplane, hBaer]
    · intro y hy
      rw [dilateFst_baerSubplane] at hy
      rw [hu₂ y hy, hu₁ y hy]
  refine ⟨u₁⁻¹ * u₂, ?_⟩
  have hcomp : dilateFst (u₁⁻¹ * u₂) D₂ = dilateFst u₁⁻¹ (dilateFst u₂ D₂) := by
    apply Finset.ext; intro p
    simp only [dilateFst, mem_image, Units.val_mul, mul_assoc]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨((u₂ : ZMod (v₁ m)) * q.1, q.2), ⟨q, hq, rfl⟩, by simp⟩
    · rintro ⟨r, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨q, hq, by simp⟩
  rw [hcomp, heq_dil]
  apply Finset.ext; intro p
  simp only [dilateFst, mem_image]
  constructor
  · rintro ⟨r, ⟨q, hq, rfl⟩, rfl⟩
    have hmul : ((u₁⁻¹ : (ZMod (v₁ m))ˣ) : ZMod (v₁ m)) * ((u₁ : ZMod (v₁ m)) * q.1) = q.1 := by
      rw [← mul_assoc, Units.inv_mul, one_mul]
    simpa [hmul] using hq
  · intro hp
    refine ⟨((u₁ : ZMod (v₁ m)) * p.1, p.2), ⟨p, hp, rfl⟩, ?_⟩
    have hmul : ((u₁⁻¹ : (ZMod (v₁ m))ˣ) : ZMod (v₁ m)) * ((u₁ : ZMod (v₁ m)) * p.1) = p.1 := by
      rw [← mul_assoc, Units.inv_mul, one_mul]
    exact Prod.ext hmul rfl

end SquareOrderPlanes
