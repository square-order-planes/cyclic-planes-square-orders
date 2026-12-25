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
# Unconditional Sign Rigidity for Square-Order Cyclic Projective Planes (Lemma 2)

This module proves **unconditional sign rigidity** (eliminating exhaustive backtracking once the
squared coordinates `z(y) = x(y)² mod v₁(m)` are pinned down by the second-moment linear system)
for square-order cyclic planar difference sets via a Galois–Fourier and cyclotomic-integrality
argument:

1. **Additive Characters and PDS Modulus Identity**: For any `IsProdPDS D` of order `m²` in
   `ZMod (v₁ m) × ZMod (v₂ m)` and any nontrivial character `(c₁, c₂) ≠ (0, 0)`,
   `|widehat{D}(c₁, c₂)|² = m²`.
2. **Cyclotomic Non-Vanishing (`prodCharSum_add_sub_ne_zero`)**: Whenever an odd prime `p₂ ∣ v₁ m`
   is coprime to `m`, `widehat{D₁}(c₁ + c₂, d) + widehat{D₁}(c₁ - c₂, d) ≠ 0` whenever `c₁ ≠ 0`
   and `c₂` has order dividing `p₂` (otherwise `4 m²` would be divisible by `1 - ζ_{p₂}` in the
   ring of algebraic integers, forcing `p₂ ∣ 4 m²`, a contradiction).
3. **Cyclotomic Galois Equivariance (`prodCharSum_eq_of_coprime`)**: Via
   `Polynomial.cyclotomic_eq_minpoly`, any character-sum equality `widehat{D₂}(c₁, c₂) = widehat{D₁}(c₁, c₂)`
   is preserved under scaling `(c₁, c₂) ↦ (k * c₁, k * c₂)` for every `k` coprime to `v₁ m * v₂ m`.
4. **Two-Prime Squarefree Sign Rigidity (`two_prime_v₁_sign_rigidity`)**: Whenever
   `v₁(m) = p₁ * p₂` is a product of two distinct odd primes (for **arbitrary** `v₂(m)`, prime or
   composite — covering all seven next-layer orders `m ∈ {49, 64, 121, 125, 128}` together with
   prime `v₁` at `m ∈ {81, 169}`, as well as `m = 256` and 12 of the 16 orders `5 ≤ m ≤ 37`),
   any two `m`-fixed product PDSs `D₁, D₂` with the same Baer subplane and the same squared
   coordinates `zSq` on `K(D₀)` satisfy `dilateFst u D₁ = D₂` for a global sign unit
   `u ∈ (ZMod (v₁ m))ˣ` with `u² = 1`.
-/

@[expose] public section

namespace SquareOrderPlanes

open Finset

/-! ## Section 1: Additive Characters on `ZMod n` and PDS Character-Sum Identity -/

/-- Canonical primitive `n`-th root of unity `ζ_n = exp(2πi / n)` in `ℂ`. -/
noncomputable def primRootC (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))

/-- Additive character `x ↦ ζ_n ^ (c.val * x.val)` on `ZMod n`. -/
noncomputable def zmodChar (n : ℕ) (c x : ZMod n) : ℂ :=
  (primRootC n) ^ (c.val * x.val)

@[category API, AMS 5 11]
lemma isPrimitiveRoot_primRootC {n : ℕ} (hn : n ≠ 0) : IsPrimitiveRoot (primRootC n) n :=
  Complex.isPrimitiveRoot_exp n hn

@[category API, AMS 5 11]
lemma primRootC_pow_mod {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    (primRootC n) ^ k = (primRootC n) ^ (k % n) := by
  have h1 : (primRootC n) ^ n = 1 := (isPrimitiveRoot_primRootC hn).pow_eq_one
  conv_lhs => rw [← Nat.div_add_mod k n]
  rw [pow_add, pow_mul, h1, one_pow, one_mul]

@[category API, AMS 5 11]
lemma primRootC_pow_eq_of_modEq {n a b : ℕ} (hn : n ≠ 0) (h : a ≡ b [MOD n]) :
    (primRootC n) ^ a = (primRootC n) ^ b := by
  rw [primRootC_pow_mod hn a, primRootC_pow_mod hn b, h]

@[category API, AMS 5 11]
lemma zmodChar_zero_right {n : ℕ} (c : ZMod n) : zmodChar n c 0 = 1 := by
  unfold zmodChar; simp

@[category API, AMS 5 11]
lemma zmodChar_zero_left {n : ℕ} (x : ZMod n) : zmodChar n 0 x = 1 := by
  unfold zmodChar; simp

@[category API, AMS 5 11]
lemma zmodChar_add_right {n : ℕ} (hn : n ≠ 0) (c x y : ZMod n) :
    zmodChar n c (x + y) = zmodChar n c x * zmodChar n c y := by
  have : NeZero n := ⟨hn⟩
  unfold zmodChar
  rw [← pow_add, ← mul_add]
  apply primRootC_pow_eq_of_modEq hn
  have hxy : (x + y).val ≡ x.val + y.val [MOD n] := by
    rw [Nat.ModEq, ZMod.val_add]
    exact Nat.mod_mod _ _
  exact Nat.ModEq.mul_left c.val hxy

@[category API, AMS 5 11]
lemma zmodChar_add_left {n : ℕ} (hn : n ≠ 0) (c₁ c₂ x : ZMod n) :
    zmodChar n (c₁ + c₂) x = zmodChar n c₁ x * zmodChar n c₂ x := by
  have : NeZero n := ⟨hn⟩
  unfold zmodChar
  rw [← pow_add, ← add_mul]
  apply primRootC_pow_eq_of_modEq hn
  have hc : (c₁ + c₂).val ≡ c₁.val + c₂.val [MOD n] := by
    rw [Nat.ModEq, ZMod.val_add]
    exact Nat.mod_mod _ _
  exact Nat.ModEq.mul_right x.val hc

@[category API, AMS 5 11]
lemma zmodChar_mul_comm {n : ℕ} (hn : n ≠ 0) (a c x : ZMod n) :
    zmodChar n (a * c) x = zmodChar n c (a * x) := by
  have : NeZero n := ⟨hn⟩
  unfold zmodChar
  apply primRootC_pow_eq_of_modEq hn
  have h1 : (a * c).val ≡ a.val * c.val [MOD n] := by
    rw [Nat.ModEq, ZMod.val_mul]; exact Nat.mod_mod _ _
  have h2 : (a * x).val ≡ a.val * x.val [MOD n] := by
    rw [Nat.ModEq, ZMod.val_mul]; exact Nat.mod_mod _ _
  calc (a * c).val * x.val ≡ (a.val * c.val) * x.val [MOD n] := h1.mul_right x.val
    _ = c.val * (a.val * x.val) := by ring
    _ ≡ c.val * (a * x).val [MOD n] := (h2.symm).mul_left c.val

@[category API, AMS 5 11]
lemma star_primRootC (n : ℕ) : star (primRootC n) = (primRootC n)⁻¹ := by
  unfold primRootC
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
  ring

@[category API, AMS 5 11]
lemma star_zmodChar {n : ℕ} (hn : n ≠ 0) (c x : ZMod n) :
    star (zmodChar n c x) = zmodChar n c (-x) := by
  have hmul : zmodChar n c (-x) * zmodChar n c x = 1 := by
    rw [← zmodChar_add_right hn, neg_add_cancel, zmodChar_zero_right]
  have hstar : star (zmodChar n c x) * zmodChar n c x = 1 := by
    have hne0 : primRootC n ≠ 0 := Complex.exp_ne_zero _
    unfold zmodChar
    rw [star_pow, star_primRootC, ← mul_pow, inv_mul_cancel₀ hne0, one_pow]
  have hne : zmodChar n c x ≠ 0 := by
    unfold zmodChar; exact pow_ne_zero _ (Complex.exp_ne_zero _)
  exact mul_right_cancel₀ hne (hstar.trans hmul.symm)

@[category API, AMS 5 11]
lemma zmodChar_neg_left {n : ℕ} (hn : n ≠ 0) (c x : ZMod n) :
    zmodChar n (-c) x = zmodChar n c (-x) := by
  have h1 : zmodChar n (-c) x * zmodChar n c x = 1 := by
    rw [← zmodChar_add_left hn, neg_add_cancel, zmodChar_zero_left]
  have h2 : zmodChar n c (-x) * zmodChar n c x = 1 := by
    rw [← zmodChar_add_right hn, neg_add_cancel, zmodChar_zero_right]
  have hne : zmodChar n c x ≠ 0 := by
    unfold zmodChar; exact pow_ne_zero _ (Complex.exp_ne_zero _)
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

@[category API, AMS 5 11]
lemma zmodChar_sub_right {n : ℕ} (hn : n ≠ 0) (c x y : ZMod n) :
    zmodChar n c (x - y) = zmodChar n c x * star (zmodChar n c y) := by
  rw [sub_eq_add_neg, zmodChar_add_right hn, star_zmodChar hn]

@[category API, AMS 5 11]
lemma zmodChar_one_injective {n : ℕ} (hn : n ≠ 0) :
    Function.Injective (zmodChar n (1 : ZMod n)) := by
  have : NeZero n := ⟨hn⟩
  intro x y hxy
  by_cases hn1 : n = 1
  · subst hn1; exact Subsingleton.elim x y
  have h1val : (1 : ZMod n).val = 1 := ZMod.val_one'' hn1
  have hpow : (primRootC n) ^ x.val = (primRootC n) ^ y.val := by
    simpa only [zmodChar, h1val, one_mul] using hxy
  have hprim := isPrimitiveRoot_primRootC hn
  have hval : x.val = y.val :=
    hprim.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt x)))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt y))) hpow
  exact ZMod.val_injective n hval

@[category API, AMS 5 11]
lemma zmodChar_sum_eq_zero {n : ℕ} [NeZero n] {c : ZMod n} (hc : c ≠ 0) :
    ∑ x : ZMod n, zmodChar n c x = 0 := by
  have hn : n ≠ 0 := NeZero.ne n
  have hshift : zmodChar n c 1 * ∑ x : ZMod n, zmodChar n c x = ∑ x : ZMod n, zmodChar n c x := by
    rw [Finset.mul_sum]
    conv_lhs => arg 2; ext x; rw [← zmodChar_add_right hn c 1 x]
    exact Fintype.sum_equiv (Equiv.addLeft (1 : ZMod n)) _ _ (fun _ => rfl)
  have hne1 : zmodChar n c 1 ≠ 1 := by
    by_cases hn1 : n = 1
    · subst hn1; exact (hc (Subsingleton.elim c 0)).elim
    have h1val : (1 : ZMod n).val = 1 := ZMod.val_one'' hn1
    have hprim := isPrimitiveRoot_primRootC hn
    intro heq
    have hpow : (primRootC n) ^ c.val = (primRootC n) ^ (0 : ℕ) := by
      simpa only [zmodChar, h1val, mul_one, pow_zero] using heq
    have h0 : c.val = 0 :=
      hprim.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt c)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.pos_of_ne_zero hn))) hpow
    exact hc ((ZMod.val_eq_zero c).mp h0)
  have h0 : (zmodChar n c 1 - 1) * ∑ x : ZMod n, zmodChar n c x = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne1)

@[category API, AMS 5 11]
lemma zmodChar_isIntegral {n : ℕ} (hn : n ≠ 0) (c x : ZMod n) :
    IsIntegral ℤ (zmodChar n c x) :=
  ((isPrimitiveRoot_primRootC hn).isIntegral (Nat.pos_of_ne_zero hn)).pow _

/-- 2D character sum `widehat{D}(c₁, c₂) = ∑_{(x,y) ∈ D} χ_{c₁}(x) ψ_{c₂}(y)`. -/
noncomputable def prodCharSum {m : ℕ} (D : Finset (ZMod (v₁ m) × ZMod (v₂ m)))
    (c₁ : ZMod (v₁ m)) (c₂ : ZMod (v₂ m)) : ℂ :=
  ∑ p ∈ D, zmodChar (v₁ m) c₁ p.1 * zmodChar (v₂ m) c₂ p.2

@[category API, AMS 5 11]
lemma prodCharSum_isIntegral {m : ℕ} (D : Finset (ZMod (v₁ m) × ZMod (v₂ m)))
    (c₁ : ZMod (v₁ m)) (c₂ : ZMod (v₂ m)) :
    IsIntegral ℤ (prodCharSum D c₁ c₂) := by
  unfold prodCharSum
  apply IsIntegral.sum
  intro p _
  exact (zmodChar_isIntegral (Nat.ne_of_gt (v₁_pos m)) c₁ p.1).mul
    (zmodChar_isIntegral (Nat.ne_of_gt (v₂_pos m)) c₂ p.2)

/-- **PDS Character-Sum Modulus Identity**: For any product PDS `D` of order `m²` in
`ZMod (v₁ m) × ZMod (v₂ m)` and any nontrivial character `(c₁, c₂) ≠ (0, 0)`,
`prodCharSum D c₁ c₂ * star (prodCharSum D c₁ c₂) = m²` in `ℂ`. -/
@[category API, AMS 5 11]
theorem prodCharSum_normSq {m : ℕ} {D : Finset (ZMod (v₁ m) × ZMod (v₂ m))}
    (hD : IsProdPDS D) (hcard : D.card = m ^ 2 + 1)
    {c₁ : ZMod (v₁ m)} {c₂ : ZMod (v₂ m)} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) :
    prodCharSum D c₁ c₂ * star (prodCharSum D c₁ c₂) = ((m ^ 2 : ℕ) : ℂ) := by
  have hv₁ : v₁ m ≠ 0 := Nat.ne_of_gt (v₁_pos m)
  have hv₂ : v₂ m ≠ 0 := Nat.ne_of_gt (v₂_pos m)
  let θ : ZMod (v₁ m) × ZMod (v₂ m) → ℂ :=
    fun g => zmodChar (v₁ m) c₁ g.1 * zmodChar (v₂ m) c₂ g.2
  have hexpand : prodCharSum D c₁ c₂ * star (prodCharSum D c₁ c₂) =
      ∑ p ∈ D, ∑ q ∈ D, θ (p - q) := by
    unfold prodCharSum
    rw [star_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro q _
    simp only [θ, Prod.fst_sub, Prod.snd_sub, zmodChar_sub_right hv₁, zmodChar_sub_right hv₂,
      star_mul]
    ring
  rw [hexpand, ← Finset.sum_product']
  let diag : Finset ((ZMod (v₁ m) × ZMod (v₂ m)) × (ZMod (v₁ m) × ZMod (v₂ m))) :=
    (D ×ˢ D).filter (fun pq => pq.1 = pq.2)
  let off : Finset ((ZMod (v₁ m) × ZMod (v₂ m)) × (ZMod (v₁ m) × ZMod (v₂ m))) :=
    (D ×ˢ D).filter (fun pq => pq.1 ≠ pq.2)
  have hsplit : ∑ pq ∈ D ×ˢ D, θ (pq.1 - pq.2) =
      (∑ pq ∈ diag, θ (pq.1 - pq.2)) + (∑ pq ∈ off, θ (pq.1 - pq.2)) := by
    simpa [diag, off] using (Finset.sum_filter_add_sum_filter_not (D ×ˢ D)
      (fun pq => pq.1 = pq.2) (fun pq => θ (pq.1 - pq.2))).symm
  rw [hsplit]
  have hdiag : ∑ pq ∈ diag, θ (pq.1 - pq.2) = ((m ^ 2 + 1 : ℕ) : ℂ) := by
    have h1 : ∑ pq ∈ diag, θ (pq.1 - pq.2) = ∑ p ∈ D, (1 : ℂ) := by
      apply Finset.sum_nbij' (fun pq => pq.1) (fun p => (p, p))
      · intro pq hpq; exact (mem_product.mp (mem_filter.mp hpq).1).1
      · intro p hp; exact mem_filter.mpr ⟨mem_product.mpr ⟨hp, hp⟩, rfl⟩
      · intro pq hpq; exact Prod.ext rfl (mem_filter.mp hpq).2
      · intro _ _; rfl
      · intro pq hpq
        have heq : pq.1 = pq.2 := (mem_filter.mp hpq).2
        simp only [θ, heq, sub_self, Prod.fst_zero, Prod.snd_zero,
          zmodChar_zero_right, mul_one]
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
  have hoff : ∑ pq ∈ off, θ (pq.1 - pq.2) = ∑ g ∈ (Finset.univ : Finset (ZMod (v₁ m) × ZMod (v₂ m))).erase 0, θ g := by
    apply Finset.sum_nbij' (fun pq => pq.1 - pq.2)
      (fun g => if hg : g ≠ 0 then Classical.choose (hD g hg) else ((0, 0), (0, 0)))
    · intro pq hpq
      have hne : pq.1 ≠ pq.2 := (mem_filter.mp hpq).2
      exact mem_erase.mpr ⟨sub_ne_zero.mpr hne, mem_univ _⟩
    · intro g hg
      have hg0 : g ≠ 0 := (mem_erase.mp hg).1
      rw [dif_pos hg0]
      have hspec := (Classical.choose_spec (hD g hg0)).1
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hspec.1, hspec.2.1⟩, hspec.2.2.1⟩
    · intro pq hpq
      have hf := mem_filter.mp hpq
      rcases mem_product.mp hf.1 with ⟨hp, hq⟩
      have hne : pq.1 - pq.2 ≠ 0 := sub_ne_zero.mpr hf.2
      rw [dif_pos hne]
      exact ((Classical.choose_spec (hD (pq.1 - pq.2) hne)).2 pq ⟨hp, hq, hf.2, rfl⟩).symm
    · intro g hg
      have hg0 : g ≠ 0 := (mem_erase.mp hg).1
      rw [dif_pos hg0]
      exact (Classical.choose_spec (hD g hg0)).1.2.2.2
    · intro _ _; rfl
  have htot : ∑ g : ZMod (v₁ m) × ZMod (v₂ m), θ g = 0 := by
    have hprod : ∑ g : ZMod (v₁ m) × ZMod (v₂ m), θ g =
        (∑ x : ZMod (v₁ m), zmodChar (v₁ m) c₁ x) *
          (∑ y : ZMod (v₂ m), zmodChar (v₂ m) c₂ y) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.mul_sum]
    rw [hprod]
    rcases hc with hc₁ | hc₂
    · rw [zmodChar_sum_eq_zero hc₁, zero_mul]
    · rw [zmodChar_sum_eq_zero hc₂, mul_zero]
  have herase : ∑ g ∈ (Finset.univ : Finset (ZMod (v₁ m) × ZMod (v₂ m))).erase 0, θ g = -1 := by
    have h1 := Finset.add_sum_erase (Finset.univ : Finset (ZMod (v₁ m) × ZMod (v₂ m))) θ (mem_univ 0)
    have hθ0 : θ 0 = 1 := by simp [θ, zmodChar_zero_right]
    rw [hθ0, htot] at h1
    linear_combination h1
  rw [hdiag, hoff, herase]
  push_cast
  ring

/-! ## Section 2: Cyclotomic Non-Vanishing (`widehat{C}(d) ≠ 0`) and Galois Equivariance -/

/-- For any prime `p` and `ζ = primRootC p`, `(1 - ζ)^(p - 1) / p` is an algebraic integer
(`IsIntegral ℤ`). -/
@[category API, AMS 11]
lemma one_sub_primRootC_pow_div_prime_isIntegral {p : ℕ} (hp : p.Prime) :
    IsIntegral ℤ ((1 - primRootC p) ^ (p - 1) / (p : ℂ)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_ne : p ≠ 0 := hp.ne_zero
  have hζ : IsPrimitiveRoot (primRootC p) p := isPrimitiveRoot_primRootC hp_ne
  have hprod_p : ∏ μ ∈ primitiveRoots p ℂ, (1 - μ) = (p : ℂ) := by
    have hcyc := Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hζ
    have hev := congrArg (Polynomial.eval (1 : ℂ)) hcyc
    rw [Polynomial.eval_one_cyclotomic_prime, Polynomial.eval_prod] at hev
    simpa only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using hev.symm
  have hcard : (primitiveRoots p ℂ).card = p - 1 := by
    rw [hζ.card_primitiveRoots, Nat.totient_prime hp]
  have hquot : (1 - primRootC p) ^ (p - 1) / (p : ℂ) =
      ∏ μ ∈ primitiveRoots p ℂ, ((1 - primRootC p) / (1 - μ)) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, hcard, hprod_p]
  rw [hquot]
  apply IsIntegral.prod
  intro μ hμ
  have hμ_prim : IsPrimitiveRoot μ p := (mem_primitiveRoots hp.pos).mp hμ
  obtain ⟨k, _, hk⟩ := hμ_prim.eq_pow_of_pow_eq_one hζ.pow_eq_one
  have hμ_ne1 : μ ≠ 1 := hμ_prim.ne_one hp.one_lt
  have hdiv : (1 - primRootC p) / (1 - μ) = ∑ j ∈ Finset.range k, μ ^ j := by
    rw [div_eq_iff (sub_ne_zero.mpr hμ_ne1.symm), ← hk]
    have hgeom := geom_sum_mul μ k
    linear_combination hgeom
  rw [hdiv]
  apply IsIntegral.sum
  intro j _
  exact (hμ_prim.isIntegral hp.pos).pow j

/-- **Cyclotomic Non-Vanishing (`widehat{C}(d) ≠ 0`)**:
Let `p₂` be a prime dividing `v₁(m)` (hence odd and coprime to `m`), let `c₁, c₂ : ZMod (v₁ m)`
satisfy `c₁ ≠ 0` and `(v₁ m / p₂) ∣ c₂.val` (so `zmodChar (v₁ m) c₂` factors through `ZMod p₂`).
Then for any product PDS `D₁` of order `m²` and any `d : ZMod (v₂ m)`,
`prodCharSum D₁ (c₁ + c₂) d + prodCharSum D₁ (c₁ - c₂) d ≠ 0`. -/
@[category API, AMS 5 11]
theorem prodCharSum_add_sub_ne_zero {m p₂ : ℕ} (hm : 1 ≤ m)
    (hp₂ : p₂.Prime) (hp₂_dvd : p₂ ∣ v₁ m)
    {D₁ : Finset (ZMod (v₁ m) × ZMod (v₂ m))}
    (hD₁ : IsProdPDS D₁) (hcard₁ : D₁.card = m ^ 2 + 1)
    {c₁ c₂ : ZMod (v₁ m)} (hc₁ : c₁ ≠ 0) (hc₂ : (v₁ m / p₂) ∣ c₂.val)
    (d : ZMod (v₂ m)) :
    prodCharSum D₁ (c₁ + c₂) d + prodCharSum D₁ (c₁ - c₂) d ≠ 0 := by
  have hv₁ : v₁ m ≠ 0 := Nat.ne_of_gt (v₁_pos m)
  have hv₂ : v₂ m ≠ 0 := Nat.ne_of_gt (v₂_pos m)
  have hp₂_ne : p₂ ≠ 0 := hp₂.ne_zero
  -- Every zmodChar (v₁ m) (±c₂) x is a power of primRootC p₂
  have hζ_pow : (primRootC (v₁ m)) ^ (v₁ m / p₂) = primRootC p₂ := by
    unfold primRootC
    rw [← Complex.exp_nat_mul]
    congr 1
    have hmul : (v₁ m / p₂ : ℕ) * p₂ = v₁ m := Nat.div_mul_cancel hp₂_dvd
    have hmulC : ((v₁ m / p₂ : ℕ) : ℂ) * (p₂ : ℂ) = (v₁ m : ℂ) := by exact_mod_cast hmul
    have hq_ne : ((v₁ m / p₂ : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd (v₁_pos m) hp₂_dvd) hp₂.pos).ne'
    rw [← hmulC, mul_div_assoc', mul_div_mul_left _ _ hq_ne]
  have hsub_one : ∀ (a : ℕ),
      ∃ γ : ℂ, IsIntegral ℤ γ ∧
        (primRootC p₂) ^ a - 1 = (primRootC p₂ - 1) * γ := by
    intro a
    refine ⟨∑ j ∈ Finset.range a, (primRootC p₂) ^ j, ?_, ?_⟩
    · apply IsIntegral.sum; intro j _
      exact ((isPrimitiveRoot_primRootC hp₂_ne).isIntegral hp₂.pos).pow j
    · rw [mul_comm]; exact (geom_sum_mul (primRootC p₂) a).symm
  -- Express prodCharSum D₁ (c₁ + c') d - prodCharSum D₁ c₁ d as (1 - ζ_{p₂}) * α
  have hdiff_factor : ∀ (c' : ZMod (v₁ m)), (v₁ m / p₂) ∣ c'.val →
      ∃ α : ℂ, IsIntegral ℤ α ∧
        prodCharSum D₁ (c₁ + c') d - prodCharSum D₁ c₁ d = (1 - primRootC p₂) * α := by
    intro c' ⟨q, hq⟩
    have hterm : ∀ p : ZMod (v₁ m) × ZMod (v₂ m), ∃ β : ℂ, IsIntegral ℤ β ∧
        zmodChar (v₁ m) (c₁ + c') p.1 * zmodChar (v₂ m) d p.2 -
          zmodChar (v₁ m) c₁ p.1 * zmodChar (v₂ m) d p.2 = (1 - primRootC p₂) * β := by
      intro p
      have hchar : zmodChar (v₁ m) c' p.1 = (primRootC p₂) ^ (q * p.1.val) := by
        unfold zmodChar
        rw [hq, mul_assoc, pow_mul, hζ_pow]
      obtain ⟨γ, hγ_int, hγ_eq⟩ := hsub_one (q * p.1.val)
      refine ⟨-(γ * zmodChar (v₁ m) c₁ p.1 * zmodChar (v₂ m) d p.2), ?_, ?_⟩
      · exact ((hγ_int.mul (zmodChar_isIntegral hv₁ c₁ p.1)).mul
          (zmodChar_isIntegral hv₂ d p.2)).neg
      · rw [zmodChar_add_left hv₁, hchar]
        linear_combination (zmodChar (v₁ m) c₁ p.1 * zmodChar (v₂ m) d p.2) * hγ_eq
    choose β hβ_int hβ_eq using hterm
    refine ⟨∑ p ∈ D₁, β p, IsIntegral.sum _ (fun p _ => hβ_int p), ?_⟩
    unfold prodCharSum
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun p _ => hβ_eq p)
  have hneg_c₂_dvd : (v₁ m / p₂) ∣ (-c₂).val := by
    rcases hc₂ with ⟨q, hq⟩
    by_cases hc₂0 : c₂ = 0
    · subst hc₂0; simp
    · have hval : (-c₂).val = v₁ m - c₂.val := by
        rw [ZMod.neg_val' c₂, Nat.mod_eq_of_lt]
        have hpos : 0 < c₂.val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero c₂).mp hc₂0)
        omega
      rw [hval, hq]
      have hd1 : (v₁ m / p₂) ∣ v₁ m := ⟨p₂, (Nat.div_mul_cancel hp₂_dvd).symm⟩
      exact Nat.dvd_sub hd1 (dvd_mul_right _ _)
  obtain ⟨α₁, hα₁_int, hα₁_eq⟩ := hdiff_factor c₂ hc₂
  obtain ⟨α₂, hα₂_int, hα₂_eq⟩ := hdiff_factor (-c₂) hneg_c₂_dvd
  -- Assume for contradiction that the sum vanishes
  intro hsum0
  have h2C : 2 * prodCharSum D₁ c₁ d = (1 - primRootC p₂) * (-(α₁ + α₂)) := by
    rw [sub_eq_add_neg] at hsum0
    linear_combination hsum0 - hα₁_eq - hα₂_eq
  -- Multiply by 2 * star (prodCharSum D₁ c₁ d) to obtain 4 * m² = (1 - ζ_{p₂}) * β
  have hstar_int : IsIntegral ℤ (star (prodCharSum D₁ c₁ d)) := by
    unfold prodCharSum
    rw [star_sum]
    apply IsIntegral.sum; intro p _
    rw [star_mul, star_zmodChar hv₁, star_zmodChar hv₂]
    exact (zmodChar_isIntegral hv₂ d (-p.2)).mul (zmodChar_isIntegral hv₁ c₁ (-p.1))
  let β : ℂ := (-(α₁ + α₂)) * (2 * star (prodCharSum D₁ c₁ d))
  have h2_int : IsIntegral ℤ (2 : ℂ) := by
    simpa [one_add_one_eq_two] using
      (isIntegral_one : IsIntegral ℤ (1 : ℂ)).add (isIntegral_one : IsIntegral ℤ (1 : ℂ))
  have hβ_int : IsIntegral ℤ β :=
    (hα₁_int.add hα₂_int).neg.mul (h2_int.mul hstar_int)
  have h4m2 : ((4 * m ^ 2 : ℕ) : ℂ) = (1 - primRootC p₂) * β := by
    have hns := prodCharSum_normSq hD₁ hcard₁ (c₁ := c₁) (c₂ := d) (Or.inl hc₁)
    have hmul := congrArg (fun z => z * (2 * star (prodCharSum D₁ c₁ d))) h2C
    have hlhs : 2 * prodCharSum D₁ c₁ d * (2 * star (prodCharSum D₁ c₁ d)) = ((4 * m ^ 2 : ℕ) : ℂ) := by
      push_cast at hns ⊢; linear_combination 4 * hns
    rw [hlhs] at hmul
    rw [hmul]; dsimp only [β]; ring
  -- Raise to (p₂ - 1)-th power and divide by p₂: rational number is integral over ℤ!
  have hrat_intC : IsIntegral ℤ ((((4 * m ^ 2) ^ (p₂ - 1) : ℕ) : ℚ) / (p₂ : ℚ) : ℂ) := by
    have hpow : (((4 * m ^ 2) ^ (p₂ - 1) : ℕ) : ℂ) / (p₂ : ℂ) =
        ((1 - primRootC p₂) ^ (p₂ - 1) / (p₂ : ℂ)) * β ^ (p₂ - 1) := by
      rw [Nat.cast_pow, h4m2, mul_pow, mul_div_right_comm]
    have hcast : ((((4 * m ^ 2) ^ (p₂ - 1) : ℕ) : ℚ) / (p₂ : ℚ) : ℂ) =
        (((4 * m ^ 2) ^ (p₂ - 1) : ℕ) : ℂ) / (p₂ : ℂ) := by push_cast; rfl
    rw [hcast, hpow]
    exact (one_sub_primRootC_pow_div_prime_isIntegral hp₂).mul (hβ_int.pow _)
  have hrat_intQ : IsIntegral ℤ ((((4 * m ^ 2) ^ (p₂ - 1) : ℕ) : ℚ) / (p₂ : ℚ)) := by
    have h1 : IsIntegral ℤ (algebraMap ℚ ℂ ((((4 * m ^ 2) ^ (p₂ - 1) : ℕ) : ℚ) / (p₂ : ℚ))) := by
      simpa using hrat_intC
    exact (isIntegral_algebraMap_iff (Rat.cast_injective)).mp h1
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hrat_intQ
  have hdvd_int : (p₂ : ℤ) ∣ ((4 * m ^ 2) ^ (p₂ - 1) : ℕ) := by
    refine ⟨z, ?_⟩
    have hz' : (z : ℚ) = (((4 * m ^ 2) ^ (p₂ - 1) : ℕ) : ℚ) / (p₂ : ℚ) := by
      simpa using hz
    have hq : (z : ℚ) * (p₂ : ℚ) = (((4 * m ^ 2) ^ (p₂ - 1) : ℕ) : ℚ) := by
      rw [hz', div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hp₂_ne)]
    exact_mod_cast (mul_comm (z : ℚ) (p₂ : ℚ) ▸ hq).symm
  have hdvd_nat : p₂ ∣ (4 * m ^ 2) ^ (p₂ - 1) := Int.ofNat_dvd.mp hdvd_int
  have hdvd_4m2 : p₂ ∣ 4 * m ^ 2 := hp₂.dvd_of_dvd_pow hdvd_nat
  -- Contradiction: p₂ ∣ v₁(m) is odd and coprime to m
  have hp₂_odd : Odd p₂ := Odd.of_dvd_nat (odd_v₁ m) hp₂_dvd
  have hp₂_cop2 : Nat.Coprime p₂ 2 := hp₂_odd.coprime_two_left.symm
  have hp₂_cop4 : Nat.Coprime p₂ 4 := by
    simpa [show (4 : ℕ) = 2 ^ 2 by decide] using hp₂_cop2.pow_right 2
  have hp₂_dvd_m2 : p₂ ∣ m ^ 2 := hp₂_cop4.dvd_of_dvd_mul_left hdvd_4m2
  have hp₂_dvd_m : p₂ ∣ m := hp₂.dvd_of_dvd_pow hp₂_dvd_m2
  have hp₂_cop_m : Nat.Coprime p₂ m := (coprime_m_v₁ m hm).symm.coprime_dvd_left hp₂_dvd
  have h1 : p₂ ∣ 1 := hp₂_cop_m.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p₂) hp₂_dvd_m
  exact hp₂.not_dvd_one h1

/-- **Complex Orthogonality Sign Lemma**: If `C ≠ 0`, `Re(C * star T) = 0`, `Re(C * star S) = 0`,
and `|T|² = |S|²` (encoded algebraically as `|C + T|² = |C - T|² = |C + S|² = |C - S|²`),
then `T = S ∨ T = -S`. -/
@[category API, AMS 5 11]
lemma complex_eq_or_eq_neg_of_rhombus {C S T : ℂ} (hC : C ≠ 0) (M : ℂ)
    (h1 : (C + S) * star (C + S) = M) (h2 : (C - S) * star (C - S) = M)
    (h3 : (C + T) * star (C + T) = M) (h4 : (C - T) * star (C - T) = M) :
    T = S ∨ T = -S := by
  have hCS : C * star S + star C * S = 0 := by
    have hsub : (C + S) * star (C + S) - (C - S) * star (C - S) = 0 := by rw [h1, h2, sub_self]
    rw [star_add, star_sub] at hsub
    linear_combination hsub / 2
  have hCT : C * star T + star C * T = 0 := by
    have hsub : (C + T) * star (C + T) - (C - T) * star (C - T) = 0 := by rw [h3, h4, sub_self]
    rw [star_add, star_sub] at hsub
    linear_combination hsub / 2
  have hnorm : T * star T = S * star S := by
    have hadd1 : (C + S) * star (C + S) + (C - S) * star (C - S) = 2 * M := by rw [h1, h2]; ring
    have hadd2 : (C + T) * star (C + T) + (C - T) * star (C - T) = 2 * M := by rw [h3, h4]; ring
    rw [star_add, star_sub] at hadd1 hadd2
    linear_combination (hadd2 - hadd1) / 2
  -- Divide by C: z = T / C and w = S / C are purely imaginary with equal modulus
  let z : ℂ := T / C
  let w : ℂ := S / C
  have hCstar : star C ≠ 0 := star_ne_zero.mpr hC
  have hz_re : z + star z = 0 := by
    dsimp only [z]
    rw [star_div₀]
    field_simp [hC, hCstar]
    linear_combination hCT
  have hw_re : w + star w = 0 := by
    dsimp only [w]
    rw [star_div₀]
    field_simp [hC, hCstar]
    linear_combination hCS
  have hzw_norm : z * star z = w * star w := by
    dsimp only [z, w]
    rw [star_div₀, star_div₀]
    field_simp [hC, hCstar]
    exact hnorm
  -- Since star z = -z and star w = -w, z^2 = w^2!
  have hsq : z ^ 2 = w ^ 2 := by
    have hz' : star z = -z := eq_neg_of_add_eq_zero_right hz_re
    have hw' : star w = -w := eq_neg_of_add_eq_zero_right hw_re
    rw [hz', hw'] at hzw_norm
    linear_combination -hzw_norm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | hneg
  · left
    dsimp only [z, w] at heq
    exact (div_left_inj' hC).mp heq
  · right
    dsimp only [z, w] at hneg
    rw [← neg_div] at hneg
    exact (div_left_inj' hC).mp hneg

/-- **Cyclotomic Galois Equivariance for `prodCharSum`**:
For any two finite sets `D₁, D₂ ⊆ ZMod (v₁ m) × ZMod (v₂ m)`, any `(c₁, c₂)`, and any `k : ℕ`
coprime to `v₁ m * v₂ m`, if `prodCharSum D₂ c₁ c₂ = prodCharSum D₁ c₁ c₂`, then
`prodCharSum D₂ (k * c₁) (k * c₂) = prodCharSum D₁ (k * c₁) (k * c₂)`. -/
@[category API, AMS 5 11]
theorem prodCharSum_eq_of_coprime {m k : ℕ}
    {D₁ D₂ : Finset (ZMod (v₁ m) × ZMod (v₂ m))}
    {c₁ : ZMod (v₁ m)} {c₂ : ZMod (v₂ m)}
    (hk : Nat.Coprime k (v₁ m * v₂ m))
    (heq : prodCharSum D₂ c₁ c₂ = prodCharSum D₁ c₁ c₂) :
    prodCharSum D₂ ((k : ZMod (v₁ m)) * c₁) ((k : ZMod (v₂ m)) * c₂) =
      prodCharSum D₁ ((k : ZMod (v₁ m)) * c₁) ((k : ZMod (v₂ m)) * c₂) := by
  set N := v₁ m * v₂ m
  have hN_pos : 0 < N := Nat.mul_pos (v₁_pos m) (v₂_pos m)
  have hN_ne : N ≠ 0 := Nat.ne_of_gt hN_pos
  have hv₁ : v₁ m ≠ 0 := Nat.ne_of_gt (v₁_pos m)
  have hv₂ : v₂ m ≠ 0 := Nat.ne_of_gt (v₂_pos m)
  have hζ : IsPrimitiveRoot (primRootC N) N := isPrimitiveRoot_primRootC hN_ne
  have hζk : IsPrimitiveRoot ((primRootC N) ^ k) N := hζ.pow_of_coprime k hk
  have hζ1 : (primRootC N) ^ (v₂ m) = primRootC (v₁ m) := by
    unfold primRootC
    rw [← Complex.exp_nat_mul]
    congr 1
    have hNC : (N : ℂ) = (v₁ m : ℂ) * (v₂ m : ℂ) := by dsimp [N]; push_cast; rfl
    rw [hNC]
    field_simp [Nat.cast_ne_zero.mpr hv₁, Nat.cast_ne_zero.mpr hv₂]
  have hζ2 : (primRootC N) ^ (v₁ m) = primRootC (v₂ m) := by
    unfold primRootC
    rw [← Complex.exp_nat_mul]
    congr 1
    have hNC : (N : ℂ) = (v₁ m : ℂ) * (v₂ m : ℂ) := by dsimp [N]; push_cast; rfl
    rw [hNC]
    field_simp [Nat.cast_ne_zero.mpr hv₁, Nat.cast_ne_zero.mpr hv₂]
  let expIdx : ZMod (v₁ m) × ZMod (v₂ m) → ℕ :=
    fun p => v₂ m * (c₁.val * p.1.val) + v₁ m * (c₂.val * p.2.val)
  let P : Polynomial ℤ :=
    (∑ p ∈ D₂, Polynomial.X ^ expIdx p) - (∑ p ∈ D₁, Polynomial.X ^ expIdx p)
  have haeval_base : ∀ (D : Finset (ZMod (v₁ m) × ZMod (v₂ m))),
      Polynomial.aeval (primRootC N) (∑ p ∈ D, (Polynomial.X : Polynomial ℤ) ^ expIdx p) =
        prodCharSum D c₁ c₂ := by
    intro D
    simp only [map_sum, map_pow, Polynomial.aeval_X, prodCharSum, zmodChar, expIdx]
    apply Finset.sum_congr rfl; intro p _
    rw [pow_add]
    congr 1
    · rw [pow_mul, hζ1]
    · rw [pow_mul, hζ2]
  have haeval_k : ∀ (D : Finset (ZMod (v₁ m) × ZMod (v₂ m))),
      Polynomial.aeval ((primRootC N) ^ k) (∑ p ∈ D, (Polynomial.X : Polynomial ℤ) ^ expIdx p) =
        prodCharSum D ((k : ZMod (v₁ m)) * c₁) ((k : ZMod (v₂ m)) * c₂) := by
    intro D
    simp only [map_sum, map_pow, Polynomial.aeval_X, prodCharSum, zmodChar, expIdx]
    apply Finset.sum_congr rfl; intro p _
    rw [← pow_mul, mul_add, pow_add]
    congr 1
    · rw [show k * (v₂ m * (c₁.val * p.1.val)) = v₂ m * (k * c₁.val * p.1.val) by ring,
        pow_mul, hζ1]
      apply primRootC_pow_eq_of_modEq hv₁
      have hk1 : ((k : ZMod (v₁ m)) * c₁).val ≡ k * c₁.val [MOD v₁ m] := by
        rw [Nat.ModEq, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod, Nat.mod_mod]
      exact (hk1.mul_right p.1.val).symm
    · rw [show k * (v₁ m * (c₂.val * p.2.val)) = v₁ m * (k * c₂.val * p.2.val) by ring,
        pow_mul, hζ2]
      apply primRootC_pow_eq_of_modEq hv₂
      have hk2 : ((k : ZMod (v₂ m)) * c₂).val ≡ k * c₂.val [MOD v₂ m] := by
        rw [Nat.ModEq, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod, Nat.mod_mod]
      exact (hk2.mul_right p.2.val).symm
  have hP0 : Polynomial.aeval (primRootC N) P = 0 := by
    simp only [P, map_sub, haeval_base, heq, sub_self]
  have hdvd : Polynomial.cyclotomic N ℤ ∣ P := by
    rw [Polynomial.cyclotomic_eq_minpoly hζ hN_pos]
    exact minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hN_pos) hP0
  have hdvd_k : minpoly ℤ ((primRootC N) ^ k) ∣ P := by
    rwa [← Polynomial.cyclotomic_eq_minpoly hζk hN_pos]
  obtain ⟨Q, hQ⟩ := hdvd_k
  have hPk0 : Polynomial.aeval ((primRootC N) ^ k) P = 0 := by
    rw [hQ, map_mul, minpoly.aeval, zero_mul]
  simp only [P, map_sub, haeval_k] at hPk0
  exact sub_eq_zero.mp hPk0

/-! ## Section 3: Fiber Projection Equality and Prime-Pair Dichotomy -/

/-- Helper: if `(v₁ m / p) ∣ c.val`, then `zmodChar (v₁ m) c x` depends only on `x mod p`. -/
@[category API, AMS 5 11]
lemma zmodChar_eq_of_castHom_eq {m p : ℕ} (hp_dvd : p ∣ v₁ m)
    {c : ZMod (v₁ m)} (hc : (v₁ m / p) ∣ c.val) {x₁ x₂ : ZMod (v₁ m)}
    (hcast : ZMod.castHom hp_dvd (ZMod p) x₁ = ZMod.castHom hp_dvd (ZMod p) x₂) :
    zmodChar (v₁ m) c x₁ = zmodChar (v₁ m) c x₂ := by
  have hv₁ : v₁ m ≠ 0 := Nat.ne_of_gt (v₁_pos m)
  rcases hc with ⟨q, hq⟩
  unfold zmodChar
  apply primRootC_pow_eq_of_modEq hv₁
  have hmodp : x₁.val ≡ x₂.val [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    have h1 : (x₁.val : ZMod p) = ZMod.castHom hp_dvd (ZMod p) x₁ := by
      rw [← map_natCast (ZMod.castHom hp_dvd (ZMod p)), ZMod.natCast_zmod_val]
    have h2 : (x₂.val : ZMod p) = ZMod.castHom hp_dvd (ZMod p) x₂ := by
      rw [← map_natCast (ZMod.castHom hp_dvd (ZMod p)), ZMod.natCast_zmod_val]
    rw [h1, h2, hcast]
  have hmod : v₁ m / p * (q * x₁.val) ≡ v₁ m / p * (q * x₂.val) [MOD v₁ m / p * p] :=
    (hmodp.mul_left q).mul_left' (v₁ m / p)
  rw [Nat.div_mul_cancel hp_dvd] at hmod
  rwa [hq, mul_assoc, mul_assoc]

/-- Helper: if `x₂² ≡ x₁² (mod p)` and `(v₁ m / p) ∣ c.val`, then the symmetric fiber character
sum `χ_c(x₂) + χ_c(-x₂)` equals `χ_c(x₁) + χ_c(-x₁)`. -/
@[category API, AMS 5 11]
lemma zmodChar_pair_eq_of_castHom_sq_eq {m p : ℕ} (hp : p.Prime) (hp_dvd : p ∣ v₁ m)
    {c : ZMod (v₁ m)} (hc : (v₁ m / p) ∣ c.val) {x₁ x₂ : ZMod (v₁ m)}
    (hsq : (ZMod.castHom hp_dvd (ZMod p) x₂) ^ 2 = (ZMod.castHom hp_dvd (ZMod p) x₁) ^ 2) :
    zmodChar (v₁ m) c x₂ + zmodChar (v₁ m) c (-x₂) =
      zmodChar (v₁ m) c x₁ + zmodChar (v₁ m) c (-x₁) := by
  have : Fact p.Prime := ⟨hp⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · have h1 := zmodChar_eq_of_castHom_eq hp_dvd hc hpos
    have h2 : ZMod.castHom hp_dvd (ZMod p) (-x₂) = ZMod.castHom hp_dvd (ZMod p) (-x₁) := by
      rw [map_neg, map_neg, hpos]
    rw [h1, zmodChar_eq_of_castHom_eq hp_dvd hc h2]
  · have h1 : ZMod.castHom hp_dvd (ZMod p) x₂ = ZMod.castHom hp_dvd (ZMod p) (-x₁) := by
      rw [map_neg, hneg]
    have h2 : ZMod.castHom hp_dvd (ZMod p) (-x₂) = ZMod.castHom hp_dvd (ZMod p) x₁ := by
      rw [map_neg, hneg, neg_neg]
    rw [zmodChar_eq_of_castHom_eq hp_dvd hc h1, zmodChar_eq_of_castHom_eq hp_dvd hc h2, add_comm]

/-- If `p` is prime dividing `v₁ m`, `D₁, D₂` have the same Baer subplane and the same squared
coordinates `zSq` mod `p` on `K(D₀)`, and `(v₁ m / p) ∣ c.val`, then
`prodCharSum D₂ c d = prodCharSum D₁ c d` for EVERY `d : ZMod (v₂ m)`. -/
@[category API, AMS 5 11]
lemma prodCharSum_eq_of_prime_proj {m p : ℕ} (hm : 1 ≤ m)
    (hp : p.Prime) (hp_dvd : p ∣ v₁ m)
    {D₁ D₂ : Finset (ZMod (v₁ m) × ZMod (v₂ m))}
    (hD₁ : IsProdPDS D₁) (hcard₁ : D₁.card = m ^ 2 + 1)
    (hm₁ : ∀ x y, (x, y) ∈ D₁ → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D₁)
    (hD₂ : IsProdPDS D₂) (hcard₂ : D₂.card = m ^ 2 + 1)
    (hm₂ : ∀ x y, (x, y) ∈ D₂ → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D₂)
    (hBaer : baerSubplane D₂ = baerSubplane D₁)
    (hz : ∀ y ∈ KSet (baerSubplane D₁),
      zSq hm hp_dvd hD₂ hcard₂ hm₂ y = zSq hm hp_dvd hD₁ hcard₁ hm₁ y)
    {c : ZMod (v₁ m)} (hc : (v₁ m / p) ∣ c.val) (d : ZMod (v₂ m)) :
    prodCharSum D₂ c d = prodCharSum D₁ c d := by
  have hfib_sum : ∀ (D : Finset (ZMod (v₁ m) × ZMod (v₂ m))),
      prodCharSum D c d =
        ∑ y : ZMod (v₂ m), (∑ a ∈ fiber D y, zmodChar (v₁ m) c a) * zmodChar (v₂ m) d y := by
    intro D
    unfold prodCharSum
    have hsig : ∑ y : ZMod (v₂ m), (∑ a ∈ fiber D y, zmodChar (v₁ m) c a) * zmodChar (v₂ m) d y =
        ∑ s ∈ (Finset.univ : Finset (ZMod (v₂ m))).sigma (fun y => fiber D y),
          zmodChar (v₁ m) c s.2 * zmodChar (v₂ m) d s.1 := by
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl; intro y _; rw [Finset.sum_mul]
    rw [hsig]
    apply Finset.sum_nbij' (fun p => ⟨p.2, p.1⟩) (fun s => (s.2, s.1))
    · intro p hp; exact mem_sigma.mpr ⟨mem_univ _, mem_fiber.mpr hp⟩
    · intro s hs; exact mem_fiber.mp (mem_sigma.mp hs).2
    · intro _ _; rfl
    · intro _ _; rfl
    · intro _ _; rfl
  rw [hfib_sum D₂, hfib_sum D₁]
  apply Finset.sum_congr rfl; intro y _
  congr 1
  by_cases hyD : y ∈ baerSubplane D₁
  · rw [fiber_eq_singleton_zero hm hD₁ hcard₁ hm₁ hyD,
      fiber_eq_singleton_zero hm hD₂ hcard₂ hm₂ (hBaer.symm ▸ hyD)]
  · by_cases hyK : y ∈ KSet (baerSubplane D₁)
    · obtain ⟨x₁, hx₁, hfx₁⟩ := bruck_result10_surj hm hD₁ hcard₁ hm₁ y hyK
      obtain ⟨x₂, hx₂, hfx₂⟩ := bruck_result10_surj hm hD₂ hcard₂ hm₂ y (hBaer.symm ▸ hyK)
      have hne₁ : x₁ ≠ -x₁ := fun h =>
        hx₁ (eq_zero_of_two_mul_eq_zero (odd_v₁ m) (by linear_combination h))
      have hne₂ : x₂ ≠ -x₂ := fun h =>
        hx₂ (eq_zero_of_two_mul_eq_zero (odd_v₁ m) (by linear_combination h))
      have hfib₁ : fiber D₁ y = {x₁, -x₁} := hfx₁ ▸ fiber_eq_pair hm hD₁ hcard₁ hm₁ hx₁
      have hfib₂ : fiber D₂ y = {x₂, -x₂} := hfx₂ ▸ fiber_eq_pair hm hD₂ hcard₂ hm₂ hx₂
      rw [hfib₁, hfib₂, Finset.sum_pair hne₁, Finset.sum_pair hne₂]
      have hsq : (ZMod.castHom hp_dvd (ZMod p) x₂) ^ 2 = (ZMod.castHom hp_dvd (ZMod p) x₁) ^ 2 := by
        have h1 : zSq hm hp_dvd hD₂ hcard₂ hm₂ y = (ZMod.castHom hp_dvd (ZMod p) x₂) ^ 2 :=
          hfx₂ ▸ zSq_graphFun hm hp_dvd hD₂ hcard₂ hm₂ hx₂
        have h2 : zSq hm hp_dvd hD₁ hcard₁ hm₁ y = (ZMod.castHom hp_dvd (ZMod p) x₁) ^ 2 :=
          hfx₁ ▸ zSq_graphFun hm hp_dvd hD₁ hcard₁ hm₁ hx₁
        exact h1.symm.trans ((hz y hyK).trans h2)
      exact zmodChar_pair_eq_of_castHom_sq_eq hp hp_dvd hc hsq
    · rw [fiber_eq_empty hm hD₁ hcard₁ hm₁ hyD hyK,
        fiber_eq_empty hm hD₂ hcard₂ hm₂ (hBaer.symm ▸ hyD) (hBaer.symm ▸ hyK)]

/-- **Prime-Pair Dichotomy Lemma**:
Let `p₁ ≠ p₂` be two distinct primes dividing `v₁ m`, and let `D₁, D₂` be `m`-fixed product PDSs
with the same Baer subplane `D₀` and the same squared coordinates `zSq` mod `p₁` and mod `p₂`.
Let `c₁, c₂ : ZMod (v₁ m)` satisfy `c₁ ≠ 0`, `c₂ ≠ 0`, `(v₁ m / p₁) ∣ c₁.val`, and
`(v₁ m / p₂) ∣ c₂.val`. Then for EVERY `d : ZMod (v₂ m)`,
`prodCharSum D₂ (c₁ + c₂) d = prodCharSum D₁ (c₁ + c₂) d ∨ prodCharSum D₂ (c₁ + c₂) d = prodCharSum D₁ (c₁ - c₂) d`. -/
@[category API, AMS 5 11]
theorem prodCharSum_prime_pair_dichotomy {m p₁ p₂ : ℕ} (hm : 1 ≤ m)
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂)
    (hp₁_dvd : p₁ ∣ v₁ m) (hp₂_dvd : p₂ ∣ v₁ m)
    {D₁ D₂ : Finset (ZMod (v₁ m) × ZMod (v₂ m))}
    (hD₁ : IsProdPDS D₁) (hcard₁ : D₁.card = m ^ 2 + 1)
    (hm₁ : ∀ x y, (x, y) ∈ D₁ → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D₁)
    (hD₂ : IsProdPDS D₂) (hcard₂ : D₂.card = m ^ 2 + 1)
    (hm₂ : ∀ x y, (x, y) ∈ D₂ → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D₂)
    (hBaer : baerSubplane D₂ = baerSubplane D₁)
    (hz₁ : ∀ y ∈ KSet (baerSubplane D₁),
      zSq hm hp₁_dvd hD₂ hcard₂ hm₂ y = zSq hm hp₁_dvd hD₁ hcard₁ hm₁ y)
    (hz₂ : ∀ y ∈ KSet (baerSubplane D₁),
      zSq hm hp₂_dvd hD₂ hcard₂ hm₂ y = zSq hm hp₂_dvd hD₁ hcard₁ hm₁ y)
    {c₁ c₂ : ZMod (v₁ m)} (hc₁ : c₁ ≠ 0)
    (hc₁_dvd : (v₁ m / p₁) ∣ c₁.val) (hc₂_dvd : (v₁ m / p₂) ∣ c₂.val)
    (d : ZMod (v₂ m)) :
    prodCharSum D₂ (c₁ + c₂) d = prodCharSum D₁ (c₁ + c₂) d ∨
      prodCharSum D₂ (c₁ + c₂) d = prodCharSum D₁ (c₁ - c₂) d := by
  have hv₁ : v₁ m ≠ 0 := Nat.ne_of_gt (v₁_pos m)
  have hfib_sum : ∀ (D : Finset (ZMod (v₁ m) × ZMod (v₂ m))) (c : ZMod (v₁ m)),
      prodCharSum D c d =
        ∑ y : ZMod (v₂ m), (∑ a ∈ fiber D y, zmodChar (v₁ m) c a) * zmodChar (v₂ m) d y := by
    intro D c
    unfold prodCharSum
    have hsig : ∑ y : ZMod (v₂ m), (∑ a ∈ fiber D y, zmodChar (v₁ m) c a) * zmodChar (v₂ m) d y =
        ∑ s ∈ (Finset.univ : Finset (ZMod (v₂ m))).sigma (fun y => fiber D y),
          zmodChar (v₁ m) c s.2 * zmodChar (v₂ m) d s.1 := by
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl; intro y _; rw [Finset.sum_mul]
    rw [hsig]
    apply Finset.sum_nbij' (fun p => ⟨p.2, p.1⟩) (fun s => (s.2, s.1))
    · intro p hp; exact mem_sigma.mpr ⟨mem_univ _, mem_fiber.mpr hp⟩
    · intro s hs; exact mem_fiber.mp (mem_sigma.mp hs).2
    · intro _ _; rfl
    · intro _ _; rfl
    · intro _ _; rfl
  have hC_eq : prodCharSum D₂ (c₁ + c₂) d + prodCharSum D₂ (c₁ - c₂) d =
      prodCharSum D₁ (c₁ + c₂) d + prodCharSum D₁ (c₁ - c₂) d := by
    rw [hfib_sum D₂ (c₁ + c₂), hfib_sum D₂ (c₁ - c₂), hfib_sum D₁ (c₁ + c₂), hfib_sum D₁ (c₁ - c₂),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro y _
    rw [← add_mul, ← add_mul]; congr 1
    by_cases hyD : y ∈ baerSubplane D₁
    · rw [fiber_eq_singleton_zero hm hD₁ hcard₁ hm₁ hyD,
        fiber_eq_singleton_zero hm hD₂ hcard₂ hm₂ (hBaer.symm ▸ hyD)]
    · by_cases hyK : y ∈ KSet (baerSubplane D₁)
      · obtain ⟨x₁, hx₁, hfx₁⟩ := bruck_result10_surj hm hD₁ hcard₁ hm₁ y hyK
        obtain ⟨x₂, hx₂, hfx₂⟩ := bruck_result10_surj hm hD₂ hcard₂ hm₂ y (hBaer.symm ▸ hyK)
        have hne₁ : x₁ ≠ -x₁ := fun h =>
          hx₁ (eq_zero_of_two_mul_eq_zero (odd_v₁ m) (by linear_combination h))
        have hne₂ : x₂ ≠ -x₂ := fun h =>
          hx₂ (eq_zero_of_two_mul_eq_zero (odd_v₁ m) (by linear_combination h))
        have hfib₁ : fiber D₁ y = {x₁, -x₁} := hfx₁ ▸ fiber_eq_pair hm hD₁ hcard₁ hm₁ hx₁
        have hfib₂ : fiber D₂ y = {x₂, -x₂} := hfx₂ ▸ fiber_eq_pair hm hD₂ hcard₂ hm₂ hx₂
        rw [hfib₁, hfib₂, Finset.sum_pair hne₁, Finset.sum_pair hne₁,
          Finset.sum_pair hne₂, Finset.sum_pair hne₂]
        have hfac : ∀ x : ZMod (v₁ m),
            (zmodChar (v₁ m) (c₁ + c₂) x + zmodChar (v₁ m) (c₁ + c₂) (-x)) +
              (zmodChar (v₁ m) (c₁ - c₂) x + zmodChar (v₁ m) (c₁ - c₂) (-x)) =
            (zmodChar (v₁ m) c₁ x + zmodChar (v₁ m) c₁ (-x)) *
              (zmodChar (v₁ m) c₂ x + zmodChar (v₁ m) c₂ (-x)) := by
          intro x
          simp only [sub_eq_add_neg, zmodChar_add_left hv₁, zmodChar_neg_left hv₁, neg_neg]
          ring
        rw [hfac x₂, hfac x₁]
        have hsq₁ : (ZMod.castHom hp₁_dvd (ZMod p₁) x₂) ^ 2 = (ZMod.castHom hp₁_dvd (ZMod p₁) x₁) ^ 2 := by
          have h1 : zSq hm hp₁_dvd hD₂ hcard₂ hm₂ y = (ZMod.castHom hp₁_dvd (ZMod p₁) x₂) ^ 2 :=
            hfx₂ ▸ zSq_graphFun hm hp₁_dvd hD₂ hcard₂ hm₂ hx₂
          have h2 : zSq hm hp₁_dvd hD₁ hcard₁ hm₁ y = (ZMod.castHom hp₁_dvd (ZMod p₁) x₁) ^ 2 :=
            hfx₁ ▸ zSq_graphFun hm hp₁_dvd hD₁ hcard₁ hm₁ hx₁
          exact h1.symm.trans ((hz₁ y hyK).trans h2)
        have hsq₂ : (ZMod.castHom hp₂_dvd (ZMod p₂) x₂) ^ 2 = (ZMod.castHom hp₂_dvd (ZMod p₂) x₁) ^ 2 := by
          have h1 : zSq hm hp₂_dvd hD₂ hcard₂ hm₂ y = (ZMod.castHom hp₂_dvd (ZMod p₂) x₂) ^ 2 :=
            hfx₂ ▸ zSq_graphFun hm hp₂_dvd hD₂ hcard₂ hm₂ hx₂
          have h2 : zSq hm hp₂_dvd hD₁ hcard₁ hm₁ y = (ZMod.castHom hp₂_dvd (ZMod p₂) x₁) ^ 2 :=
            hfx₁ ▸ zSq_graphFun hm hp₂_dvd hD₁ hcard₁ hm₁ hx₁
          exact h1.symm.trans ((hz₂ y hyK).trans h2)
        rw [zmodChar_pair_eq_of_castHom_sq_eq hp₁ hp₁_dvd hc₁_dvd hsq₁,
          zmodChar_pair_eq_of_castHom_sq_eq hp₂ hp₂_dvd hc₂_dvd hsq₂]
      · rw [fiber_eq_empty hm hD₁ hcard₁ hm₁ hyD hyK,
          fiber_eq_empty hm hD₂ hcard₂ hm₂ (hBaer.symm ▸ hyD) (hBaer.symm ▸ hyK)]
  -- Helper: p₁ * c₁ = 0 and p₂ * c₂ = 0 in ZMod (v₁ m), so c₁ ≠ ±c₂
  have hmul₁ : (p₁ : ZMod (v₁ m)) * c₁ = 0 := by
    rcases hc₁_dvd with ⟨q, hq⟩
    have hv : (p₁ * c₁.val : ℕ) = v₁ m * q := by
      calc p₁ * c₁.val = p₁ * (v₁ m / p₁ * q) := by rw [hq]
        _ = (p₁ * (v₁ m / p₁)) * q := by ring
        _ = v₁ m * q := by rw [Nat.mul_div_cancel' hp₁_dvd]
    rw [← ZMod.natCast_zmod_val c₁, ← Nat.cast_mul, hv, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hmul₂ : (p₂ : ZMod (v₁ m)) * c₂ = 0 := by
    rcases hc₂_dvd with ⟨q, hq⟩
    have hv : (p₂ * c₂.val : ℕ) = v₁ m * q := by
      calc p₂ * c₂.val = p₂ * (v₁ m / p₂ * q) := by rw [hq]
        _ = (p₂ * (v₁ m / p₂)) * q := by ring
        _ = v₁ m * q := by rw [Nat.mul_div_cancel' hp₂_dvd]
    rw [← ZMod.natCast_zmod_val c₂, ← Nat.cast_mul, hv, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hcop : IsCoprime (p₁ : ℤ) (p₂ : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp₁ hp₂).mpr hne)
  obtain ⟨a, b, hab⟩ := hcop
  have habZ : (a : ZMod (v₁ m)) * (p₁ : ZMod (v₁ m)) + (b : ZMod (v₁ m)) * (p₂ : ZMod (v₁ m)) = 1 := by
    have h := congrArg (Int.cast : ℤ → ZMod (v₁ m)) hab
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] using h
  have hc_sum_ne : c₁ + c₂ ≠ 0 := by
    intro h0
    have hneg : c₁ = -c₂ := eq_neg_of_add_eq_zero_left h0
    have hm2 : (p₂ : ZMod (v₁ m)) * c₁ = 0 := by rw [hneg, mul_neg, hmul₂, neg_zero]
    apply hc₁
    calc c₁ = 1 * c₁ := (one_mul c₁).symm
      _ = ((a : ZMod (v₁ m)) * (p₁ : ZMod (v₁ m)) + (b : ZMod (v₁ m)) * (p₂ : ZMod (v₁ m))) * c₁ := by rw [habZ]
      _ = (a : ZMod (v₁ m)) * ((p₁ : ZMod (v₁ m)) * c₁) + (b : ZMod (v₁ m)) * ((p₂ : ZMod (v₁ m)) * c₁) := by ring
      _ = 0 := by rw [hmul₁, hm2]; ring
  have hc_sub_ne : c₁ - c₂ ≠ 0 := by
    intro h0
    have heq : c₁ = c₂ := sub_eq_zero.mp h0
    have hm2 : (p₂ : ZMod (v₁ m)) * c₁ = 0 := by rw [heq, hmul₂]
    apply hc₁
    calc c₁ = 1 * c₁ := (one_mul c₁).symm
      _ = ((a : ZMod (v₁ m)) * (p₁ : ZMod (v₁ m)) + (b : ZMod (v₁ m)) * (p₂ : ZMod (v₁ m))) * c₁ := by rw [habZ]
      _ = (a : ZMod (v₁ m)) * ((p₁ : ZMod (v₁ m)) * c₁) + (b : ZMod (v₁ m)) * ((p₂ : ZMod (v₁ m)) * c₁) := by ring
      _ = 0 := by rw [hmul₁, hm2]; ring
  -- Apply rhombus lemma with C = (D₁(+) + D₁(-))/2, S = (D₁(+) - D₁(-))/2, T = (D₂(+) - D₂(-))/2
  let C : ℂ := (prodCharSum D₁ (c₁ + c₂) d + prodCharSum D₁ (c₁ - c₂) d) / 2
  let S : ℂ := (prodCharSum D₁ (c₁ + c₂) d - prodCharSum D₁ (c₁ - c₂) d) / 2
  let T : ℂ := (prodCharSum D₂ (c₁ + c₂) d - prodCharSum D₂ (c₁ - c₂) d) / 2
  have hC_ne : C ≠ 0 := div_ne_zero (prodCharSum_add_sub_ne_zero hm hp₂ hp₂_dvd hD₁ hcard₁ hc₁ hc₂_dvd d) (by norm_num)
  have hCS1 : C + S = prodCharSum D₁ (c₁ + c₂) d := by dsimp [C, S]; ring
  have hCS2 : C - S = prodCharSum D₁ (c₁ - c₂) d := by dsimp [C, S]; ring
  have hCT1 : C + T = prodCharSum D₂ (c₁ + c₂) d := by dsimp [C, T]; linear_combination -hC_eq / 2
  have hCT2 : C - T = prodCharSum D₂ (c₁ - c₂) d := by dsimp [C, T]; linear_combination -hC_eq / 2
  have hTS := complex_eq_or_eq_neg_of_rhombus hC_ne ((m ^ 2 : ℕ) : ℂ)
    (by rw [hCS1]; exact prodCharSum_normSq hD₁ hcard₁ (Or.inl hc_sum_ne))
    (by rw [hCS2]; exact prodCharSum_normSq hD₁ hcard₁ (Or.inl hc_sub_ne))
    (by rw [hCT1]; exact prodCharSum_normSq hD₂ hcard₂ (Or.inl hc_sum_ne))
    (by rw [hCT2]; exact prodCharSum_normSq hD₂ hcard₂ (Or.inl hc_sub_ne))
  rcases hTS with hpos | hneg
  · left; rw [← hCT1, ← hCS1, hpos]
  · right; rw [← hCT1, ← hCS2, hneg]; ring

/-! ## Section 4: Unconditional Two-Prime Squarefree Sign Rigidity (Lemma 2, `ω(v₁) = 2`) -/

/-- **1D Fourier Inversion at a Faithful `v₂`-Character**:
If `D₁, D₂` are `m`-fixed product PDSs with the same Baer subplane and
`prodCharSum D₂ c 1 = prodCharSum D₁ c 1` for EVERY `c : ZMod (v₁ m)`, then `D₁ = D₂`. -/
@[category API, AMS 5 11]
lemma eq_of_prodCharSum_eq_all_fst {m : ℕ} (hm : 1 ≤ m)
    {D₁ D₂ : Finset (ZMod (v₁ m) × ZMod (v₂ m))}
    (hD₁ : IsProdPDS D₁) (hcard₁ : D₁.card = m ^ 2 + 1)
    (hm₁ : ∀ x y, (x, y) ∈ D₁ → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D₁)
    (hD₂ : IsProdPDS D₂) (hcard₂ : D₂.card = m ^ 2 + 1)
    (hm₂ : ∀ x y, (x, y) ∈ D₂ → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D₂)
    (hBaer : baerSubplane D₂ = baerSubplane D₁)
    (hall : ∀ c : ZMod (v₁ m), prodCharSum D₂ c 1 = prodCharSum D₁ c 1) :
    D₁ = D₂ := by
  have hv₁ : v₁ m ≠ 0 := Nat.ne_of_gt (v₁_pos m)
  have hv₂ : v₂ m ≠ 0 := Nat.ne_of_gt (v₂_pos m)
  have hinv : ∀ (D : Finset (ZMod (v₁ m) × ZMod (v₂ m))) (hD : IsProdPDS D)
      (hcard : D.card = m ^ 2 + 1)
      (hmf : ∀ x y, (x, y) ∈ D → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D)
      {x : ZMod (v₁ m)} (hx : x ≠ 0),
      ∑ c : ZMod (v₁ m), prodCharSum D c 1 * zmodChar (v₁ m) c (-x) =
        (v₁ m : ℂ) * zmodChar (v₂ m) 1 (graphFun hm hD hcard hmf x) := by
    intro D hD hcard hmf x hx
    unfold prodCharSum
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ p ∈ D,
        ∑ c : ZMod (v₁ m), zmodChar (v₁ m) c p.1 * zmodChar (v₂ m) 1 p.2 * zmodChar (v₁ m) c (-x) =
          if p.1 = x then (v₁ m : ℂ) * zmodChar (v₂ m) 1 p.2 else 0 := by
      intro p _
      have hre : ∑ c : ZMod (v₁ m),
            zmodChar (v₁ m) c p.1 * zmodChar (v₂ m) 1 p.2 * zmodChar (v₁ m) c (-x) =
          (∑ c : ZMod (v₁ m), zmodChar (v₁ m) (p.1 - x) c) * zmodChar (v₂ m) 1 p.2 := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro c _
        have hcomm : zmodChar (v₁ m) c p.1 * zmodChar (v₁ m) c (-x) =
            zmodChar (v₁ m) (p.1 - x) c := by
          rw [← zmodChar_add_right hv₁, ← sub_eq_add_neg]
          unfold zmodChar; rw [mul_comm]
        linear_combination (zmodChar (v₂ m) 1 p.2) * hcomm
      rw [hre]
      split_ifs with hpx
      · subst hpx
        simp only [sub_self, zmodChar_zero_left, Finset.sum_const, Finset.card_univ, ZMod.card,
          nsmul_eq_mul, mul_one]
      · rw [zmodChar_sum_eq_zero (sub_ne_zero.mpr hpx), zero_mul]
    rw [Finset.sum_congr rfl hinner]
    have hmem : (x, graphFun hm hD hcard hmf x) ∈ D := graphFun_mem hm hD hcard hmf hx
    rw [Finset.sum_eq_single (x, graphFun hm hD hcard hmf x)]
    · simp
    · intro p hp hne
      split_ifs with hp1
      · exfalso; apply hne
        have hp2 := (mem_iff_eq_graphFun hm hD hcard hmf hx p.2).mp (hp1 ▸ hp)
        exact Prod.ext hp1 hp2
      · rfl
    · intro hnot; exact (hnot hmem).elim
  have hfg : ∀ x : ZMod (v₁ m), x ≠ 0 →
      graphFun hm hD₂ hcard₂ hm₂ x = graphFun hm hD₁ hcard₁ hm₁ x := by
    intro x hx
    have h1 := hinv D₂ hD₂ hcard₂ hm₂ hx
    have h2 := hinv D₁ hD₁ hcard₁ hm₁ hx
    have heq : (v₁ m : ℂ) * zmodChar (v₂ m) 1 (graphFun hm hD₂ hcard₂ hm₂ x) =
        (v₁ m : ℂ) * zmodChar (v₂ m) 1 (graphFun hm hD₁ hcard₁ hm₁ x) := by
      rw [← h1, ← h2]
      apply Finset.sum_congr rfl; intro c _; rw [hall c]
    exact zmodChar_one_injective hv₂ (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hv₁) heq)
  rw [eq_mkBruckSet hm hD₁ hcard₁ hm₁, eq_mkBruckSet hm hD₂ hcard₂ hm₂, hBaer]
  unfold mkBruckSet
  congr 1
  apply Finset.ext; intro p
  simp only [mem_image, mem_erase, mem_univ, and_true]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by rw [hfg x hx]⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by rw [hfg x hx]⟩

/-- **Unconditional Two-Prime Squarefree Sign Rigidity (Lemma 2, Case `ω(v₁) = 2`)**:
Let `m ≥ 1` with `v₁(m) = p₁ * p₂` a product of two distinct primes (for ANY `v₂(m)`, prime or
composite). Let `D₁, D₂` be ANY two `m`-fixed product PDSs of order `m²` with the same Baer
subplane `D₀` and the same squared coordinates `zSq` on `K(D₀)` (no Singer assumption needed!).
Then there exists a global sign unit `u ∈ (ZMod (v₁ m))ˣ` with `u² = 1` such that
`dilateFst u D₁ = D₂` — completely eliminating backtracking for every two-prime squarefree `v₁`. -/
@[category API, AMS 5 11]
theorem two_prime_v₁_sign_rigidity {m p₁ p₂ : ℕ} (hm : 1 ≤ m)
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) (hv₁_eq : v₁ m = p₁ * p₂)
    {D₁ D₂ : Finset (ZMod (v₁ m) × ZMod (v₂ m))}
    (hD₁ : IsProdPDS D₁) (hcard₁ : D₁.card = m ^ 2 + 1)
    (hm₁ : ∀ x y, (x, y) ∈ D₁ → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D₁)
    (hD₂ : IsProdPDS D₂) (hcard₂ : D₂.card = m ^ 2 + 1)
    (hm₂ : ∀ x y, (x, y) ∈ D₂ → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D₂)
    (hBaer : baerSubplane D₂ = baerSubplane D₁)
    (hz : ∀ y ∈ KSet (baerSubplane D₁),
      zSq hm (dvd_refl (v₁ m)) hD₂ hcard₂ hm₂ y = zSq hm (dvd_refl (v₁ m)) hD₁ hcard₁ hm₁ y) :
    ∃ u : (ZMod (v₁ m))ˣ, (u : ZMod (v₁ m)) ^ 2 = 1 ∧ dilateFst u D₁ = D₂ := by
  have hv₁_ne : v₁ m ≠ 0 := Nat.ne_of_gt (v₁_pos m)
  have hp₁_dvd : p₁ ∣ v₁ m := hv₁_eq ▸ dvd_mul_right p₁ p₂
  have hp₂_dvd : p₂ ∣ v₁ m := hv₁_eq ▸ dvd_mul_left p₂ p₁
  have hdiv₁ : v₁ m / p₁ = p₂ := by rw [hv₁_eq, Nat.mul_div_cancel_left p₂ hp₁.pos]
  have hdiv₂ : v₁ m / p₂ = p₁ := by rw [hv₁_eq, Nat.mul_div_cancel p₁ hp₂.pos]
  -- Extract mod-p₁ and mod-p₂ zSq equality from global mod-v₁ equality
  have hz_proj : ∀ {q : ℕ} (hq : q ∣ v₁ m), ∀ y ∈ KSet (baerSubplane D₁),
      zSq hm hq hD₂ hcard₂ hm₂ y = zSq hm hq hD₁ hcard₁ hm₁ y := by
    intro q hq y hyK
    obtain ⟨x₁, hx₁, hfx₁⟩ := bruck_result10_surj hm hD₁ hcard₁ hm₁ y hyK
    obtain ⟨x₂, hx₂, hfx₂⟩ := bruck_result10_surj hm hD₂ hcard₂ hm₂ y (hBaer.symm ▸ hyK)
    have hsq_all : x₂ ^ 2 = x₁ ^ 2 := by
      have h1 : zSq hm (dvd_refl (v₁ m)) hD₂ hcard₂ hm₂ y = x₂ ^ 2 := by
        have h := hfx₂ ▸ zSq_graphFun hm (dvd_refl (v₁ m)) hD₂ hcard₂ hm₂ hx₂
        rwa [ZMod.castHom_self, RingHom.id_apply] at h
      have h2 : zSq hm (dvd_refl (v₁ m)) hD₁ hcard₁ hm₁ y = x₁ ^ 2 := by
        have h := hfx₁ ▸ zSq_graphFun hm (dvd_refl (v₁ m)) hD₁ hcard₁ hm₁ hx₁
        rwa [ZMod.castHom_self, RingHom.id_apply] at h
      exact h1.symm.trans ((hz y hyK).trans h2)
    have hq2 : zSq hm hq hD₂ hcard₂ hm₂ y = (ZMod.castHom hq (ZMod q) x₂) ^ 2 :=
      hfx₂ ▸ zSq_graphFun hm hq hD₂ hcard₂ hm₂ hx₂
    have hq1 : zSq hm hq hD₁ hcard₁ hm₁ y = (ZMod.castHom hq (ZMod q) x₁) ^ 2 :=
      hfx₁ ▸ zSq_graphFun hm hq hD₁ hcard₁ hm₁ hx₁
    rw [hq2, hq1, ← map_pow, ← map_pow, hsq_all]
  have hz₁ := hz_proj hp₁_dvd
  have hz₂ := hz_proj hp₂_dvd
  -- Construct sign unit u_flip ∈ (ZMod (v₁ m))ˣ with u_flip ≡ 1 [MOD p₁], u_flip ≡ -1 [MOD p₂]
  have hcop_p : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hne
  obtain ⟨u_raw, hu₁_raw, hu₂_raw⟩ := exists_unit_crt_two hcop_p (1 : (ZMod p₁)ˣ) (-1 : (ZMod p₂)ˣ)
  let eCongr : ZMod (p₁ * p₂) ≃+* ZMod (v₁ m) := ZMod.ringEquivCongr hv₁_eq.symm
  let u_flip : (ZMod (v₁ m))ˣ := Units.map eCongr.toMonoidHom u_raw
  have : NeZero (p₁ * p₂) := ⟨mul_ne_zero hp₁.ne_zero hp₂.ne_zero⟩
  have hu₁ : ZMod.castHom hp₁_dvd (ZMod p₁) (u_flip : ZMod (v₁ m)) = (1 : ZMod p₁) := by
    have hcomp : (ZMod.castHom hp₁_dvd (ZMod p₁)).comp eCongr.toRingHom =
        ZMod.castHom (dvd_mul_right p₁ p₂) (ZMod p₁) := by
      ext x; rw [← ZMod.natCast_zmod_val x]
      simp only [RingEquiv.toRingHom_eq_coe, map_natCast]
    have h1 := RingHom.congr_fun hcomp (u_raw : ZMod (p₁ * p₂))
    simpa [u_flip, hu₁_raw] using h1
  have hu₂ : ZMod.castHom hp₂_dvd (ZMod p₂) (u_flip : ZMod (v₁ m)) = (-1 : ZMod p₂) := by
    have hcomp : (ZMod.castHom hp₂_dvd (ZMod p₂)).comp eCongr.toRingHom =
        ZMod.castHom (dvd_mul_left p₂ p₁) (ZMod p₂) := by
      ext x; rw [← ZMod.natCast_zmod_val x]
      simp only [RingEquiv.toRingHom_eq_coe, map_natCast]
    have h2 := RingHom.congr_fun hcomp (u_raw : ZMod (p₁ * p₂))
    simpa [u_flip, hu₂_raw] using h2
  have hcast_zero : ∀ z : ZMod (v₁ m),
      ZMod.castHom hp₁_dvd (ZMod p₁) z = 0 ∧ ZMod.castHom hp₂_dvd (ZMod p₂) z = 0 → z = 0 := by
    intro z ⟨h1, h2⟩
    have hd1 : p₁ ∣ z.val := by
      rw [← ZMod.natCast_eq_zero_iff]
      rwa [← map_natCast (ZMod.castHom hp₁_dvd (ZMod p₁)), ZMod.natCast_zmod_val]
    have hd2 : p₂ ∣ z.val := by
      rw [← ZMod.natCast_eq_zero_iff]
      rwa [← map_natCast (ZMod.castHom hp₂_dvd (ZMod p₂)), ZMod.natCast_zmod_val]
    have hd12_prod : p₁ * p₂ ∣ z.val := hcop_p.mul_dvd_of_dvd_of_dvd hd1 hd2
    have hd12 : v₁ m ∣ z.val := by
      generalize z.val = zv at hd12_prod ⊢
      rwa [hv₁_eq]
    exact (ZMod.val_eq_zero z).mp (Nat.eq_zero_of_dvd_of_lt hd12 (ZMod.val_lt z))
  have hu_sq : (u_flip : ZMod (v₁ m)) ^ 2 = 1 := by
    apply sub_eq_zero.mp
    apply hcast_zero ((u_flip : ZMod (v₁ m)) ^ 2 - 1)
    constructor
    · rw [map_sub, map_pow, map_one, hu₁]; simp
    · rw [map_sub, map_pow, map_one, hu₂]; simp
  -- Define base characters c₁₀ = p₂ and c₂₀ = p₁ in ZMod (v₁ m)
  let c₁₀ : ZMod (v₁ m) := (p₂ : ZMod (v₁ m))
  let c₂₀ : ZMod (v₁ m) := (p₁ : ZMod (v₁ m))
  have hp₂_lt : p₂ < v₁ m := by rw [hv₁_eq]; exact lt_mul_of_one_lt_left hp₂.pos hp₁.one_lt
  have hp₁_lt : p₁ < v₁ m := by rw [hv₁_eq]; exact lt_mul_of_one_lt_right hp₁.pos hp₂.one_lt
  have hc₁₀_val : c₁₀.val = p₂ := ZMod.val_natCast_of_lt hp₂_lt
  have hc₂₀_val : c₂₀.val = p₁ := ZMod.val_natCast_of_lt hp₁_lt
  have hc₁₀_ne : c₁₀ ≠ 0 := by intro h; rw [← ZMod.val_eq_zero, hc₁₀_val] at h; exact hp₂.ne_zero h
  have hc₁₀_dvd : (v₁ m / p₁) ∣ c₁₀.val := by rw [hdiv₁, hc₁₀_val]
  have hc₂₀_dvd : (v₁ m / p₂) ∣ c₂₀.val := by rw [hdiv₂, hc₂₀_val]
  -- Check u_flip * (c₁₀ + c₂₀) = c₁₀ - c₂₀
  have hu_mul_c : (u_flip : ZMod (v₁ m)) * (c₁₀ + c₂₀) = c₁₀ - c₂₀ := by
    apply sub_eq_zero.mp
    apply hcast_zero
    constructor
    · simp only [map_sub, map_mul, map_add, hu₁, one_mul, c₂₀, map_natCast,
        ZMod.natCast_self, add_zero, sub_zero, sub_self]
    · simp only [map_sub, map_mul, map_add, hu₂, c₁₀, map_natCast,
        ZMod.natCast_self, zero_add, zero_sub]
      ring
  have hdil_sum : prodCharSum (dilateFst u_flip D₁) (c₁₀ + c₂₀) 1 =
      prodCharSum D₁ (c₁₀ - c₂₀) 1 := by
    unfold prodCharSum dilateFst
    rw [Finset.sum_image (fun a _ b _ h => by
      have h1 : (u_flip : ZMod (v₁ m)) * a.1 = (u_flip : ZMod (v₁ m)) * b.1 := (Prod.mk.inj h).1
      have h1' : a.1 = b.1 := by
        simpa [← mul_assoc] using
          congrArg (fun t => ((u_flip⁻¹ : (ZMod (v₁ m))ˣ) : ZMod (v₁ m)) * t) h1
      exact Prod.ext h1' (Prod.mk.inj h).2)]
    apply Finset.sum_congr rfl; intro p _
    simp only [← zmodChar_mul_comm hv₁_ne (u_flip : ZMod (v₁ m)) (c₁₀ + c₂₀) p.1, hu_mul_c]
  -- Apply dichotomy at (c₁₀, c₂₀, 1) to select u ∈ {1, u_flip}
  have hdich := prodCharSum_prime_pair_dichotomy hm hp₁ hp₂ hne hp₁_dvd hp₂_dvd
    hD₁ hcard₁ hm₁ hD₂ hcard₂ hm₂ hBaer hz₁ hz₂ hc₁₀_ne hc₁₀_dvd hc₂₀_dvd (1 : ZMod (v₂ m))
  have hpick : ∃ u : (ZMod (v₁ m))ˣ, (u : ZMod (v₁ m)) ^ 2 = 1 ∧
      prodCharSum D₂ (c₁₀ + c₂₀) 1 = prodCharSum (dilateFst u D₁) (c₁₀ + c₂₀) 1 := by
    rcases hdich with h1 | h2
    · refine ⟨1, by simp, ?_⟩
      have htriv : dilateFst (1 : (ZMod (v₁ m))ˣ) D₁ = D₁ := by
        apply Finset.ext; intro p; simp [dilateFst]
      rwa [htriv]
    · exact ⟨u_flip, hu_sq, h2.trans hdil_sum.symm⟩
  obtain ⟨u, hu_sq', hbase_eq⟩ := hpick
  refine ⟨u, hu_sq', ?_⟩
  let D₁' := dilateFst u D₁
  have hD₁' : IsProdPDS D₁' := dilateFst_isProdPDS u hD₁
  have hcard₁' : D₁'.card = m ^ 2 + 1 := by rw [dilateFst_card, hcard₁]
  have hm₁' : ∀ x y, (x, y) ∈ D₁' → ((m : ZMod (v₁ m)) * x, (m : ZMod (v₂ m)) * y) ∈ D₁' :=
    dilateFst_mul_fixed u hm₁
  have hBaer' : baerSubplane D₂ = baerSubplane D₁' := by
    rw [dilateFst_baerSubplane, hBaer]
  have hz_proj' : ∀ {q : ℕ} (hq : q ∣ v₁ m), ∀ y ∈ KSet (baerSubplane D₁'),
      zSq hm hq hD₂ hcard₂ hm₂ y = zSq hm hq hD₁' hcard₁' hm₁' y := by
    intro q hq y hyK
    rw [dilateFst_baerSubplane] at hyK
    rw [dilateFst_zSq hm hq u hD₁ hcard₁ hm₁ y, ← map_pow, hu_sq', map_one, one_mul]
    exact hz_proj hq y hyK
  -- Prove prodCharSum D₂ c 1 = prodCharSum D₁' c 1 for EVERY c : ZMod (v₁ m)!
  have hunit_c₀ : IsUnit (c₁₀ + c₂₀) := by
    have hnot1 : ¬ p₁ ∣ (c₁₀ + c₂₀).val := by
      intro hd
      have h0 : ZMod.castHom hp₁_dvd (ZMod p₁) (c₁₀ + c₂₀) = 0 := by
        rw [← ZMod.natCast_zmod_val (c₁₀ + c₂₀), map_natCast, ZMod.natCast_eq_zero_iff]; exact hd
      simp only [map_add, c₁₀, c₂₀, map_natCast, ZMod.natCast_self, add_zero] at h0
      exact hne ((hp₂.dvd_iff_eq hp₁.ne_one).mp ((ZMod.natCast_eq_zero_iff p₂ p₁).mp h0)).symm
    have hnot2 : ¬ p₂ ∣ (c₁₀ + c₂₀).val := by
      intro hd
      have h0 : ZMod.castHom hp₂_dvd (ZMod p₂) (c₁₀ + c₂₀) = 0 := by
        rw [← ZMod.natCast_zmod_val (c₁₀ + c₂₀), map_natCast, ZMod.natCast_eq_zero_iff]; exact hd
      simp only [map_add, c₁₀, c₂₀, map_natCast, ZMod.natCast_self, zero_add] at h0
      exact hne ((hp₁.dvd_iff_eq hp₂.ne_one).mp ((ZMod.natCast_eq_zero_iff p₁ p₂).mp h0))
    have hcop0 : Nat.Coprime (c₁₀ + c₂₀).val (v₁ m) := by
      generalize (c₁₀ + c₂₀).val = n at hnot1 hnot2 ⊢
      rw [hv₁_eq]
      exact ((hp₁.coprime_iff_not_dvd.mpr hnot1).symm).mul_right
        ((hp₂.coprime_iff_not_dvd.mpr hnot2).symm)
    rw [← ZMod.natCast_zmod_val (c₁₀ + c₂₀)]
    exact (ZMod.isUnit_iff_coprime _ _).mpr hcop0
  apply eq_of_prodCharSum_eq_all_fst hm hD₁' hcard₁' hm₁' hD₂ hcard₂ hm₂ hBaer'
  intro c
  by_cases h1 : p₁ ∣ c.val
  · exact prodCharSum_eq_of_prime_proj hm hp₂ hp₂_dvd hD₁' hcard₁' hm₁' hD₂ hcard₂ hm₂
      hBaer' (hz_proj' hp₂_dvd) (hdiv₂ ▸ h1) 1
  · by_cases h2 : p₂ ∣ c.val
    · exact prodCharSum_eq_of_prime_proj hm hp₁ hp₁_dvd hD₁' hcard₁' hm₁' hD₂ hcard₂ hm₂
        hBaer' (hz_proj' hp₁_dvd) (hdiv₁ ▸ h2) 1
    · have hc_cop : Nat.Coprime c.val (v₁ m) := by
        generalize c.val = n at h1 h2 ⊢
        rw [hv₁_eq]
        exact ((hp₁.coprime_iff_not_dvd.mpr h1).symm).mul_right
          ((hp₂.coprime_iff_not_dvd.mpr h2).symm)
      have hc_unit : IsUnit c := by
        rw [← ZMod.natCast_zmod_val c]
        exact (ZMod.isUnit_iff_coprime _ _).mpr hc_cop
      let k₁ : (ZMod (v₁ m))ˣ := hc_unit.unit * hunit_c₀.unit⁻¹
      obtain ⟨kU, hkU₁, hkU₂⟩ :=
        exists_unit_crt_two (coprime_v₁_v₂ m hm) k₁ (1 : (ZMod (v₂ m))ˣ)
      have hk_cop : Nat.Coprime (kU : ZMod (v₁ m * v₂ m)).val (v₁ m * v₂ m) :=
        (ZMod.isUnit_iff_coprime _ _).mp (by rw [ZMod.natCast_zmod_val]; exact kU.isUnit)
      have hk_mul1 : (((kU : ZMod (v₁ m * v₂ m)).val : ℕ) : ZMod (v₁ m)) * (c₁₀ + c₂₀) = c := by
        have hcast1 : (((kU : ZMod (v₁ m * v₂ m)).val : ℕ) : ZMod (v₁ m)) = (k₁ : ZMod (v₁ m)) := by
          rw [← map_natCast (ZMod.castHom (dvd_mul_right (v₁ m) (v₂ m)) (ZMod (v₁ m))),
            ZMod.natCast_zmod_val, hkU₁]
        rw [hcast1]
        calc (k₁ : ZMod (v₁ m)) * (c₁₀ + c₂₀)
            = (hc_unit.unit : ZMod (v₁ m)) *
                (((hunit_c₀.unit⁻¹ : (ZMod (v₁ m))ˣ) : ZMod (v₁ m)) * (hunit_c₀.unit : ZMod (v₁ m))) := by
              simp only [k₁, Units.val_mul, IsUnit.unit_spec, mul_assoc]
          _ = c := by rw [Units.inv_mul, mul_one]; simp [IsUnit.unit_spec]
      have hk_mul2 : (((kU : ZMod (v₁ m * v₂ m)).val : ℕ) : ZMod (v₂ m)) * 1 = 1 := by
        have hcast2 : (((kU : ZMod (v₁ m * v₂ m)).val : ℕ) : ZMod (v₂ m)) = 1 := by
          rw [← map_natCast (ZMod.castHom (dvd_mul_left (v₂ m) (v₁ m)) (ZMod (v₂ m))),
            ZMod.natCast_zmod_val, hkU₂]; rfl
        rw [hcast2, one_mul]
      have hgal := prodCharSum_eq_of_coprime hk_cop hbase_eq
      rwa [hk_mul1, hk_mul2] at hgal

end SquareOrderPlanes
