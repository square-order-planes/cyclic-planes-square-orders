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

public import FormalConjectures.ErdosProblems.Scratch329
public import FormalConjecturesUtil

/-!
# Sidon Size-4 Perfect Difference Set Non-Embedding (`{0, 1, 3, 11}`)

Formal investigation of whether the size-4 Sidon set `{0, 1, 3, 11}` embeds into a finite
perfect difference set modulo `n > 0` (Erdős Problem #707 follow-up).
-/

@[expose] public section

namespace SidonSize4

open Erdos329 Finset

/-- Distinct naturals smaller than `n` have distinct casts in `ZMod n`. -/
@[category API, AMS 5 11]
lemma natCast_ne_of_lt {n a b : ℕ} (ha : a < n) (hb : b < n) (hne : a ≠ b) :
    (a : ZMod n) ≠ (b : ZMod n) := by
  intro h
  have : NeZero n := ⟨by omega⟩
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
  exact hne hval

/-- Translating a perfect difference set in `ZMod n` preserves `IsZModPDS`. -/
@[category API, AMS 5 11]
lemma isZModPDS_translate {n : ℕ} {B : Finset (ZMod n)} (hB : Scratch329.IsZModPDS B)
    (c : ZMod n) : Scratch329.IsZModPDS (B.image (· + c)) := by
  intro d hd
  obtain ⟨⟨a, b⟩, ⟨ha, hb, hab, hdiff⟩, huniq⟩ := hB d hd
  refine ⟨(a + c, b + c), ?_, ?_⟩
  · refine ⟨mem_image.mpr ⟨a, ha, rfl⟩, mem_image.mpr ⟨b, hb, rfl⟩, ?_, by ring_nf; exact hdiff⟩
    intro heq
    exact hab (add_right_cancel heq)
  · rintro ⟨x, y⟩ ⟨hx, hy, hxy, hxy_diff⟩
    obtain ⟨a', ha', rfl⟩ := mem_image.mp hx
    obtain ⟨b', hb', rfl⟩ := mem_image.mp hy
    have hab' : a' ≠ b' := fun h => hxy (by rw [h])
    have hdiff' : a' - b' = d := by linear_combination hxy_diff
    have hpair : (a', b') = (a, b) := huniq (a', b') ⟨ha', hb', hab', hdiff'⟩
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    rfl

/-- A perfect difference set in `ZMod n` gives injective `Nat.cast` on `D`, so any finite subset
`S ⊆ D` forces `S.card ≤ B.card` for the projected `ZMod n` PDS `B`. -/
@[category API, AMS 5 11]
lemma pds_to_zmodPDS_subset_card {D : Set ℕ} {S : Finset ℕ} {n : ℕ} [NeZero n]
    (hD : IsPerfectDifferenceSet D n) (hsub : (S : Set ℕ) ⊆ D) :
    ∃ B : Finset (ZMod n),
      (∀ a ∈ D, (a : ZMod n) ∈ B) ∧ Scratch329.IsZModPDS B ∧ S.card ≤ B.card := by
  obtain ⟨B, hBD, hB⟩ := Scratch329.pds_to_zmodPDS hD
  refine ⟨B, hBD, hB, ?_⟩
  have hinj : Set.InjOn (fun a : ℕ => (a : ZMod n)) (S : Set ℕ) := by
    intro a ha b hb hab
    by_contra hne
    have hmem : (a, b) ∈ D.offDiag := ⟨hsub ha, hsub hb, hne⟩
    have hnz : ((a : ZMod n) - (b : ZMod n)) ≠ 0 := hD.mapsTo hmem
    exact hnz (sub_eq_zero.mpr hab)
  calc S.card = (S.image (fun a : ℕ => (a : ZMod n))).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ B.card := Finset.card_le_card (by
        intro x hx
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
        exact hBD a (hsub ha))

/-- A nonempty perfect difference set in `ZMod (q ^ 2 + q + 1)` has cardinality `q + 1`. -/
@[category API, AMS 5 11]
lemma zmodPDS_card_eq_succ {q : ℕ} {B : Finset (ZMod (q ^ 2 + q + 1))}
    (hB : Scratch329.IsZModPDS B) (hpos : 1 ≤ B.card) :
    B.card = q + 1 := by
  have : NeZero (q ^ 2 + q + 1) := ⟨by positivity⟩
  have hcard := Scratch329.zmodPDS_card hB
  set k := B.card - 1
  have hBk : B.card = k + 1 := by omega
  rw [hBk] at hcard
  have hsub1 : q ^ 2 + q + 1 - 1 = q ^ 2 + q := Nat.add_sub_cancel _ 1
  rw [hsub1] at hcard
  have hmul : (k + 1) * k = (q + 1) * q := by nlinarith
  nlinarith

/-- Every perfect difference set modulo `n > 0` containing at least one element has modulus
`n = q ^ 2 + q + 1` where `q = |B| - 1`. -/
@[category API, AMS 5 11]
lemma pds_modulus_eq_sq_add_add_one {D : Set ℕ} {n : ℕ} (hn : 0 < n) (hne : D.Nonempty)
    (hD : IsPerfectDifferenceSet D n) :
    ∃ q : ℕ, n = q ^ 2 + q + 1 := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨B, hBD, hB⟩ := Scratch329.pds_to_zmodPDS hD
  obtain ⟨a, ha⟩ := hne
  have hBpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨(a : ZMod n), hBD a ha⟩
  have hcard := Scratch329.zmodPDS_card hB
  refine ⟨B.card - 1, ?_⟩
  set q := B.card - 1
  have hBq : B.card = q + 1 := by omega
  rw [hBq] at hcard
  have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
  nlinarith

/-- Any collision `x₁ - y₁ = x₂ - y₂ ≠ 0` with `x₁, y₁, x₂, y₂ ∈ B` and `x₁ ≠ x₂` contradicts
`IsZModPDS B`. -/
@[category API, AMS 5 11]
lemma isZModPDS_no_collision {n : ℕ} {B : Finset (ZMod n)} (hB : Scratch329.IsZModPDS B)
    {x₁ y₁ x₂ y₂ : ZMod n} (hx₁ : x₁ ∈ B) (hy₁ : y₁ ∈ B) (hx₂ : x₂ ∈ B) (hy₂ : y₂ ∈ B)
    (hdiff : x₁ - y₁ = x₂ - y₂) (hnz : x₁ - y₁ ≠ 0) (hne : x₁ ≠ x₂) : False := by
  have hne1 : x₁ ≠ y₁ := sub_ne_zero.mp hnz
  have hne2 : x₂ ≠ y₂ := sub_ne_zero.mp (hdiff ▸ hnz)
  obtain ⟨_, _, huniq⟩ := hB (x₁ - y₁) hnz
  have h1 := huniq (x₁, y₁) ⟨hx₁, hy₁, hne1, rfl⟩
  have h2 := huniq (x₂, y₂) ⟨hx₂, hy₂, hne2, hdiff.symm⟩
  exact hne (Prod.mk.inj (h1.trans h2.symm)).1

/-! ### Hall's First Multiplier Theorem (Planar Cyclic Case) -/

/-- Any prime dividing `q` is coprime to `q ^ 2 + q + 1`. -/
@[category API, AMS 5 11]
lemma coprime_sq_add_add_one_of_prime_dvd {p q : ℕ} (hp : p.Prime) (hpq : p ∣ q) :
    Nat.Coprime p (q ^ 2 + q + 1) := by
  rw [hp.coprime_iff_not_dvd]
  intro hdvd
  rcases hpq with ⟨k, rfl⟩
  have h1 : p ∣ (p * k) ^ 2 + p * k := by
    refine ⟨p * k ^ 2 + k, ?_⟩
    ring
  have h2 : p ∣ 1 := (Nat.dvd_add_right h1).mp hdvd
  exact hp.not_dvd_one h2

/-- Multiplication by a coprime natural is injective on `ZMod n`. -/
@[category API, AMS 5 11]
lemma mul_left_injective_zmod {t n : ℕ} (hcop : Nat.Coprime t n) :
    Function.Injective (fun x : ZMod n => (t : ZMod n) * x) := by
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime t n).mpr hcop
  intro x₁ x₂ h
  have h' : (u : ZMod n) * x₁ = (u : ZMod n) * x₂ := by simpa [hu] using h
  have := congrArg (fun z : ZMod n => ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * z) h'
  simpa [← mul_assoc] using this

/-- Coefficient of a product of indicator sums in `AddMonoidAlgebra (ZMod p) (ZMod v)`. -/
@[category API, AMS 5 11]
lemma addMonoidAlgebra_sum_single_mul_apply {p v : ℕ} (S₁ S₂ : Finset (ZMod v))
    (f₁ f₂ : ZMod v → ZMod v) (g : ZMod v) :
    (((∑ a ∈ S₁, AddMonoidAlgebra.single (f₁ a) (1 : ZMod p)) *
      (∑ b ∈ S₂, AddMonoidAlgebra.single (f₂ b) (1 : ZMod p))).coeff g) =
      (((S₁ ×ˢ S₂).filter (fun xy => f₁ xy.1 + f₂ xy.2 = g)).card : ZMod p) := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, AddMonoidAlgebra.single_mul_single, one_mul]
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp_rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  rw [← Finset.sum_product']
  rw [Finset.sum_boole]

/-- Modulo a prime `p ∣ q`, every translate `B + g` meets `p * B` in at least `1` point
(in fact `≡ 1 (mod p)` points). -/
@[category API, AMS 5 11]
lemma zmodPDS_prime_multiplier_pos_inter {p q : ℕ} (hp : p.Prime) (hpq : p ∣ q)
    {B : Finset (ZMod (q ^ 2 + q + 1))} (hB : Scratch329.IsZModPDS B) (hcard : B.card = q + 1)
    (g : ZMod (q ^ 2 + q + 1)) :
    1 ≤ ((B.image (fun x => (p : ZMod (q ^ 2 + q + 1)) * x)).filter (fun x => x - g ∈ B)).card := by
  let v := q ^ 2 + q + 1
  have : NeZero v := ⟨by positivity⟩
  have hcop : Nat.Coprime p v := coprime_sq_add_add_one_of_prime_dvd hp hpq
  have hinj : Function.Injective (fun x : ZMod v => (p : ZMod v) * x) :=
    mul_left_injective_zmod hcop
  let R := AddMonoidAlgebra (ZMod p) (ZMod v)
  have hchar : CharP R p := by
    refine charP_of_injective_ringHom
      (f := AddMonoidAlgebra.singleZeroRingHom (R := ZMod p) (M := ZMod v)) ?_ p
    intro a b hab
    have h0 := congrArg (fun f : R => f.coeff 0) hab
    simpa [AddMonoidAlgebra.singleZeroRingHom, AddMonoidAlgebra.coeff_single] using h0
  have : ExpChar R p := .prime hp
  have hq0 : (q : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff q p).mpr hpq
  let D : R := ∑ b ∈ B, AddMonoidAlgebra.single b (1 : ZMod p)
  let Dneg : R := ∑ b ∈ B, AddMonoidAlgebra.single (-b) (1 : ZMod p)
  let Dp : R := ∑ b ∈ B, AddMonoidAlgebra.single ((p : ZMod v) * b) (1 : ZMod p)
  let T : R := ∑ x : ZMod v, AddMonoidAlgebra.single x (1 : ZMod p)
  have hT_apply : ∀ x : ZMod v, T.coeff x = 1 := by
    intro x
    dsimp only [T]
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hDpow : D ^ p = Dp := by
    dsimp only [D, Dp]
    rw [sum_pow_char]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [AddMonoidAlgebra.single_pow, nsmul_eq_mul, one_pow]
  have hDDneg : D * Dneg = T := by
    apply AddMonoidAlgebra.coeff_injective
    ext x
    rw [hT_apply, addMonoidAlgebra_sum_single_mul_apply]
    by_cases hx : x = 0
    · subst hx
      have hfilt : ((B ×ˢ B).filter (fun xy => xy.1 + -xy.2 = 0)).card = B.card := by
        refine Finset.card_bij (fun xy _ => xy.1) ?_ ?_ ?_
        · intro xy hxy; exact (mem_product.mp (mem_filter.mp hxy).1).1
        · intro xy₁ h₁ xy₂ h₂ heq
          have h1' : xy₁.1 = xy₁.2 := by
            have := (mem_filter.mp h₁).2; linear_combination this
          have h2' : xy₂.1 = xy₂.2 := by
            have := (mem_filter.mp h₂).2; linear_combination this
          exact Prod.ext heq (by rw [← h1', ← h2', heq])
        · intro b hb
          exact ⟨(b, b), mem_filter.mpr ⟨mem_product.mpr ⟨hb, hb⟩, by ring⟩, rfl⟩
      rw [hfilt, hcard, Nat.cast_add, Nat.cast_one, hq0, zero_add]
    · obtain ⟨⟨a, b⟩, ⟨ha, hb, _, hdiff⟩, huniq⟩ := hB x hx
      have hfilt : (B ×ˢ B).filter (fun xy => xy.1 + -xy.2 = x) = {(a, b)} := by
        ext ⟨u, w⟩
        simp only [mem_filter, mem_product, mem_singleton]
        constructor
        · rintro ⟨⟨hu, hw⟩, hsub⟩
          have hsub' : u - w = x := by linear_combination hsub
          have hne : u ≠ w := fun h => hx (by rw [← hsub', h, sub_self])
          exact huniq (u, w) ⟨hu, hw, hne, hsub'⟩
        · intro h
          rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          exact ⟨⟨ha, hb⟩, by linear_combination hdiff⟩
      rw [hfilt, card_singleton, Nat.cast_one]
  have hDT : D * T = T := by
    apply AddMonoidAlgebra.coeff_injective
    ext x
    rw [hT_apply, addMonoidAlgebra_sum_single_mul_apply]
    have hfilt : ((B ×ˢ (Finset.univ : Finset (ZMod v))).filter
        (fun xy => xy.1 + xy.2 = x)).card = B.card := by
      refine Finset.card_bij (fun xy _ => xy.1) ?_ ?_ ?_
      · intro xy hxy; exact (mem_product.mp (mem_filter.mp hxy).1).1
      · intro xy₁ h₁ xy₂ h₂ heq
        have h1' := (mem_filter.mp h₁).2
        have h2' := (mem_filter.mp h₂).2
        exact Prod.ext heq (by linear_combination h1' - h2' - heq)
      · intro b hb
        exact ⟨(b, x - b), mem_filter.mpr ⟨mem_product.mpr ⟨hb, mem_univ _⟩, by ring⟩, rfl⟩
    rw [hfilt, hcard, Nat.cast_add, Nat.cast_one, hq0, zero_add]
  have hDpowT : ∀ k : ℕ, D ^ k * T = T := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_assoc, ih, hDT]
  have hDpDneg : Dp * Dneg = T := by
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
    calc Dp * Dneg = D ^ p * Dneg := by rw [← hDpow]
      _ = D ^ (p - 1 + 1) * Dneg := by rw [hp1]
      _ = D ^ (p - 1) * (D * Dneg) := by rw [pow_succ, mul_assoc]
      _ = D ^ (p - 1) * T := by rw [hDDneg]
      _ = T := hDpowT (p - 1)
  have hcoef : (((B ×ˢ B).filter (fun xy => (p : ZMod v) * xy.1 + -xy.2 = g)).card : ZMod p) = 1 := by
    have h := congrArg (fun f : R => f.coeff g) hDpDneg
    rw [hT_apply, addMonoidAlgebra_sum_single_mul_apply] at h
    exact h
  have hbij : ((B ×ˢ B).filter (fun xy => (p : ZMod v) * xy.1 + -xy.2 = g)).card =
      ((B.image (fun x => (p : ZMod v) * x)).filter (fun x => x - g ∈ B)).card := by
    refine Finset.card_bij (fun xy _ => (p : ZMod v) * xy.1) ?_ ?_ ?_
    · intro xy hxy
      have h1 := mem_product.mp (mem_filter.mp hxy).1
      have h2 := (mem_filter.mp hxy).2
      refine mem_filter.mpr ⟨mem_image.mpr ⟨xy.1, h1.1, rfl⟩, ?_⟩
      have hsub : (p : ZMod v) * xy.1 - g = xy.2 := by linear_combination h2
      rw [hsub]; exact h1.2
    · intro xy₁ h₁ xy₂ h₂ heq
      have h1_eq : xy₁.1 = xy₂.1 := hinj heq
      have h1' := (mem_filter.mp h₁).2
      have h2' := (mem_filter.mp h₂).2
      exact Prod.ext h1_eq (by rw [h1_eq] at h1'; linear_combination h2' - h1')
    · intro z hz
      obtain ⟨a, ha, rfl⟩ := mem_image.mp (mem_filter.mp hz).1
      have hb : (p : ZMod v) * a - g ∈ B := (mem_filter.mp hz).2
      exact ⟨(a, (p : ZMod v) * a - g),
        mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, by ring⟩, rfl⟩
  rw [hbij] at hcoef
  by_contra hlt
  have hzero : ((B.image (fun x => (p : ZMod v) * x)).filter (fun x => x - g ∈ B)).card = 0 := by
    exact Nat.eq_zero_of_not_pos (fun hpos => hlt hpos)
  rw [hzero, Nat.cast_zero] at hcoef
  have : Fact p.Prime := ⟨hp⟩
  exact zero_ne_one hcoef

/-- Hall's First Multiplier Theorem (planar cyclic case, Hall 1947): every prime `p ∣ q` is a
multiplier of any perfect difference set `B ⊆ ZMod (q ^ 2 + q + 1)` of size `q + 1`. -/
@[category API, AMS 5 11]
lemma zmodPDS_prime_multiplier {p q : ℕ} (hp : p.Prime) (hpq : p ∣ q) (hq : 0 < q)
    {B : Finset (ZMod (q ^ 2 + q + 1))} (hB : Scratch329.IsZModPDS B) (hcard : B.card = q + 1) :
    ∃ s : ZMod (q ^ 2 + q + 1),
      B.image (fun x => (p : ZMod (q ^ 2 + q + 1)) * x) = B.image (· + s) := by
  let v := q ^ 2 + q + 1
  have : NeZero v := ⟨by positivity⟩
  have hcop : Nat.Coprime p v := coprime_sq_add_add_one_of_prime_dvd hp hpq
  have hinj : Function.Injective (fun x : ZMod v => (p : ZMod v) * x) :=
    mul_left_injective_zmod hcop
  let S : Finset (ZMod v) := B.image (fun x => (p : ZMod v) * x)
  have hScard : S.card = q + 1 := by
    rw [Finset.card_image_of_injective B hinj, hcard]
  let c : ZMod v → ℕ := fun g => (S.filter (fun x => x - g ∈ B)).card
  have hc_pos : ∀ g : ZMod v, 1 ≤ c g := fun g =>
    zmodPDS_prime_multiplier_pos_inter hp hpq hB hcard g
  have hsum_c : ∑ g : ZMod v, c g = (q + 1) ^ 2 := by
    have h1 : ∀ g : ZMod v, c g = ∑ x ∈ S, if x - g ∈ B then 1 else 0 := fun g => by
      simp [c, Finset.sum_boole]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ x ∈ S, (∑ g : ZMod v, if x - g ∈ B then (1 : ℕ) else 0) = q + 1 := by
      intro x _
      rw [Finset.sum_boole, Nat.cast_id]
      change (Scratch329.linesThrough B x).card = q + 1
      rw [Scratch329.card_linesThrough, hcard]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, hScard, sq]
  have hsum_c2 : ∑ g : ZMod v, c g ^ 2 = (q + 1) * (2 * q + 1) := by
    have h1 : ∀ g : ZMod v, c g ^ 2 =
        ∑ xy ∈ S ×ˢ S, if xy.1 - g ∈ B ∧ xy.2 - g ∈ B then 1 else 0 := by
      intro g
      rw [sq, ← Finset.card_product]
      have hprod : (S.filter (fun x => x - g ∈ B)) ×ˢ (S.filter (fun y => y - g ∈ B)) =
          (S ×ˢ S).filter (fun xy => xy.1 - g ∈ B ∧ xy.2 - g ∈ B) := by
        ext ⟨x, y⟩
        simp only [mem_product, mem_filter]
        tauto
      rw [hprod, Finset.sum_boole, Nat.cast_id]
    simp_rw [h1]
    rw [Finset.sum_comm, Finset.sum_product]
    have hinner : ∀ x ∈ S,
        (∑ y ∈ S, ∑ g : ZMod v, if x - g ∈ B ∧ y - g ∈ B then (1 : ℕ) else 0) = 2 * q + 1 := by
      intro x hx
      rw [← Finset.add_sum_erase S _ hx]
      have hdiag : (∑ g : ZMod v, if x - g ∈ B ∧ x - g ∈ B then (1 : ℕ) else 0) = q + 1 := by
        simp_rw [and_self]
        rw [Finset.sum_boole, Nat.cast_id]
        change (Scratch329.linesThrough B x).card = q + 1
        rw [Scratch329.card_linesThrough, hcard]
      have hoff : ∀ y ∈ S.erase x,
          (∑ g : ZMod v, if x - g ∈ B ∧ y - g ∈ B then (1 : ℕ) else 0) = 1 := by
        intro y hy
        have hxy : x ≠ y := (mem_erase.mp hy).1.symm
        obtain ⟨t, ht, huniq⟩ := Scratch329.zmodPDS_unique_line hB hxy
        rw [Finset.sum_boole, Nat.cast_id]
        have hfilt : (Finset.univ.filter (fun g : ZMod v => x - g ∈ B ∧ y - g ∈ B)) = {t} := by
          ext g
          simp only [mem_filter, mem_univ, true_and, mem_singleton]
          exact ⟨fun hg => huniq g hg, fun h => h ▸ ht⟩
        rw [hfilt, card_singleton]
      rw [hdiag, Finset.sum_congr rfl hoff, Finset.sum_const, smul_eq_mul, mul_one,
        card_erase_of_mem hx, hScard]
      omega
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hScard]
  let a : ZMod v → ℕ := fun g => c g - 1
  have hca : ∀ g : ZMod v, c g = a g + 1 := fun g => by
    have := hc_pos g; dsimp [a]; omega
  have hsum_a : ∑ g : ZMod v, a g = q := by
    have h := hsum_c
    simp_rw [hca, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      smul_eq_mul, mul_one] at h
    dsimp [v] at h
    nlinarith
  have hsum_a2 : ∑ g : ZMod v, a g ^ 2 = q ^ 2 := by
    have h := hsum_c2
    have hsq : ∀ g : ZMod v, c g ^ 2 = a g ^ 2 + 2 * a g + 1 := fun g => by
      rw [hca g]; ring
    simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      ZMod.card, smul_eq_mul, mul_one, hsum_a] at h
    dsimp [v] at h
    nlinarith
  have ha_le : ∀ g : ZMod v, a g ≤ q := fun g => by
    rw [← hsum_a]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ g)
  have hsum_prod : ∑ g : ZMod v, a g * (q - a g) = 0 := by
    have hadd : ∑ g : ZMod v, (a g * (q - a g) + a g ^ 2) = q ^ 2 := by
      have hterm : ∀ g : ZMod v, a g * (q - a g) + a g ^ 2 = q * a g := fun g => by
        have hle := ha_le g
        zify [hle]; ring
      simp_rw [hterm, ← Finset.mul_sum, hsum_a, sq]
    rw [Finset.sum_add_distrib, hsum_a2] at hadd
    omega
  have hex : ∃ s : ZMod v, a s ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ g : ZMod v, a g = 0 := Finset.sum_eq_zero fun g _ => hall g
    omega
  obtain ⟨s, hs⟩ := hex
  have hs0 : a s * (q - a s) = 0 :=
    (Finset.sum_eq_zero_iff.mp hsum_prod) s (mem_univ s)
  have has : a s = q := by
    rcases mul_eq_zero.mp hs0 with h0 | hsub
    · exact absurd h0 hs
    · have := ha_le s; omega
  have hcs : c s = S.card := by
    rw [hca s, has, hScard]
  have hsub : S ⊆ B.image (· + s) := by
    have hfeq : S.filter (fun x => x - s ∈ B) = S :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ S) (by rw [← hcs])
    intro x hx
    have hx' : x ∈ S.filter (fun x => x - s ∈ B) := by rwa [hfeq]
    have hxs : x - s ∈ B := (mem_filter.mp hx').2
    exact mem_image.mpr ⟨x - s, hxs, by ring⟩
  refine ⟨s, Finset.eq_of_subset_of_card_le hsub ?_⟩
  rw [Finset.card_image_of_injective B (add_left_injective s), hcard, hScard]

/-- Every perfect difference set `B ⊆ ZMod (q ^ 2 + q + 1)` of size `q + 1` (`q > 0`) admits a
canonical translate `B₀ = B + c` fixed by every prime `p ∣ q` and by `q` itself. -/
@[category API, AMS 5 11]
lemma zmodPDS_canonical_translate {q : ℕ} (hq : 0 < q) {B : Finset (ZMod (q ^ 2 + q + 1))}
    (hB : Scratch329.IsZModPDS B) (hcard : B.card = q + 1) :
    ∃ c : ZMod (q ^ 2 + q + 1),
      let B₀ := B.image (· + c)
      Scratch329.IsZModPDS B₀ ∧
      B₀.card = q + 1 ∧
      (∀ p : ℕ, p.Prime → p ∣ q → ∀ x ∈ B₀, (p : ZMod (q ^ 2 + q + 1)) * x ∈ B₀) ∧
      (∀ x ∈ B₀, (q : ZMod (q ^ 2 + q + 1)) * x ∈ B₀) := by
  let v := q ^ 2 + q + 1
  have hv' : (q : ZMod v) ^ 2 + (q : ZMod v) + 1 = 0 := by
    exact_mod_cast ZMod.natCast_self v
  have hqinv : (-(q : ZMod v)) * ((q : ZMod v) + 1) = 1 := by
    linear_combination -hv'
  let c : ZMod v := (q : ZMod v) * (∑ b ∈ B, b)
  let B₀ : Finset (ZMod v) := B.image (· + c)
  have hB₀ : Scratch329.IsZModPDS B₀ := isZModPDS_translate hB c
  have hB₀card : B₀.card = q + 1 := by
    rw [Finset.card_image_of_injective B (add_left_injective c), hcard]
  have hsum0 : ∑ x ∈ B₀, x = 0 := by
    dsimp only [B₀]
    rw [Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    dsimp only [c]
    push_cast
    linear_combination (∑ b ∈ B, b) * hv'
  have hprime : ∀ p : ℕ, p.Prime → p ∣ q → ∀ x ∈ B₀, (p : ZMod v) * x ∈ B₀ := by
    intro p hp hpq
    obtain ⟨s, hs⟩ := zmodPDS_prime_multiplier hp hpq hq hB₀ hB₀card
    have hcop : Nat.Coprime p v := coprime_sq_add_add_one_of_prime_dvd hp hpq
    have hinj : Function.Injective (fun x : ZMod v => (p : ZMod v) * x) :=
      mul_left_injective_zmod hcop
    have hmul : ((q : ZMod v) + 1) * s = 0 := by
      have h1 : ∑ x ∈ B₀.image (fun x => (p : ZMod v) * x), x = 0 := by
        rw [Finset.sum_image (fun _ _ _ _ h => hinj h), ← Finset.mul_sum, hsum0, mul_zero]
      have h2 : ∑ x ∈ B₀.image (· + s), x = ((q : ZMod v) + 1) * s := by
        rw [Finset.sum_image (fun _ _ _ _ h => add_right_cancel h),
          Finset.sum_add_distrib, hsum0, zero_add, Finset.sum_const, nsmul_eq_mul, hB₀card]
        simp [Nat.cast_add, Nat.cast_one]
      have h3 := congrArg (fun S : Finset (ZMod v) => ∑ x ∈ S, x) hs
      rw [h1, h2] at h3
      exact h3.symm
    have hs0 : s = 0 := by
      calc s = 1 * s := (one_mul s).symm
        _ = (-(q : ZMod v) * ((q : ZMod v) + 1)) * s := by rw [hqinv]
        _ = -(q : ZMod v) * (((q : ZMod v) + 1) * s) := by ring
        _ = 0 := by rw [hmul, mul_zero]
    rw [hs0] at hs
    have hfix : B₀.image (fun x => (p : ZMod v) * x) = B₀ := by
      simpa using hs
    intro x hx
    rw [← hfix]
    exact mem_image.mpr ⟨x, hx, rfl⟩
  have hdvd_fix : ∀ m : ℕ, 0 < m → m ∣ q → ∀ x ∈ B₀, (m : ZMod v) * x ∈ B₀ := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm hmq x hx
      by_cases hm1 : m = 1
      · subst hm1; simpa using hx
      · have hp : m.minFac.Prime := Nat.minFac_prime hm1
        have hpm : m.minFac ∣ m := Nat.minFac_dvd m
        have hpq : m.minFac ∣ q := hpm.trans hmq
        let r := m / m.minFac
        have hmr : m.minFac * r = m := Nat.mul_div_cancel' hpm
        have hr_pos : 0 < r := Nat.pos_of_ne_zero (fun h0 => by
          rw [h0, mul_zero] at hmr; omega)
        have hr_lt : r < m := Nat.div_lt_self hm hp.one_lt
        have hrq : r ∣ q := dvd_trans ⟨m.minFac, by rw [mul_comm, hmr]⟩ hmq
        have hrx : (r : ZMod v) * x ∈ B₀ := ih r hr_lt hr_pos hrq x hx
        have hprx := hprime m.minFac hp hpq _ hrx
        have hcast : ((m.minFac : ZMod v) * ((r : ZMod v) * x)) = (m : ZMod v) * x := by
          rw [← mul_assoc, ← Nat.cast_mul, hmr]
        rwa [hcast] at hprx
  exact ⟨c, hB₀, hB₀card, hprime, hdvd_fix q hq dvd_rfl⟩

section LockedTheorems
set_option linter.style.category_attribute false

/-- Goal 1a: no perfect difference set of even order contains `{0, 1, 3, 11}`. -/
@[category research open, AMS 5 11]
theorem not_embeds_0_1_3_11_even_order (q : ℕ) (hq : Even q) (D : Set ℕ)
    (hsub : (({0, 1, 3, 11} : Finset ℕ) : Set ℕ) ⊆ D) :
    ¬ IsPerfectDifferenceSet D (q ^ 2 + q + 1) := by
  intro hD
  set v := q ^ 2 + q + 1
  have : NeZero v := ⟨by positivity⟩
  obtain ⟨B, hBD, hB, hcard4⟩ := pds_to_zmodPDS_subset_card hD hsub
  have hS4 : (({0, 1, 3, 11} : Finset ℕ)).card = 4 := by decide
  rw [hS4] at hcard4
  have hBq : B.card = q + 1 := zmodPDS_card_eq_succ hB (by omega)
  have hq4 : 4 ≤ q := by
    rcases hq with ⟨k, hk⟩
    omega
  have hv21 : 21 ≤ v := by
    dsimp [v]
    nlinarith
  -- Translate `B` by `+1` so `{1, 2, 4, 12} ⊆ B'`.
  let B' : Finset (ZMod v) := B.image (· + 1)
  have hB' : Scratch329.IsZModPDS B' := isZModPDS_translate hB 1
  have hB'card : B'.card = q + 1 := by
    rw [Finset.card_image_of_injective B (add_left_injective 1), hBq]
  have hmemB : ∀ a ∈ ({0, 1, 3, 11} : Finset ℕ), ((a : ZMod v) + 1) ∈ B' := by
    intro a ha
    exact mem_image.mpr ⟨(a : ZMod v), hBD a (hsub ha), rfl⟩
  have h1 : (1 : ZMod v) ∈ B' := by simpa using hmemB 0 (by decide)
  have h2 : (2 : ZMod v) ∈ B' := by
    have := hmemB 1 (by decide)
    norm_num at this; exact this
  have h4 : (4 : ZMod v) ∈ B' := by
    have := hmemB 3 (by decide)
    norm_num at this; exact this
  have h12 : (12 : ZMod v) ∈ B' := by
    have := hmemB 11 (by decide)
    norm_num at this; exact this
  -- On line `0`, both `1` and `2` are distinct absolute points (`1, 2, 4 ∈ B'`),
  -- so `(lineAbsPts B' 0).card ≥ 2`.
  have h1_abs : (1 : ZMod v) ∈ Scratch329.lineAbsPts B' 0 := by
    refine mem_filter.mpr ⟨mem_univ _, by simpa using h1, ?_⟩
    simpa using h2
  have h2_abs : (2 : ZMod v) ∈ Scratch329.lineAbsPts B' 0 := by
    refine mem_filter.mpr ⟨mem_univ _, by simpa using h2, ?_⟩
    convert h4 using 1; ring
  have h12_ne : (1 : ZMod v) ≠ 2 := by
    simpa using natCast_ne_of_lt (n := v) (a := 1) (b := 2) (by omega) (by omega) (by omega)
  have hge2 : 2 ≤ (Scratch329.lineAbsPts B' 0).card := by
    have hpair : ({(1 : ZMod v), 2} : Finset (ZMod v)) ⊆ Scratch329.lineAbsPts B' 0 := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h1_abs
      · exact h2_abs
    calc 2 = ({(1 : ZMod v), 2} : Finset (ZMod v)).card := (card_pair h12_ne).symm
      _ ≤ (Scratch329.lineAbsPts B' 0).card := card_le_card hpair
  -- Since `|B'| - 1 = q` is even, `4 ∈ B'` cannot be non-absolute, so `8 = 2 * 4 ∈ B'`.
  have h8 : (8 : ZMod v) ∈ B' := by
    by_contra h8_not
    have h4_nonabs : 2 * (4 : ZMod v) ∉ B' := by
      intro h
      exact h8_not (by convert h using 1; ring)
    have h4_on_0 : (4 : ZMod v) - 0 ∈ B' := by simpa using h4
    have heven' : Even (B'.card - 1) := by
      rw [hB'card, Nat.add_sub_cancel]
      exact hq
    have hcard1 := Scratch329.zmodPDS_even_order_nonAbs_line_abs_card hB' heven' h4_nonabs h4_on_0
    omega
  -- Collision: `12 - 8 = 4 = 8 - 4` in `ZMod v`.
  have h4_nz : (12 : ZMod v) - 8 ≠ 0 := by
    have h : (4 : ZMod v) ≠ 0 := by
      simpa using natCast_ne_of_lt (n := v) (a := 4) (b := 0) (by omega) (by omega) (by omega)
    intro heq
    exact h (by linear_combination heq)
  have h12_ne_8 : (12 : ZMod v) ≠ 8 := by
    simpa using natCast_ne_of_lt (n := v) (a := 12) (b := 8) (by omega) (by omega) (by omega)
  exact isZModPDS_no_collision hB' h12 h8 h8 h4 (by ring) h4_nz h12_ne_8

end LockedTheorems

/-! ### Unconditional Odd-Order Multiplier Theorems, Small Orders, and Singer Theorem -/

section UnconditionalOddAndSingerResults

/-- A finite set admitting a fixed-point-free permutation of order 3 has cardinality
divisible by 3. -/
@[category API, AMS 5 11]
lemma three_dvd_card_of_order_three_fpf {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → α) (hmem : ∀ x ∈ S, f x ∈ S) (hord : ∀ x ∈ S, f (f (f x)) = x)
    (hfpf : ∀ x ∈ S, f x ≠ x) : 3 ∣ S.card := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ m ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨0, by simp [← hn]⟩
    · have hfx : f x ∈ S := hmem x hx
      have hffx : f (f x) ∈ S := hmem (f x) hfx
      have hne1 : f x ≠ x := hfpf x hx
      have hne2 : f (f x) ≠ f x := hfpf (f x) hfx
      have hne3 : f (f x) ≠ x := by
        intro h
        have := congrArg f h
        rw [hord x hx] at this
        exact hne1 this.symm
      let S' := ((S.erase x).erase (f x)).erase (f (f x))
      have hfx1 : f x ∈ S.erase x := mem_erase.mpr ⟨hne1, hfx⟩
      have hffx2 : f (f x) ∈ (S.erase x).erase (f x) :=
        mem_erase.mpr ⟨hne2, mem_erase.mpr ⟨hne3, hffx⟩⟩
      have hcard : S'.card + 3 = S.card := by
        have c1 : S'.card + 1 = ((S.erase x).erase (f x)).card := card_erase_add_one hffx2
        have c2 : ((S.erase x).erase (f x)).card + 1 = (S.erase x).card := card_erase_add_one hfx1
        have c3 : (S.erase x).card + 1 = S.card := card_erase_add_one hx
        omega
      have hsub : S' ⊆ S :=
        ((erase_subset _ _).trans (erase_subset _ _)).trans (erase_subset _ _)
      have hmem' : ∀ y ∈ S', f y ∈ S' := by
        intro y hy
        have hy_ffx : y ≠ f (f x) := (mem_erase.mp hy).1
        have hy2 := (mem_erase.mp hy).2
        have hy_fx : y ≠ f x := (mem_erase.mp hy2).1
        have hy1 := (mem_erase.mp hy2).2
        have hy_x : y ≠ x := (mem_erase.mp hy1).1
        have hyS : y ∈ S := (mem_erase.mp hy1).2
        refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hmem y hyS⟩⟩⟩
        · intro h
          have := congrArg (fun z => f (f z)) h
          rw [hord y hyS, hord (f x) hfx] at this
          exact hy_fx this
        · intro h
          have := congrArg (fun z => f (f z)) h
          rw [hord y hyS, hord x hx] at this
          exact hy_x this
        · intro h
          have := congrArg (fun z => f (f z)) h
          rw [hord y hyS] at this
          exact hy_ffx this
      have hdvd' : 3 ∣ S'.card :=
        ih S'.card (by omega) S' hmem' (fun y hy => hord y (hsub hy))
          (fun y hy => hfpf y (hsub hy)) rfl
      rcases hdvd' with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩

/-- For every natural `q`, `q ^ 2 + q + 1` is odd. -/
@[category API, AMS 5 11]
lemma odd_sq_add_add_one (q : ℕ) : Odd (q ^ 2 + q + 1) := by
  rcases Nat.even_or_odd q with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨2 * k ^ 2 + k, ?_⟩; subst hk; ring
  · refine ⟨2 * k ^ 2 + 3 * k + 1, ?_⟩; subst hk; ring

/-- For every natural `q`, `5` is coprime to `q ^ 2 + q + 1`. -/
@[category API, AMS 5 11]
lemma coprime_five_sq_add_add_one (q : ℕ) : Nat.Coprime 5 (q ^ 2 + q + 1) := by
  rw [Nat.prime_five.coprime_iff_not_dvd]
  intro hdvd
  have h0 : (q ^ 2 + q + 1) % 5 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hmod : (q ^ 2 + q + 1) % 5 = ((q % 5) ^ 2 + q % 5 + 1) % 5 := by
    simp [Nat.add_mod, Nat.pow_mod]
  rw [h0] at hmod
  have hlt : q % 5 < 5 := Nat.mod_lt q (by omega)
  have hcases : q % 5 = 0 ∨ q % 5 = 1 ∨ q % 5 = 2 ∨ q % 5 = 3 ∨ q % 5 = 4 := by omega
  rcases hcases with h | h | h | h | h <;> rw [h] at hmod <;> norm_num at hmod

/-- Unconditional odd-order family (`3 ∣ q`): no perfect difference set modulo `q ^ 2 + q + 1`
with `3 ∣ q` contains `{0, 1, 3, 11}`. -/
@[category research solved, AMS 5 11]
theorem not_embeds_0_1_3_11_of_three_dvd (q : ℕ) (hq : 3 ∣ q) (D : Set ℕ)
    (hsub : (({0, 1, 3, 11} : Finset ℕ) : Set ℕ) ⊆ D) :
    ¬ IsPerfectDifferenceSet D (q ^ 2 + q + 1) := by
  rcases Nat.even_or_odd q with heven | hodd
  · exact not_embeds_0_1_3_11_even_order q heven D hsub
  · intro hD
    let v := q ^ 2 + q + 1
    have : NeZero v := ⟨by positivity⟩
    have hq3 : 3 ≤ q := by
      rcases hq with ⟨k, rfl⟩
      rcases hodd with ⟨m, hm⟩
      omega
    have hv13 : 13 ≤ v := by dsimp [v]; nlinarith
    obtain ⟨B, hBD, hB, hcard4⟩ := pds_to_zmodPDS_subset_card hD hsub
    have hBq : B.card = q + 1 := zmodPDS_card_eq_succ hB (by
      have hS4 : (({0, 1, 3, 11} : Finset ℕ)).card = 4 := by decide
      omega)
    obtain ⟨c, hB₀, _, hprime, _⟩ := zmodPDS_canonical_translate (by omega) hB hBq
    let B₀ := B.image (· + c)
    have hmem : ∀ a ∈ ({0, 1, 3, 11} : Finset ℕ), ((a : ZMod v) + c) ∈ B₀ := fun a ha =>
      mem_image.mpr ⟨(a : ZMod v), hBD a (hsub ha), rfl⟩
    have hc : c ∈ B₀ := by simpa using hmem 0 (by decide)
    have hc1 : (1 : ZMod v) + c ∈ B₀ := by simpa using hmem 1 (by decide)
    have hc3 : (3 : ZMod v) + c ∈ B₀ := by simpa using hmem 3 (by decide)
    have hc11 : (11 : ZMod v) + c ∈ B₀ := by simpa using hmem 11 (by decide)
    have h3fix : ∀ x ∈ B₀, (3 : ZMod v) * x ∈ B₀ := hprime 3 Nat.prime_three hq
    have h3c : (3 : ZMod v) * c ∈ B₀ := h3fix c hc
    have h3c1 : (3 : ZMod v) * ((1 : ZMod v) + c) ∈ B₀ := h3fix _ hc1
    -- Pin `c = 0` via `3*(1 + c) - 3*c = 3 = (3 + c) - c`.
    have hc0 : c = 0 := by
      have h3eq : (3 : ZMod v) * ((1 : ZMod v) + c) = (3 : ZMod v) + c := by
        by_contra hne
        have h3nz : (3 : ZMod v) * ((1 : ZMod v) + c) - (3 : ZMod v) * c ≠ 0 := by
          have h : (3 : ZMod v) ≠ 0 := by
            simpa using natCast_ne_of_lt (n := v) (a := 3) (b := 0) (by omega) (by omega) (by omega)
          intro heq; exact h (by linear_combination heq)
        exact isZModPDS_no_collision hB₀ h3c1 h3c hc3 hc (by ring) h3nz hne
      have h2c : (2 : ZMod v) * c = 0 := by linear_combination h3eq
      have hinj2 : Function.Injective (fun x : ZMod v => (2 : ZMod v) * x) :=
        mul_left_injective_zmod (Nat.coprime_two_left.mpr (odd_sq_add_add_one q))
      exact hinj2 (by simpa using h2c)
    rw [hc0, add_zero] at hc1 hc3 hc11
    have h9 : (9 : ZMod v) ∈ B₀ := by
      have := h3fix 3 hc3
      convert this using 1; ring
    -- Collision: `11 - 9 = 2 = 3 - 1`.
    have h2nz : (11 : ZMod v) - 9 ≠ 0 := by
      have h : (2 : ZMod v) ≠ 0 := by
        simpa using natCast_ne_of_lt (n := v) (a := 2) (b := 0) (by omega) (by omega) (by omega)
      intro heq; exact h (by linear_combination heq)
    have h11ne3 : (11 : ZMod v) ≠ 3 := by
      simpa using natCast_ne_of_lt (n := v) (a := 11) (b := 3) (by omega) (by omega) (by omega)
    exact isZModPDS_no_collision hB₀ hc11 h9 hc3 hc1 (by ring) h2nz h11ne3

/-- Unconditional odd-order family (`5 ∣ q`): no perfect difference set modulo `q ^ 2 + q + 1`
with `5 ∣ q` contains `{0, 1, 3, 11}`. -/
@[category research solved, AMS 5 11]
theorem not_embeds_0_1_3_11_of_five_dvd (q : ℕ) (hq : 5 ∣ q) (D : Set ℕ)
    (hsub : (({0, 1, 3, 11} : Finset ℕ) : Set ℕ) ⊆ D) :
    ¬ IsPerfectDifferenceSet D (q ^ 2 + q + 1) := by
  rcases Nat.even_or_odd q with heven | hodd
  · exact not_embeds_0_1_3_11_even_order q heven D hsub
  · intro hD
    let v := q ^ 2 + q + 1
    have : NeZero v := ⟨by positivity⟩
    have hq5 : 5 ≤ q := by
      rcases hq with ⟨k, rfl⟩
      rcases hodd with ⟨m, hm⟩
      omega
    have hv31 : 31 ≤ v := by dsimp [v]; nlinarith
    obtain ⟨B, hBD, hB, hcard4⟩ := pds_to_zmodPDS_subset_card hD hsub
    have hBq : B.card = q + 1 := zmodPDS_card_eq_succ hB (by
      have hS4 : (({0, 1, 3, 11} : Finset ℕ)).card = 4 := by decide
      omega)
    obtain ⟨c, hB₀, _, hprime, hqfix⟩ := zmodPDS_canonical_translate (by omega) hB hBq
    let B₀ := B.image (· + c)
    have hmem : ∀ a ∈ ({0, 1, 3, 11} : Finset ℕ), ((a : ZMod v) + c) ∈ B₀ := fun a ha =>
      mem_image.mpr ⟨(a : ZMod v), hBD a (hsub ha), rfl⟩
    have hc : c ∈ B₀ := by simpa using hmem 0 (by decide)
    have hc1 : (1 : ZMod v) + c ∈ B₀ := by simpa using hmem 1 (by decide)
    have hc3 : (3 : ZMod v) + c ∈ B₀ := by simpa using hmem 3 (by decide)
    have hc11 : (11 : ZMod v) + c ∈ B₀ := by simpa using hmem 11 (by decide)
    have h5fix : ∀ x ∈ B₀, (5 : ZMod v) * x ∈ B₀ := hprime 5 Nat.prime_five hq
    have h5c1 : (5 : ZMod v) * ((1 : ZMod v) + c) ∈ B₀ := h5fix _ hc1
    have h5c3 : (5 : ZMod v) * ((3 : ZMod v) + c) ∈ B₀ := h5fix _ hc3
    -- Pin `c = -1` via `5*(3 + c) - 5*(1 + c) = 10 = (11 + c) - (1 + c)`.
    have hcm1 : c = -1 := by
      have h5eq : (5 : ZMod v) * ((3 : ZMod v) + c) = (11 : ZMod v) + c := by
        by_contra hne
        have h10nz : (5 : ZMod v) * ((3 : ZMod v) + c) - (5 : ZMod v) * ((1 : ZMod v) + c) ≠ 0 := by
          have h : (10 : ZMod v) ≠ 0 := by
            simpa using natCast_ne_of_lt (n := v) (a := 10) (b := 0) (by omega) (by omega) (by omega)
          intro heq; exact h (by linear_combination heq)
        exact isZModPDS_no_collision hB₀ h5c3 h5c1 hc11 hc1 (by ring) h10nz hne
      have h4c1 : (4 : ZMod v) * (c + 1) = 0 := by linear_combination h5eq
      have hcop2 : Nat.Coprime 2 v := Nat.coprime_two_left.mpr (odd_sq_add_add_one q)
      have hcop4 : Nat.Coprime 4 v := by simpa using hcop2.mul_left hcop2
      have hc1_0 : c + 1 = 0 :=
        mul_left_injective_zmod hcop4 (by simpa using h4c1)
      linear_combination hc1_0
    have hm1 : (-1 : ZMod v) ∈ B₀ := by rwa [hcm1] at hc
    have h2 : (2 : ZMod v) ∈ B₀ := by
      rw [hcm1] at hc3
      convert hc3 using 1; ring
    -- Apply the multiplier `q`: `-q, -q^2, 2*q ∈ B₀` collide via `(-q^2) - (-q) = 2*q - (-1)`.
    have hmq : -(q : ZMod v) ∈ B₀ := by
      have := hqfix (-1) hm1; convert this using 1; ring
    have hmq2 : -((q : ZMod v) ^ 2) ∈ B₀ := by
      have := hqfix (-(q : ZMod v)) hmq; convert this using 1; ring
    have h2q : (2 : ZMod v) * (q : ZMod v) ∈ B₀ := by
      have := hqfix 2 h2; convert this using 1; ring
    have hv' : (q : ZMod v) ^ 2 + (q : ZMod v) + 1 = 0 := by
      exact_mod_cast ZMod.natCast_self v
    have hdiff : -((q : ZMod v) ^ 2) - -(q : ZMod v) = (2 : ZMod v) * (q : ZMod v) - (-1) := by
      linear_combination -hv'
    have hnz : -((q : ZMod v) ^ 2) - -(q : ZMod v) ≠ 0 := by
      rw [hdiff]
      have hlt : 2 * q + 1 < v := by dsimp [v]; nlinarith
      have hcast : ((2 * q + 1 : ℕ) : ZMod v) ≠ (0 : ZMod v) := by
        simpa using natCast_ne_of_lt (n := v) (a := 2 * q + 1) (b := 0) hlt (by omega) (by omega)
      intro heq
      apply hcast
      push_cast
      linear_combination heq
    have hne : -((q : ZMod v) ^ 2) ≠ (2 : ZMod v) * (q : ZMod v) := by
      have hlt : q - 1 < v := by
        have hsq : q ≤ q ^ 2 := Nat.le_self_pow (by omega) q
        dsimp [v]; omega
      have hcast : ((q - 1 : ℕ) : ZMod v) ≠ (0 : ZMod v) := by
        simpa using natCast_ne_of_lt (n := v) (a := q - 1) (b := 0) hlt (by omega) (by omega)
      intro heq
      apply hcast
      have hq1 : ((q - 1 : ℕ) : ZMod v) = (q : ZMod v) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hq1]
      linear_combination -heq - hv'
    exact isZModPDS_no_collision hB₀ hmq2 hmq h2q hm1 hdiff hnz hne

/-- Unconditional odd-order family (`11 ∣ q`): no perfect difference set modulo `q ^ 2 + q + 1`
with `11 ∣ q` contains `{0, 1, 3, 11}`. -/
@[category research solved, AMS 5 11]
theorem not_embeds_0_1_3_11_of_eleven_dvd (q : ℕ) (hq : 11 ∣ q) (D : Set ℕ)
    (hsub : (({0, 1, 3, 11} : Finset ℕ) : Set ℕ) ⊆ D) :
    ¬ IsPerfectDifferenceSet D (q ^ 2 + q + 1) := by
  rcases Nat.even_or_odd q with heven | hodd
  · exact not_embeds_0_1_3_11_even_order q heven D hsub
  · by_cases h3 : 3 ∣ q
    · exact not_embeds_0_1_3_11_of_three_dvd q h3 D hsub
    · intro hD
      let v := q ^ 2 + q + 1
      have : NeZero v := ⟨by positivity⟩
      have hq11 : 11 ≤ q := by
        rcases hq with ⟨k, rfl⟩
        rcases hodd with ⟨m, hm⟩
        omega
      have hv133 : 133 ≤ v := by dsimp [v]; nlinarith
      obtain ⟨B, hBD, hB, hcard4⟩ := pds_to_zmodPDS_subset_card hD hsub
      have hBq : B.card = q + 1 := zmodPDS_card_eq_succ hB (by
        have hS4 : (({0, 1, 3, 11} : Finset ℕ)).card = 4 := by decide
        omega)
      obtain ⟨c, hB₀, hB₀card, hprime, hqfix⟩ := zmodPDS_canonical_translate (by omega) hB hBq
      let B₀ := B.image (· + c)
      have hmem : ∀ a ∈ ({0, 1, 3, 11} : Finset ℕ), ((a : ZMod v) + c) ∈ B₀ := fun a ha =>
        mem_image.mpr ⟨(a : ZMod v), hBD a (hsub ha), rfl⟩
      have hc : c ∈ B₀ := by simpa using hmem 0 (by decide)
      have hc1 : (1 : ZMod v) + c ∈ B₀ := by simpa using hmem 1 (by decide)
      have hc11 : (11 : ZMod v) + c ∈ B₀ := by simpa using hmem 11 (by decide)
      have h11fix : ∀ x ∈ B₀, (11 : ZMod v) * x ∈ B₀ := hprime 11 (by decide) hq
      have h11c : (11 : ZMod v) * c ∈ B₀ := h11fix c hc
      have h11c1 : (11 : ZMod v) * ((1 : ZMod v) + c) ∈ B₀ := h11fix _ hc1
      -- Pin `c = 0` via `11*(1 + c) - 11*c = 11 = (11 + c) - c` and `gcd(10, v) = 1`.
      have hc0 : c = 0 := by
        have h11eq : (11 : ZMod v) * ((1 : ZMod v) + c) = (11 : ZMod v) + c := by
          by_contra hne
          have h11nz : (11 : ZMod v) * ((1 : ZMod v) + c) - (11 : ZMod v) * c ≠ 0 := by
            have h : (11 : ZMod v) ≠ 0 := by
              simpa using natCast_ne_of_lt (n := v) (a := 11) (b := 0) (by omega) (by omega) (by omega)
            intro heq; exact h (by linear_combination heq)
          exact isZModPDS_no_collision hB₀ h11c1 h11c hc11 hc (by ring) h11nz hne
        have h10c : (10 : ZMod v) * c = 0 := by linear_combination h11eq
        have hcop10 : Nat.Coprime 10 v := by
          have h2 : Nat.Coprime 2 v := Nat.coprime_two_left.mpr (odd_sq_add_add_one q)
          have h5 : Nat.Coprime 5 v := coprime_five_sq_add_add_one q
          simpa using h2.mul_left h5
        exact mul_left_injective_zmod hcop10 (by simpa using h10c)
      have h0 : (0 : ZMod v) ∈ B₀ := by rwa [hc0] at hc
      have hv' : (q : ZMod v) ^ 2 + (q : ZMod v) + 1 = 0 := by
        exact_mod_cast ZMod.natCast_self v
      have hq3 : (q : ZMod v) ^ 3 = 1 := by
        linear_combination ((q : ZMod v) - 1) * hv'
      -- Partition `B₀` into fixed points `F` and non-fixed points `N` of `x ↦ q * x`.
      let F := B₀.filter (fun x : ZMod v => (q : ZMod v) * x = x)
      let N := B₀.filter (fun x : ZMod v => (q : ZMod v) * x ≠ x)
      have hFN : F.card + N.card = q + 1 := by
        have hdisj : Disjoint F N := by
          rw [Finset.disjoint_left]
          intro x hxF hxN
          exact (mem_filter.mp hxN).2 (mem_filter.mp hxF).2
        have hunion : F ∪ N = B₀ := by
          ext x
          simp only [F, N, mem_union, mem_filter]
          tauto
        rw [← Finset.card_union_of_disjoint hdisj, hunion, hB₀card]
      have h3N : 3 ∣ N.card := by
        refine three_dvd_card_of_order_three_fpf N (fun x => (q : ZMod v) * x) ?_ ?_ ?_
        · intro x hx
          have hx' := mem_filter.mp hx
          refine mem_filter.mpr ⟨hqfix x hx'.1, ?_⟩
          intro heq
          apply hx'.2
          calc (q : ZMod v) * x = (q : ZMod v) ^ 3 * ((q : ZMod v) * x) := by rw [hq3, one_mul]
            _ = (q : ZMod v) ^ 2 * ((q : ZMod v) * ((q : ZMod v) * x)) := by ring
            _ = (q : ZMod v) ^ 2 * ((q : ZMod v) * x) := by rw [heq]
            _ = (q : ZMod v) ^ 3 * x := by ring
            _ = x := by rw [hq3, one_mul]
        · intro x _
          calc (q : ZMod v) * ((q : ZMod v) * ((q : ZMod v) * x))
              = (q : ZMod v) ^ 3 * x := by ring
            _ = x := by rw [hq3, one_mul]
        · intro x hx
          exact (mem_filter.mp hx).2
      -- Every `x ∈ F` satisfies `3 * x = 0`, hence `11 * x = -x ∈ B₀`, forcing `x = 0`.
      have hF0 : F = {0} := by
        ext x
        simp only [F, mem_filter, mem_singleton]
        constructor
        · rintro ⟨hxB, hqx⟩
          by_contra hxne
          have h3x : (3 : ZMod v) * x = 0 := by
            linear_combination x * hv' - ((q : ZMod v) + 2) * hqx
          have hnegx : -x ∈ B₀ := by
            have h11x := h11fix x hxB
            have heq : (11 : ZMod v) * x = -x := by linear_combination 4 * h3x
            rwa [heq] at h11x
          exact isZModPDS_no_collision hB₀ hxB h0 h0 hnegx (by ring) (by simpa using hxne) hxne
        · rintro rfl
          exact ⟨h0, by ring⟩
      have hFcard : F.card = 1 := by rw [hF0, card_singleton]
      apply h3
      rcases h3N with ⟨k, hk⟩
      exact ⟨k, by omega⟩

/-- Combined unconditional multiplier elimination: no perfect difference set modulo `q ^ 2 + q + 1`
contains `{0, 1, 3, 11}` whenever `¬ Nat.Coprime q 330` (i.e., `2 ∣ q ∨ 3 ∣ q ∨ 5 ∣ q ∨ 11 ∣ q`). -/
@[category research solved, AMS 5 11]
theorem not_embeds_0_1_3_11_of_not_coprime_330 (q : ℕ) (hq : ¬ Nat.Coprime q 330) (D : Set ℕ)
    (hsub : (({0, 1, 3, 11} : Finset ℕ) : Set ℕ) ⊆ D) :
    ¬ IsPerfectDifferenceSet D (q ^ 2 + q + 1) := by
  have hcases : 2 ∣ q ∨ 3 ∣ q ∨ 5 ∣ q ∨ 11 ∣ q := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨h2, h3, h5, h11⟩
    apply hq
    have c2 : Nat.Coprime q 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
    have c3 : Nat.Coprime q 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
    have c5 : Nat.Coprime q 5 := (Nat.prime_five.coprime_iff_not_dvd.mpr h5).symm
    have c11 : Nat.Coprime q 11 := ((by decide : Nat.Prime 11).coprime_iff_not_dvd.mpr h11).symm
    have c330 : Nat.Coprime q (2 * 3 * 5 * 11) :=
      ((c2.mul_right c3).mul_right c5).mul_right c11
    simpa using c330
  rcases hcases with h2 | h3 | h5 | h11
  · exact not_embeds_0_1_3_11_even_order q (even_iff_two_dvd.mpr h2) D hsub
  · exact not_embeds_0_1_3_11_of_three_dvd q h3 D hsub
  · exact not_embeds_0_1_3_11_of_five_dvd q h5 D hsub
  · exact not_embeds_0_1_3_11_of_eleven_dvd q h11 D hsub

/-- The 12 elements of the `q`-orbit of `{0, 1, 3, 11} + c` in `ZMod v`. -/
def orbitElem {v : ℕ} (q c : ZMod v) : Fin 12 → ZMod v
  | 0 => c
  | 1 => q * c
  | 2 => q ^ 2 * c
  | 3 => 1 + c
  | 4 => q * (1 + c)
  | 5 => q ^ 2 * (1 + c)
  | 6 => 3 + c
  | 7 => q * (3 + c)
  | 8 => q ^ 2 * (3 + c)
  | 9 => 11 + c
  | 10 => q * (11 + c)
  | 11 => q ^ 2 * (11 + c)

/-- Every element of `orbitElem q c` belongs to any `q`-invariant set containing `{0,1,3,11} + c`. -/
@[category API, AMS 5 11]
lemma orbitElem_mem {v : ℕ} {q c : ZMod v} {B₀ : Finset (ZMod v)}
    (hqfix : ∀ x ∈ B₀, q * x ∈ B₀)
    (hc : c ∈ B₀) (hc1 : 1 + c ∈ B₀) (hc3 : 3 + c ∈ B₀) (hc11 : 11 + c ∈ B₀)
    (i : Fin 12) : orbitElem q c i ∈ B₀ := by
  have hq2 : ∀ x ∈ B₀, q ^ 2 * x ∈ B₀ := fun x hx => by
    have := hqfix _ (hqfix x hx)
    convert this using 1; ring
  fin_cases i
  · exact hc
  · exact hqfix _ hc
  · exact hq2 _ hc
  · exact hc1
  · exact hqfix _ hc1
  · exact hq2 _ hc1
  · exact hc3
  · exact hqfix _ hc3
  · exact hq2 _ hc3
  · exact hc11
  · exact hqfix _ hc11
  · exact hq2 _ hc11

/-- Explicit 19-entry periodic Sidon collision witness table for `q = 7` (`v = 57`). -/
def witness7 (n : ℕ) : Fin 12 × Fin 12 × Fin 12 × Fin 12 :=
  match n with
  | 0 => (0, 10, 3, 7) | 1 => (0, 9, 1, 11) | 2 => (0, 4, 1, 5)
  | 3 => (0, 7, 1, 0) | 4 => (0, 8, 1, 2) | 5 => (0, 1, 1, 6)
  | 6 => (0, 10, 3, 0) | 7 => (0, 3, 1, 5) | 8 => (0, 7, 1, 6)
  | 9 => (0, 6, 1, 0) | 10 => (2, 10, 3, 0) | 11 => (0, 8, 1, 0)
  | 12 => (2, 9, 3, 2) | 13 => (0, 1, 1, 7) | 14 => (0, 8, 1, 7)
  | 15 => (0, 6, 1, 2) | 16 => (0, 5, 1, 3) | 17 => (1, 11, 3, 0)
  | 18 => (0, 7, 1, 2) | _ => (0, 0, 0, 0)

/-- Every translate `c : ZMod 57` satisfies the `witness7` Sidon collision. -/
@[category API, AMS 5 11]
lemma zmod57_witness_valid :
    ∀ c : ZMod 57,
      let w := witness7 (c.val % 19)
      let e := orbitElem (7 : ZMod 57) c
      e w.1 - e w.2.1 = e w.2.2.1 - e w.2.2.2 ∧
      e w.1 - e w.2.1 ≠ 0 ∧ e w.1 ≠ e w.2.2.1 := by
  decide

/-- Unconditional elimination of order `q = 7` (`v = 57`): no perfect difference set modulo `57`
contains `{0, 1, 3, 11}`. -/
@[category research solved, AMS 5 11]
theorem not_embeds_0_1_3_11_order_seven (D : Set ℕ)
    (hsub : (({0, 1, 3, 11} : Finset ℕ) : Set ℕ) ⊆ D) :
    ¬ IsPerfectDifferenceSet D (7 ^ 2 + 7 + 1) := by
  intro hD
  have : NeZero (7 ^ 2 + 7 + 1) := ⟨by decide⟩
  obtain ⟨B, hBD, hB, hcard4⟩ := pds_to_zmodPDS_subset_card hD hsub
  have hBq : B.card = 7 + 1 := zmodPDS_card_eq_succ hB (by
    have hS4 : (({0, 1, 3, 11} : Finset ℕ)).card = 4 := by decide
    omega)
  obtain ⟨c, hB₀, _, _, h7fix⟩ := zmodPDS_canonical_translate (q := 7) (by decide) hB hBq
  let B₀ : Finset (ZMod 57) := B.image (· + c)
  have hB₀' : Scratch329.IsZModPDS B₀ := hB₀
  have h7fix' : ∀ x ∈ B₀, (7 : ZMod 57) * x ∈ B₀ := h7fix
  have hmem : ∀ a ∈ ({0, 1, 3, 11} : Finset ℕ), ((a : ZMod 57) + c) ∈ B₀ := fun a ha =>
    mem_image.mpr ⟨(a : ZMod 57), hBD a (hsub ha), rfl⟩
  have horb := orbitElem_mem h7fix' (by simpa using hmem 0 (by decide))
    (by simpa using hmem 1 (by decide)) (by simpa using hmem 3 (by decide))
    (by simpa using hmem 11 (by decide))
  have hval := zmod57_witness_valid c
  exact isZModPDS_no_collision hB₀' (horb _) (horb _) (horb _) (horb _)
    hval.1 hval.2.1 hval.2.2

/-- Explicit 61-entry periodic Sidon collision witness table for `q = 13` (`v = 183`),
covering all 180 translates with `c.val % 61 ≠ 46`. -/
def witness13 (n : ℕ) : Fin 12 × Fin 12 × Fin 12 × Fin 12 :=
  match n with
  | 0 => (4, 9, 6, 3) | 1 => (1, 9, 3, 0) | 2 => (0, 11, 3, 0)
  | 3 => (2, 6, 3, 4) | 4 => (0, 4, 1, 5) | 5 => (1, 9, 6, 11)
  | 6 => (0, 7, 1, 0) | 7 => (2, 3, 3, 11) | 8 => (1, 8, 3, 4)
  | 9 => (2, 9, 3, 7) | 10 => (3, 11, 4, 9) | 11 => (0, 6, 3, 5)
  | 12 => (1, 10, 3, 1) | 13 => (0, 3, 1, 5) | 14 => (2, 10, 3, 2)
  | 15 => (0, 6, 1, 0) | 16 => (1, 9, 3, 6) | 17 => (1, 3, 3, 10)
  | 18 => (5, 11, 6, 4) | 19 => (0, 8, 1, 7) | 20 => (0, 11, 3, 7)
  | 21 => (0, 9, 1, 11) | 22 => (5, 10, 6, 5) | 23 => (0, 1, 1, 6)
  | 24 => (2, 9, 3, 2) | 25 => (0, 10, 1, 9) | 26 => (2, 8, 3, 4)
  | 27 => (0, 6, 1, 2) | 28 => (5, 10, 6, 3) | 29 => (0, 7, 1, 6)
  | 30 => (0, 4, 1, 3) | 31 => (1, 9, 3, 1) | 32 => (3, 8, 4, 7)
  | 33 => (2, 11, 3, 1) | 34 => (0, 8, 1, 2) | 35 => (1, 11, 3, 0)
  | 36 => (2, 6, 3, 5) | 37 => (1, 9, 3, 7) | 38 => (0, 11, 6, 9)
  | 39 => (0, 6, 1, 8) | 40 => (6, 9, 7, 11) | 41 => (5, 6, 6, 10)
  | 42 => (1, 11, 3, 7) | 43 => (1, 11, 3, 1) | 44 => (0, 10, 1, 11)
  | 45 => (0, 6, 3, 4) | 46 => (0, 0, 0, 0) | 47 => (0, 8, 1, 0)
  | 48 => (2, 9, 3, 0) | 49 => (0, 1, 1, 7) | 50 => (3, 8, 4, 6)
  | 51 => (2, 7, 3, 5) | 52 => (1, 6, 6, 7) | 53 => (1, 6, 3, 4)
  | 54 => (2, 10, 3, 7) | 55 => (1, 6, 3, 5) | 56 => (0, 5, 1, 3)
  | 57 => (2, 9, 3, 1) | 58 => (4, 9, 9, 2) | 59 => (2, 11, 3, 2)
  | 60 => (0, 7, 1, 2) | _ => (0, 0, 0, 0)

/-- Shifting `c` by `s` with `13 * s = s` in `ZMod 183` shifts every element of `orbitElem 13 c`
by `s`. -/
@[category API, AMS 5 11]
lemma orbitElem_13_add_fixed (c s : ZMod 183) (hs : (13 : ZMod 183) * s = s) (i : Fin 12) :
    orbitElem (13 : ZMod 183) (c + s) i = orbitElem (13 : ZMod 183) c i + s := by
  have hs2 : (13 : ZMod 183) ^ 2 * s = s := by linear_combination (13 + 1) * hs
  fin_cases i <;> simp only [orbitElem, mul_add, hs, hs2] <;> ring

/-- Base-period verification on `Fin 61`: every `k : Fin 61` with `k.val ≠ 46` satisfies the
`witness13` collision in `ZMod 183`. -/
@[category API, AMS 5 11]
lemma zmod183_witness_valid_base :
    ∀ k : Fin 61, k.val ≠ 46 →
      let w := witness13 k.val
      let e := orbitElem (13 : ZMod 183) (k.val : ZMod 183)
      e w.1 - e w.2.1 = e w.2.2.1 - e w.2.2.2 ∧
      e w.1 - e w.2.1 ≠ 0 ∧ e w.1 ≠ e w.2.2.1 := by
  decide

/-- Every translate `c : ZMod 183` with `c.val % 61 ≠ 46` satisfies the `witness13` collision. -/
@[category API, AMS 5 11]
lemma zmod183_witness_valid (c : ZMod 183) (hc : c.val % 61 ≠ 46) :
    let w := witness13 (c.val % 61)
    let e := orbitElem (13 : ZMod 183) c
    e w.1 - e w.2.1 = e w.2.2.1 - e w.2.2.2 ∧
    e w.1 - e w.2.1 ≠ 0 ∧ e w.1 ≠ e w.2.2.1 := by
  let k : Fin 61 := ⟨c.val % 61, Nat.mod_lt _ (by decide)⟩
  let s : ZMod 183 := ((c.val / 61 : ℕ) : ZMod 183) * 61
  have hcs : c = (k.val : ZMod 183) + s := by
    have hdiv : c.val = c.val % 61 + 61 * (c.val / 61) := by
      have := Nat.div_add_mod c.val 61; omega
    have hcast : ((c.val : ℕ) : ZMod 183) = (k.val : ZMod 183) + s := by
      dsimp only [k, s]
      conv_lhs => rw [hdiv]
      push_cast; ring
    simpa [ZMod.natCast_zmod_val] using hcast
  have hs : (13 : ZMod 183) * s = s := by
    have h61 : (13 : ZMod 183) * 61 = 61 := by decide
    dsimp only [s]
    calc (13 : ZMod 183) * (((c.val / 61 : ℕ) : ZMod 183) * 61)
        = ((c.val / 61 : ℕ) : ZMod 183) * (13 * 61) := by ring
      _ = ((c.val / 61 : ℕ) : ZMod 183) * 61 := by rw [h61]
  have hbase := zmod183_witness_valid_base k hc
  have hstep : ∀ i : Fin 12,
      orbitElem (13 : ZMod 183) c i = orbitElem (13 : ZMod 183) (k.val : ZMod 183) i + s :=
    fun i => by rw [hcs]; exact orbitElem_13_add_fixed (k.val : ZMod 183) s hs i
  dsimp only [k] at hbase hstep ⊢
  simp_rw [hstep]
  refine ⟨by linear_combination hbase.1, ?_, ?_⟩
  · intro h; exact hbase.2.1 (by linear_combination h)
  · intro h; exact hbase.2.2 (by linear_combination h)

/-- Fixed points of multiplication by `13` in `ZMod 183` are `{0, 61, 122}`. -/
@[category API, AMS 5 11]
lemma zmod183_fixed_points (x : ZMod 183) (hx : (13 : ZMod 183) * x = x) :
    x = 0 ∨ x = 61 ∨ x = 122 := by
  have h12 : (12 : ZMod 183) * x = 0 := by linear_combination hx
  have h12_nat : ((12 * x.val : ℕ) : ZMod 183) = 0 := by
    simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using h12
  have hdvd : 183 ∣ 12 * x.val := (ZMod.natCast_eq_zero_iff (12 * x.val) 183).mp h12_nat
  have hlt : x.val < 183 := x.val_lt
  have hval : x.val = 0 ∨ x.val = 61 ∨ x.val = 122 := by
    rcases hdvd with ⟨m, hm⟩
    omega
  rcases hval with h | h | h
  · left; exact ZMod.val_injective 183 (by rw [h]; rfl)
  · right; left; exact ZMod.val_injective 183 (by rw [h]; rfl)
  · right; right; exact ZMod.val_injective 183 (by rw [h]; rfl)

/-- Unconditional elimination of order `q = 13` (`v = 183`): no perfect difference set modulo `183`
contains `{0, 1, 3, 11}`. Together with `not_embeds_0_1_3_11_of_not_coprime_330` and
`not_embeds_0_1_3_11_order_seven`, this unconditionally rules out every order `q ≤ 16`. -/
@[category research solved, AMS 5 11]
theorem not_embeds_0_1_3_11_order_thirteen (D : Set ℕ)
    (hsub : (({0, 1, 3, 11} : Finset ℕ) : Set ℕ) ⊆ D) :
    ¬ IsPerfectDifferenceSet D (13 ^ 2 + 13 + 1) := by
  intro hD
  have : NeZero (13 ^ 2 + 13 + 1) := ⟨by decide⟩
  obtain ⟨B, hBD, hB, hcard4⟩ := pds_to_zmodPDS_subset_card hD hsub
  have hBq : B.card = 13 + 1 := zmodPDS_card_eq_succ hB (by
    have hS4 : (({0, 1, 3, 11} : Finset ℕ)).card = 4 := by decide
    omega)
  obtain ⟨c, hB₀, hB₀card, _, h13fix⟩ := zmodPDS_canonical_translate (q := 13) (by decide) hB hBq
  let B₀ : Finset (ZMod 183) := B.image (· + c)
  have hB₀' : Scratch329.IsZModPDS B₀ := hB₀
  have hB₀card' : B₀.card = 14 := hB₀card
  have h13fix' : ∀ x ∈ B₀, (13 : ZMod 183) * x ∈ B₀ := h13fix
  have hmem : ∀ a ∈ ({0, 1, 3, 11} : Finset ℕ), ((a : ZMod 183) + c) ∈ B₀ := fun a ha =>
    mem_image.mpr ⟨(a : ZMod 183), hBD a (hsub ha), rfl⟩
  have horb := orbitElem_mem h13fix' (by simpa using hmem 0 (by decide))
    (by simpa using hmem 1 (by decide)) (by simpa using hmem 3 (by decide))
    (by simpa using hmem 11 (by decide))
  by_cases hc46 : c.val % 61 ≠ 46
  · have hval := zmod183_witness_valid c hc46
    exact isZModPDS_no_collision hB₀' (horb _) (horb _) (horb _) (horb _)
      hval.1 hval.2.1 hval.2.2
  · push Not at hc46
    -- `c.val % 61 = 46`, so `c ∈ {46, 107, 168}`; mod-3 orbit count forces `2 ≤ |F|`.
    let F := B₀.filter (fun x : ZMod 183 => (13 : ZMod 183) * x = x)
    let N := B₀.filter (fun x : ZMod 183 => (13 : ZMod 183) * x ≠ x)
    have hFN : F.card + N.card = 14 := by
      have hdisj : Disjoint F N := by
        rw [Finset.disjoint_left]
        intro x hxF hxN
        exact (mem_filter.mp hxN).2 (mem_filter.mp hxF).2
      have hunion : F ∪ N = B₀ := by
        ext x; simp only [F, N, mem_union, mem_filter]; tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hB₀card']
    have h13_3 : (13 : ZMod 183) ^ 3 = 1 := by decide
    have h3N : 3 ∣ N.card := by
      refine three_dvd_card_of_order_three_fpf N (fun x => (13 : ZMod 183) * x) ?_ ?_ ?_
      · intro x hx
        have hx' := mem_filter.mp hx
        refine mem_filter.mpr ⟨h13fix' x hx'.1, ?_⟩
        intro heq
        apply hx'.2
        calc (13 : ZMod 183) * x = (13 : ZMod 183) ^ 3 * ((13 : ZMod 183) * x) := by
              rw [h13_3, one_mul]
          _ = (13 : ZMod 183) ^ 2 * ((13 : ZMod 183) * ((13 : ZMod 183) * x)) := by ring
          _ = (13 : ZMod 183) ^ 2 * ((13 : ZMod 183) * x) := by rw [heq]
          _ = (13 : ZMod 183) ^ 3 * x := by ring
          _ = x := by rw [h13_3, one_mul]
      · intro x _
        calc (13 : ZMod 183) * ((13 : ZMod 183) * ((13 : ZMod 183) * x))
            = (13 : ZMod 183) ^ 3 * x := by ring
          _ = x := by rw [h13_3, one_mul]
      · intro x hx
        exact (mem_filter.mp hx).2
    have hFge2 : 2 ≤ F.card := by
      rcases h3N with ⟨k, hk⟩
      omega
    have hFsub : F ⊆ ({0, 61, 122} : Finset (ZMod 183)) := by
      intro x hx
      have hfix := zmod183_fixed_points x (mem_filter.mp hx).2
      simp only [mem_insert, mem_singleton]
      exact hfix
    -- For each of `c ∈ {46, 107, 168}`, two elements of `{0, 61, 122}` collide with `orbitElem 13 c`.
    have hc_cases : c = 46 ∨ c = 107 ∨ c = 168 := by
      have hlt : c.val < 183 := c.val_lt
      have hv : c.val = 46 ∨ c.val = 107 ∨ c.val = 168 := by omega
      rcases hv with h | h | h
      · left; exact ZMod.val_injective 183 (by rw [h]; rfl)
      · right; left; exact ZMod.val_injective 183 (by rw [h]; rfl)
      · right; right; exact ZMod.val_injective 183 (by rw [h]; rfl)
    have hkill : ∀ h₁ h₂ : ZMod 183, h₁ ∉ B₀ → h₂ ∉ B₀ →
        ∀ h₃ : ZMod 183, ({0, 61, 122} : Finset (ZMod 183)) ⊆ {h₁, h₂, h₃} → False := by
      intro h₁ h₂ hn₁ hn₂ h₃ hcov
      have hF1 : F ⊆ {h₃} := by
        intro x hx
        have hxB : x ∈ B₀ := (mem_filter.mp hx).1
        have hx3 := hcov (hFsub hx)
        simp only [mem_insert, mem_singleton] at hx3 ⊢
        rcases hx3 with rfl | rfl | rfl
        · exact absurd hxB hn₁
        · exact absurd hxB hn₂
        · rfl
      have hle : F.card ≤ 1 := by
        calc F.card ≤ ({h₃} : Finset (ZMod 183)).card := card_le_card hF1
          _ = 1 := card_singleton h₃
      omega
    rcases hc_cases with rfl | rfl | rfl
    · refine hkill 61 122 ?_ ?_ 0 (by decide)
      · intro h61
        exact isZModPDS_no_collision hB₀' (horb 0) h61 (horb 3) (horb 4)
          (by decide) (by decide) (by decide)
      · intro h122
        exact isZModPDS_no_collision hB₀' (horb 4) h122 (horb 9) (horb 11)
          (by decide) (by decide) (by decide)
    · refine hkill 122 0 ?_ ?_ 61 (by decide)
      · intro h122
        exact isZModPDS_no_collision hB₀' (horb 0) h122 (horb 3) (horb 4)
          (by decide) (by decide) (by decide)
      · intro h0
        exact isZModPDS_no_collision hB₀' (horb 4) h0 (horb 9) (horb 11)
          (by decide) (by decide) (by decide)
    · refine hkill 0 61 ?_ ?_ 122 (by decide)
      · intro h0
        exact isZModPDS_no_collision hB₀' (horb 0) h0 (horb 3) (horb 4)
          (by decide) (by decide) (by decide)
      · intro h61
        exact isZModPDS_no_collision hB₀' (horb 4) h61 (horb 9) (horb 11)
          (by decide) (by decide) (by decide)

/-- Complete algebraic proof for ALL Singer (Desarguesian) perfect difference sets (Peter Mueller,
MathOverflow 501983, Oct 2025, using Will Sawin's framework): for any field `K` and cubic extension
`L / K` with `K`-basis `{1, ζ, ζ ^ 2}`, no nonzero `K`-linear functional `φ : L →ₗ[K] K` vanishes
at `1, ζ, ζ ^ 3, ζ ^ 11`. This rules out `{0, 1, 3, 11}` (and all its affine images) in every
Singer difference set of every prime-power order `q`. -/
@[category research solved, AMS 5 11]
theorem not_embeds_0_1_3_11_singer {K L : Type*} [Field K] [Field L] [Algebra K L]
    (ζ : L)
    (hlin : ∀ c₀ c₁ c₂ : K,
      c₀ • (1 : L) + c₁ • ζ + c₂ • ζ ^ 2 = 0 → c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0)
    (hspan : ∀ x : L, ∃ c₀ c₁ c₂ : K, x = c₀ • (1 : L) + c₁ • ζ + c₂ • ζ ^ 2)
    (φ : L →ₗ[K] K) (hφ : φ ≠ 0)
    (h0 : φ 1 = 0) (h1 : φ ζ = 0) (h3 : φ (ζ ^ 3) = 0) (h11 : φ (ζ ^ 11) = 0) :
    False := by
  have hφ2 : φ (ζ ^ 2) ≠ 0 := by
    intro h2
    apply hφ
    ext x
    obtain ⟨c₀, c₁, c₂, rfl⟩ := hspan x
    simp [map_add, map_smul, h0, h1, h2]
  have hcoef2_zero : ∀ c₀ c₁ c₂ : K,
      φ (c₀ • (1 : L) + c₁ • ζ + c₂ • ζ ^ 2) = 0 → c₂ = 0 := by
    intro c₀ c₁ c₂ hx
    have hval : c₂ * φ (ζ ^ 2) = 0 := by
      simpa [map_add, map_smul, h0, h1] using hx
    exact (mul_eq_zero.mp hval).resolve_right hφ2
  -- Express `ζ ^ 3 = b • 1 + a • ζ` (its `ζ ^ 2`-coefficient vanishes).
  obtain ⟨b, a, c₂, hζ3⟩ := hspan (ζ ^ 3)
  have hc₂ : c₂ = 0 := hcoef2_zero b a c₂ (hζ3 ▸ h3)
  rw [hc₂, zero_smul, add_zero] at hζ3
  have hb : b ≠ 0 := by
    intro hb0
    rw [hb0, zero_smul, zero_add] at hζ3
    have hζ0 : ζ ≠ 0 := by
      intro hz
      have := hlin 0 1 0 (by simp [hz])
      exact one_ne_zero this.2.1
    have hfac : ζ * (ζ ^ 2 - a • (1 : L)) = 0 := by
      calc ζ * (ζ ^ 2 - a • (1 : L)) = ζ ^ 3 - a • ζ := by
            rw [mul_sub, mul_smul_comm, mul_one]; ring
        _ = 0 := sub_eq_zero.mpr hζ3
    have hquad : (-a) • (1 : L) + (0 : K) • ζ + (1 : K) • ζ ^ 2 = 0 := by
      have hq := (mul_eq_zero.mp hfac).resolve_left hζ0
      rw [neg_smul, zero_smul, add_zero, one_smul]
      linear_combination hq
    exact one_ne_zero (hlin (-a) 0 1 hquad).2.2
  -- Expand `ζ ^ 11` in the `K`-basis `{1, ζ, ζ ^ 2}` modulo `ζ ^ 3 = b • 1 + a • ζ`.
  have hζ3' : ζ ^ 3 = algebraMap K L b + algebraMap K L a * ζ := by
    simpa [Algebra.smul_def] using hζ3
  have hζ11_eq : ζ ^ 11 =
      (3 * a * b ^ 3 + a ^ 4 * b) • (1 : L) +
      (6 * a ^ 2 * b ^ 2 + a ^ 5) • ζ +
      (b ^ 3 + 4 * a ^ 3 * b) • ζ ^ 2 := by
    simp only [Algebra.smul_def, map_add, map_mul, map_pow, map_ofNat, mul_one]
    generalize algebraMap K L a = A at hζ3' ⊢
    generalize algebraMap K L b = B at hζ3' ⊢
    linear_combination
      (ζ ^ 8 + A * ζ ^ 6 + B * ζ ^ 5 + A ^ 2 * ζ ^ 4 + 2 * A * B * ζ ^ 3 +
        (A ^ 3 + B ^ 2) * ζ ^ 2 + 3 * A ^ 2 * B * ζ + (A ^ 4 + 3 * A * B ^ 2)) * hζ3'
  have hpoly : b ^ 3 + 4 * a ^ 3 * b = 0 :=
    hcoef2_zero _ _ _ (hζ11_eq ▸ h11)
  have hrel : b ^ 2 + 4 * a ^ 3 = 0 := by
    have hfac : b * (b ^ 2 + 4 * a ^ 3) = 0 := by linear_combination hpoly
    exact (mul_eq_zero.mp hfac).resolve_left hb
  -- Split on `char K = 2` vs `char K ≠ 2`.
  by_cases h2 : (2 : K) = 0
  · have hb2 : b ^ 2 = 0 := by
      have h4 : (4 : K) = 0 := by
        calc (4 : K) = 2 * 2 := by norm_num
          _ = 0 := by rw [h2, mul_zero]
      rw [h4, zero_mul, add_zero] at hrel
      exact hrel
    exact hb (sq_eq_zero_iff.mp hb2)
  · have ha : a ≠ 0 := by
      intro ha0
      rw [ha0, zero_pow (by norm_num), mul_zero, add_zero] at hrel
      exact hb (sq_eq_zero_iff.mp hrel)
    let t : K := b / (2 * a)
    have h2a : (2 : K) * a ≠ 0 := mul_ne_zero h2 ha
    have hbt : b = 2 * a * t := by
      dsimp [t]; field_simp [h2a]
    have hat : a = -t ^ 2 := by
      have h1' : (2 * a) ^ 2 * (t ^ 2 + a) = 0 := by
        calc (2 * a) ^ 2 * (t ^ 2 + a) = (2 * a * t) ^ 2 + 4 * a ^ 3 := by ring
          _ = b ^ 2 + 4 * a ^ 3 := by rw [← hbt]
          _ = 0 := hrel
      have hta : t ^ 2 + a = 0 := (mul_eq_zero.mp h1').resolve_left (pow_ne_zero 2 h2a)
      linear_combination hta
    have hbt3 : b = -2 * t ^ 3 := by
      rw [hbt, hat]; ring
    -- `T ^ 3 - a T - b = (T + t)(T ^ 2 - t T + 2 t ^ 2)` factors over `K`!
    have hsplit : (ζ + algebraMap K L t) *
        (ζ ^ 2 - algebraMap K L t * ζ + algebraMap K L (2 * t ^ 2)) = 0 := by
      have ha' : algebraMap K L a = -(algebraMap K L t) ^ 2 := by
        rw [hat, map_neg, map_pow]
      have hb' : algebraMap K L b = -2 * (algebraMap K L t) ^ 3 := by
        rw [hbt3, map_mul, map_neg, map_ofNat, map_pow]
      rw [map_mul, map_ofNat, map_pow]
      linear_combination hζ3' + ζ * ha' + hb'
    rcases mul_eq_zero.mp hsplit with hlin1 | hquad
    · have h0' : t • (1 : L) + (1 : K) • ζ + (0 : K) • ζ ^ 2 = 0 := by
        simp only [Algebra.smul_def, map_one, map_zero, mul_one, zero_mul, add_zero, one_mul]
        linear_combination hlin1
      exact one_ne_zero (hlin t 1 0 h0').2.1
    · have h0' : (2 * t ^ 2) • (1 : L) + (-t) • ζ + (1 : K) • ζ ^ 2 = 0 := by
        simp only [Algebra.smul_def, map_neg, map_one, mul_one, one_mul]
        linear_combination hquad
      exact one_ne_zero (hlin (2 * t ^ 2) (-t) 1 h0').2.2

/-- Exact unconditional reduction of Goal 3 (`not_embeds_0_1_3_11`): any counterexample modulus
`n > 0` must have the form `n = q ^ 2 + q + 1` with `q ≥ 17`, `Odd q`, and `Nat.Coprime q 330`
(while every Singer/Desarguesian PDS is already ruled out by `not_embeds_0_1_3_11_singer`). -/
@[category research solved, AMS 5 11]
theorem not_embeds_0_1_3_11_reduction (D : Set ℕ) (n : ℕ) (hn : 0 < n)
    (hsub : (({0, 1, 3, 11} : Finset ℕ) : Set ℕ) ⊆ D)
    (hodd_rem : ∀ q : ℕ, 17 ≤ q → Odd q → Nat.Coprime q 330 →
      ¬ IsPerfectDifferenceSet D (q ^ 2 + q + 1)) :
    ¬ IsPerfectDifferenceSet D n := by
  intro hD
  have hne : D.Nonempty := ⟨0, hsub (by decide)⟩
  obtain ⟨q, rfl⟩ := pds_modulus_eq_sq_add_add_one hn hne hD
  by_cases hcop : Nat.Coprime q 330
  · by_cases hq7 : q = 7
    · subst hq7
      exact not_embeds_0_1_3_11_order_seven D hsub hD
    · by_cases hq13 : q = 13
      · subst hq13
        exact not_embeds_0_1_3_11_order_thirteen D hsub hD
      · have hq4 : 3 ≤ q := by
          have : NeZero (q ^ 2 + q + 1) := ⟨by positivity⟩
          obtain ⟨B, _, hB, hcard4⟩ := pds_to_zmodPDS_subset_card hD hsub
          have hS4 : (({0, 1, 3, 11} : Finset ℕ)).card = 4 := by decide
          have hBq : B.card = q + 1 := zmodPDS_card_eq_succ hB (by omega)
          omega
        have hodd : Odd q := by
          rcases Nat.even_or_odd q with hev | hod
          · exact absurd hD (not_embeds_0_1_3_11_even_order q hev D hsub)
          · exact hod
        have hq17 : 17 ≤ q := by
          by_contra hlt
          have hsmall : q = 3 ∨ q = 5 ∨ q = 9 ∨ q = 11 ∨ q = 15 := by
            rcases hodd with ⟨m, hm⟩
            omega
          rcases hsmall with rfl | rfl | rfl | rfl | rfl <;>
            exact absurd hcop (by decide)
        exact hodd_rem q hq17 hodd hcop hD
  · exact not_embeds_0_1_3_11_of_not_coprime_330 q hcop D hsub hD

end UnconditionalOddAndSingerResults

/-! ### Round 2: Universal Structural Theorems, Multiplier Relations, and Higher Orders -/

section Round2StructuralTheorems

/-- Strengthened canonical translate exposing `∑ x ∈ B₀, x = 0` alongside multiplier invariance. -/
@[category API, AMS 5 11]
lemma zmodPDS_canonical_translate_sum_zero {q : ℕ} (hq : 0 < q)
    {B : Finset (ZMod (q ^ 2 + q + 1))}
    (hB : Scratch329.IsZModPDS B) (hcard : B.card = q + 1) :
    ∃ c : ZMod (q ^ 2 + q + 1),
      let B₀ := B.image (· + c)
      Scratch329.IsZModPDS B₀ ∧
      B₀.card = q + 1 ∧
      (∑ x ∈ B₀, x = 0) ∧
      (∀ p : ℕ, p.Prime → p ∣ q → ∀ x ∈ B₀, (p : ZMod (q ^ 2 + q + 1)) * x ∈ B₀) ∧
      (∀ x ∈ B₀, (q : ZMod (q ^ 2 + q + 1)) * x ∈ B₀) := by
  let v := q ^ 2 + q + 1
  have hv' : (q : ZMod v) ^ 2 + (q : ZMod v) + 1 = 0 := by
    exact_mod_cast ZMod.natCast_self v
  have hqinv : (-(q : ZMod v)) * ((q : ZMod v) + 1) = 1 := by
    linear_combination -hv'
  let c : ZMod v := (q : ZMod v) * (∑ b ∈ B, b)
  let B₀ : Finset (ZMod v) := B.image (· + c)
  have hB₀ : Scratch329.IsZModPDS B₀ := isZModPDS_translate hB c
  have hB₀card : B₀.card = q + 1 := by
    rw [Finset.card_image_of_injective B (add_left_injective c), hcard]
  have hsum0 : ∑ x ∈ B₀, x = 0 := by
    dsimp only [B₀]
    rw [Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    dsimp only [c]
    push_cast
    linear_combination (∑ b ∈ B, b) * hv'
  have hprime : ∀ p : ℕ, p.Prime → p ∣ q → ∀ x ∈ B₀, (p : ZMod v) * x ∈ B₀ := by
    intro p hp hpq
    obtain ⟨s, hs⟩ := zmodPDS_prime_multiplier hp hpq hq hB₀ hB₀card
    have hcop : Nat.Coprime p v := coprime_sq_add_add_one_of_prime_dvd hp hpq
    have hinj : Function.Injective (fun x : ZMod v => (p : ZMod v) * x) :=
      mul_left_injective_zmod hcop
    have hmul : ((q : ZMod v) + 1) * s = 0 := by
      have h1 : ∑ x ∈ B₀.image (fun x => (p : ZMod v) * x), x = 0 := by
        rw [Finset.sum_image (fun _ _ _ _ h => hinj h), ← Finset.mul_sum, hsum0, mul_zero]
      have h2 : ∑ x ∈ B₀.image (· + s), x = ((q : ZMod v) + 1) * s := by
        rw [Finset.sum_image (fun _ _ _ _ h => add_right_cancel h),
          Finset.sum_add_distrib, hsum0, zero_add, Finset.sum_const, nsmul_eq_mul, hB₀card]
        simp [Nat.cast_add, Nat.cast_one]
      have h3 := congrArg (fun S : Finset (ZMod v) => ∑ x ∈ S, x) hs
      rw [h1, h2] at h3
      exact h3.symm
    have hs0 : s = 0 := by
      calc s = 1 * s := (one_mul s).symm
        _ = (-(q : ZMod v) * ((q : ZMod v) + 1)) * s := by rw [hqinv]
        _ = -(q : ZMod v) * (((q : ZMod v) + 1) * s) := by ring
        _ = 0 := by rw [hmul, mul_zero]
    rw [hs0] at hs
    have hfix : B₀.image (fun x => (p : ZMod v) * x) = B₀ := by
      simpa using hs
    intro x hx
    rw [← hfix]
    exact mem_image.mpr ⟨x, hx, rfl⟩
  have hdvd_fix : ∀ m : ℕ, 0 < m → m ∣ q → ∀ x ∈ B₀, (m : ZMod v) * x ∈ B₀ := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm hmq x hx
      by_cases hm1 : m = 1
      · subst hm1; simpa using hx
      · have hp : m.minFac.Prime := Nat.minFac_prime hm1
        have hpm : m.minFac ∣ m := Nat.minFac_dvd m
        have hpq : m.minFac ∣ q := hpm.trans hmq
        let r := m / m.minFac
        have hmr : m.minFac * r = m := Nat.mul_div_cancel' hpm
        have hr_pos : 0 < r := Nat.pos_of_ne_zero (fun h0 => by
          rw [h0, mul_zero] at hmr; omega)
        have hr_lt : r < m := Nat.div_lt_self hm hp.one_lt
        have hrq : r ∣ q := dvd_trans ⟨m.minFac, by rw [mul_comm, hmr]⟩ hmq
        have hrx : (r : ZMod v) * x ∈ B₀ := ih r hr_lt hr_pos hrq x hx
        have hprx := hprime m.minFac hp hpq _ hrx
        have hcast : ((m.minFac : ZMod v) * ((r : ZMod v) * x)) = (m : ZMod v) * x := by
          rw [← mul_assoc, ← Nat.cast_mul, hmr]
        rwa [hcast] at hprx
  exact ⟨c, hB₀, hB₀card, hsum0, hprime, hdvd_fix q hq dvd_rfl⟩

/-- Any finite `q`-invariant subset of `ZMod (q ^ 2 + q + 1)` on which multiplication by `q` has
no fixed points sums to `0` (each size-3 orbit `{x, q*x, q^2*x}` sums to `(q^2 + q + 1)*x = 0`). -/
@[category API, AMS 5 11]
lemma sum_eq_zero_of_mul_q_fpf {q : ℕ} (S : Finset (ZMod (q ^ 2 + q + 1)))
    (hmem : ∀ x ∈ S, (q : ZMod (q ^ 2 + q + 1)) * x ∈ S)
    (hfpf : ∀ x ∈ S, (q : ZMod (q ^ 2 + q + 1)) * x ≠ x) :
    ∑ x ∈ S, x = 0 := by
  let v := q ^ 2 + q + 1
  have hv' : (q : ZMod v) ^ 2 + (q : ZMod v) + 1 = 0 := by
    exact_mod_cast ZMod.natCast_self v
  have hq3 : (q : ZMod v) ^ 3 = 1 := by linear_combination ((q : ZMod v) - 1) * hv'
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ m ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · let f : ZMod v → ZMod v := fun z => (q : ZMod v) * z
      have hfx : f x ∈ S := hmem x hx
      have hffx : f (f x) ∈ S := hmem _ hfx
      have hfff : ∀ z : ZMod v, f (f (f z)) = z := fun z => by
        dsimp [f]
        calc (q : ZMod v) * ((q : ZMod v) * ((q : ZMod v) * z)) = (q : ZMod v) ^ 3 * z := by ring
          _ = z := by rw [hq3, one_mul]
      have hne1 : f x ≠ x := hfpf x hx
      have hne2 : f (f x) ≠ f x := hfpf _ hfx
      have hne3 : f (f x) ≠ x := by
        intro heq
        have h1 := congrArg f heq
        rw [hfff] at h1
        exact hne1 h1.symm
      let orb : Finset (ZMod v) := {x, f x, f (f x)}
      have horb_sub : orb ⊆ S := by
        intro z hz
        simp only [orb, mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hx
        · exact hfx
        · exact hffx
      have hx_not : x ∉ ({f x, f (f x)} : Finset (ZMod v)) := by
        simp only [mem_insert, mem_singleton]; push Not; exact ⟨hne1.symm, hne3.symm⟩
      have hfx_not : f x ∉ ({f (f x)} : Finset (ZMod v)) := by
        simp only [mem_singleton]; exact hne2.symm
      have horb_card : orb.card = 3 := by
        dsimp only [orb]
        rw [card_insert_of_notMem hx_not, card_insert_of_notMem hfx_not, card_singleton]
      have horb_sum : ∑ z ∈ orb, z = 0 := by
        dsimp only [orb]
        rw [Finset.sum_insert hx_not, Finset.sum_insert hfx_not, Finset.sum_singleton]
        dsimp [f]
        linear_combination x * hv'
      let S' := S \ orb
      have hS'card : S'.card + 3 = m := by
        have h := Finset.card_sdiff_add_card_eq_card horb_sub
        change S'.card + orb.card = S.card at h
        omega
      have hS'mem : ∀ z ∈ S', (q : ZMod v) * z ∈ S' := by
        intro z hz
        rw [mem_sdiff] at hz ⊢
        refine ⟨hmem z hz.1, ?_⟩
        intro hfz
        apply hz.2
        have hfz' : f z ∈ orb := hfz
        simp only [orb, mem_insert, mem_singleton] at hfz' ⊢
        rcases hfz' with h1 | h2 | h3
        · right; right
          have := congrArg (fun w => f (f w)) h1
          simpa [hfff] using this
        · left
          have := congrArg (fun w => f (f w)) h2
          simpa [hfff] using this
        · right; left
          have := congrArg (fun w => f (f w)) h3
          simpa [hfff] using this
      have hS'fpf : ∀ z ∈ S', (q : ZMod v) * z ≠ z := fun z hz =>
        hfpf z (mem_sdiff.mp hz).1
      have hS'sum : ∑ z ∈ S', z = 0 := ih S'.card (by omega) S' hS'mem hS'fpf rfl
      have hsplit := Finset.sum_sdiff horb_sub (f := id)
      simp only [id_eq] at hsplit
      change ∑ z ∈ S', z + ∑ z ∈ orb, z = ∑ z ∈ S, z at hsplit
      rw [hS'sum, horb_sum, zero_add] at hsplit
      exact hsplit.symm

/-- Universal fixed-point theorem for canonical translates of planar cyclic difference sets
with `3 ∤ q`:
- `0 ∉ B₀` ALWAYS (both `q ≡ 1` and `q ≡ 2 mod 3`);
- if `q % 3 = 1`, then `(v / 3 : ZMod v) ∈ B₀` and `(2 * (v / 3) : ZMod v) ∈ B₀` are BOTH forced. -/
@[category research solved, AMS 5 11]
theorem zmodPDS_canonical_fixed_points {q : ℕ} (hq3 : ¬ 3 ∣ q)
    {B₀ : Finset (ZMod (q ^ 2 + q + 1))}
    (hcard : B₀.card = q + 1) (hsum : ∑ x ∈ B₀, x = 0)
    (hqfix : ∀ x ∈ B₀, (q : ZMod (q ^ 2 + q + 1)) * x ∈ B₀) :
    (0 : ZMod (q ^ 2 + q + 1)) ∉ B₀ ∧
      (q % 3 = 1 →
        (((q ^ 2 + q + 1) / 3 : ℕ) : ZMod (q ^ 2 + q + 1)) ∈ B₀ ∧
        ((2 * ((q ^ 2 + q + 1) / 3) : ℕ) : ZMod (q ^ 2 + q + 1)) ∈ B₀) := by
  let v := q ^ 2 + q + 1
  have hvpos : 0 < v := by positivity
  have : NeZero v := ⟨by positivity⟩
  have hv' : (q : ZMod v) ^ 2 + (q : ZMod v) + 1 = 0 := by
    exact_mod_cast ZMod.natCast_self v
  have hq3' : (q : ZMod v) ^ 3 = 1 := by linear_combination ((q : ZMod v) - 1) * hv'
  let F := B₀.filter (fun x : ZMod v => (q : ZMod v) * x = x)
  let N := B₀.filter (fun x : ZMod v => (q : ZMod v) * x ≠ x)
  have hdisj : Disjoint F N := by
    rw [Finset.disjoint_left]
    intro x hxF hxN
    exact (mem_filter.mp hxN).2 (mem_filter.mp hxF).2
  have hunion : F ∪ N = B₀ := by
    ext x; simp only [F, N, mem_union, mem_filter]; tauto
  have hFNcard : F.card + N.card = q + 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hcard]
  have hNmem : ∀ x ∈ N, (q : ZMod v) * x ∈ N := by
    intro x hx
    have hx' := mem_filter.mp hx
    refine mem_filter.mpr ⟨hqfix x hx'.1, ?_⟩
    intro heq
    apply hx'.2
    calc (q : ZMod v) * x = (q : ZMod v) ^ 3 * ((q : ZMod v) * x) := by rw [hq3', one_mul]
      _ = (q : ZMod v) ^ 2 * ((q : ZMod v) * ((q : ZMod v) * x)) := by ring
      _ = (q : ZMod v) ^ 2 * ((q : ZMod v) * x) := by rw [heq]
      _ = (q : ZMod v) ^ 3 * x := by ring
      _ = x := by rw [hq3', one_mul]
  have hNfpf : ∀ x ∈ N, (q : ZMod v) * x ≠ x := fun x hx => (mem_filter.mp hx).2
  have h3N : 3 ∣ N.card :=
    three_dvd_card_of_order_three_fpf N (fun x => (q : ZMod v) * x) hNmem
      (fun x _ => by calc (q : ZMod v) * ((q : ZMod v) * ((q : ZMod v) * x)) = (q : ZMod v) ^ 3 * x := by ring
        _ = x := by rw [hq3', one_mul]) hNfpf
  have hNsum : ∑ x ∈ N, x = 0 := sum_eq_zero_of_mul_q_fpf N hNmem hNfpf
  have hFsum : ∑ x ∈ F, x = 0 := by
    have hsplit : ∑ x ∈ F, x + ∑ x ∈ N, x = ∑ x ∈ B₀, x := by
      rw [← Finset.sum_union hdisj, hunion]
    rw [hNsum, add_zero, hsum] at hsplit
    exact hsplit
  have h3x : ∀ x ∈ F, (3 : ZMod v) * x = 0 := by
    intro x hx
    have hqx : (q : ZMod v) * x = x := (mem_filter.mp hx).2
    linear_combination x * hv' - ((q : ZMod v) + 2) * hqx
  have hmod : q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases hmod with hq1 | hq2
  · -- Case `q % 3 = 1`: `3 ∣ v`, `F ⊆ {0, h, 2*h}`, `F.card = 2`, `∑ F = 0` forces `F = {h, 2*h}`.
    have h3v : 3 ∣ v := by
      refine Nat.dvd_of_mod_eq_zero ?_
      dsimp [v]
      simp [Nat.add_mod, Nat.pow_mod, hq1]
    let m := v / 3
    have h3m : 3 * m = v := Nat.mul_div_cancel' h3v
    have hmpos : 0 < m := by omega
    let h : ZMod v := (m : ZMod v)
    have hFsub : F ⊆ ({0, h, 2 * h} : Finset (ZMod v)) := by
      intro x hx
      have h3x0 := h3x x hx
      have hcast : ((3 * x.val : ℕ) : ZMod v) = 0 := by
        simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using h3x0
      have hdvd : v ∣ 3 * x.val := (ZMod.natCast_eq_zero_iff (3 * x.val) v).mp hcast
      have hm_dvd : m ∣ x.val := by
        rcases hdvd with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have h3eq : 3 * x.val = 3 * (m * k) := by rw [hk, ← h3m]; ring
        omega
      have hxlt : x.val < 3 * m := by rw [h3m]; exact x.val_lt
      rcases hm_dvd with ⟨k, hk⟩
      have hk_lt : k < 3 := by
        have : m * k < m * 3 := by rw [← hk, mul_comm]; exact hxlt
        exact Nat.lt_of_mul_lt_mul_left this
      have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      simp only [mem_insert, mem_singleton]
      rcases hk3 with rfl | rfl | rfl
      · left; exact ZMod.val_injective v (by rw [hk]; simp)
      · right; left
        exact ZMod.val_injective v (by rw [hk, mul_one]; simp [h, ZMod.val_natCast_of_lt (by omega : m < v)])
      · right; right
        have h2h : (2 * h).val = 2 * m := by
          have : (2 * h : ZMod v) = ((2 * m : ℕ) : ZMod v) := by push_cast [h]; ring
          rw [this, ZMod.val_natCast_of_lt (by omega : 2 * m < v)]
        exact ZMod.val_injective v (by rw [hk, h2h]; ring)
    have hFle3 : F.card ≤ 3 := by
      have h1 : ({0, h, 2 * h} : Finset (ZMod v)).card ≤ ({h, 2 * h} : Finset (ZMod v)).card + 1 :=
        Finset.card_insert_le 0 ({h, 2 * h} : Finset (ZMod v))
      have h2 : ({h, 2 * h} : Finset (ZMod v)).card ≤ ({2 * h} : Finset (ZMod v)).card + 1 :=
        Finset.card_insert_le h ({2 * h} : Finset (ZMod v))
      have h3 : ({2 * h} : Finset (ZMod v)).card = 1 := card_singleton _
      have h4 := card_le_card hFsub
      omega
    have hFcard2 : F.card = 2 := by
      rcases h3N with ⟨k, hk⟩
      omega
    have hh_ne0 : h ≠ 0 := by
      simpa [h] using natCast_ne_of_lt (n := v) (a := m) (b := 0) (by omega) (by omega) (by omega)
    have h2h_ne0 : (2 * h : ZMod v) ≠ 0 := by
      have hcast : (2 * h : ZMod v) = ((2 * m : ℕ) : ZMod v) := by push_cast [h]; ring
      rw [hcast]
      simpa using natCast_ne_of_lt (n := v) (a := 2 * m) (b := 0) (by omega) (by omega) (by omega)
    have hh_ne_2h : h ≠ 2 * h := by
      intro heq; exact hh_ne0 (by linear_combination -heq)
    -- Show `0 ∉ F`: otherwise `F = {0, h}` or `F = {0, 2*h}`, contradicting `∑ F = 0`.
    have h0_notF : (0 : ZMod v) ∉ F := by
      intro h0F
      have hF'card : (F.erase 0).card = 1 := by
        rw [card_erase_of_mem h0F, hFcard2]
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hF'card
      have hFeq : F = insert 0 {y} := by
        rw [← hy, Finset.insert_erase h0F]
      have hy_ne0 : y ≠ 0 := by
        have : y ∈ F.erase 0 := by rw [hy]; exact mem_singleton_self y
        exact (mem_erase.mp this).1
      have hsum_y : y = 0 := by
        rw [hFeq, Finset.sum_insert (by simp [hy_ne0.symm]), Finset.sum_singleton, zero_add] at hFsum
        exact hFsum
      exact hy_ne0 hsum_y
    have h0_notB : (0 : ZMod v) ∉ B₀ := fun h0B =>
      h0_notF (mem_filter.mpr ⟨h0B, by ring⟩)
    -- Hence `F ⊆ {h, 2*h}` with equal cardinality `2`, so `F = {h, 2*h}`.
    have hFsub2 : F ⊆ ({h, 2 * h} : Finset (ZMod v)) := by
      intro x hx
      have h3 := hFsub hx
      simp only [mem_insert, mem_singleton] at h3 ⊢
      rcases h3 with rfl | rfl | rfl
      · exact absurd hx h0_notF
      · left; rfl
      · right; rfl
    have hFeq2 : F = ({h, 2 * h} : Finset (ZMod v)) :=
      Finset.eq_of_subset_of_card_le hFsub2 (by rw [card_pair hh_ne_2h, hFcard2])
    refine ⟨h0_notB, fun _ => ?_⟩
    have hhF : h ∈ F := by rw [hFeq2]; exact mem_insert_self h _
    have h2hF : 2 * h ∈ F := by rw [hFeq2]; exact mem_insert_of_mem (mem_singleton_self _)
    refine ⟨(mem_filter.mp hhF).1, ?_⟩
    have h2h_cast : ((2 * m : ℕ) : ZMod v) = 2 * h := by push_cast [h]; ring
    rw [h2h_cast]
    exact (mem_filter.mp h2hF).1
  · -- Case `q % 3 = 2`: `gcd(3, v) = 1`, so `F ⊆ {0}` and `3 ∣ F.card`, forcing `F = ∅` and `0 ∉ B₀`.
    have hcop3 : Nat.Coprime 3 v := by
      refine (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr ?_
      intro h3v
      have hmod0 : v % 3 = 0 := Nat.mod_eq_zero_of_dvd h3v
      dsimp [v] at hmod0
      simp [Nat.add_mod, Nat.pow_mod, hq2] at hmod0
    have hFsub : F ⊆ ({0} : Finset (ZMod v)) := by
      intro x hx
      rw [mem_singleton]
      exact mul_left_injective_zmod hcop3 (by simpa using h3x x hx)
    have hFle1 : F.card ≤ 1 := (card_le_card hFsub).trans (by simp)
    have hF0 : F.card = 0 := by
      rcases h3N with ⟨k, hk⟩
      omega
    refine ⟨?_, fun h1 => by omega⟩
    intro h0B
    have h0F : (0 : ZMod v) ∈ F := mem_filter.mpr ⟨h0B, by ring⟩
    have := Finset.card_pos.mpr ⟨0, h0F⟩
    omega

/-- Baer's odd-order oval bound (secant form): in any odd-order planar cyclic PDS `B₀`,
at most 2 elements `a ∈ B₀` satisfy `2 * a + s ∈ B₀` (equivalently, no 3 distinct elements
`a₁, a₂, a₃ ∈ B₀` have `b₁ - 2 * a₁ = b₂ - 2 * a₂ = b₃ - 2 * a₃` with `bᵢ ∈ B₀`). -/
@[category research solved, AMS 5 11]
theorem zmodPDS_odd_order_no_three_oval {n : ℕ} [NeZero n] {B : Finset (ZMod n)}
    (hB : Scratch329.IsZModPDS B) (hodd : Odd (B.card - 1)) (hodd_n : Odd n)
    {a₁ a₂ a₃ b₁ b₂ b₃ : ZMod n}
    (ha₁ : a₁ ∈ B) (ha₂ : a₂ ∈ B) (ha₃ : a₃ ∈ B)
    (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (hb₃ : b₃ ∈ B)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (heq12 : b₁ - 2 * a₁ = b₂ - 2 * a₂)
    (heq13 : b₁ - 2 * a₁ = b₃ - 2 * a₃) : False := by
  have hcop2 : Nat.Coprime 2 n := Nat.coprime_two_left.mpr hodd_n
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime 2 n).mpr hcop2
  have hu2 : (u : ZMod n) = 2 := by simpa using hu
  let s : ZMod n := b₁ - 2 * a₁
  let t : ZMod n := ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * s
  have h2t : 2 * t = s := by
    dsimp [t]
    rw [← hu2, ← mul_assoc, Units.mul_inv, one_mul]
  have hmem : ∀ a b : ZMod n, a ∈ B → b ∈ B → b - 2 * a = s →
      a + t ∈ Scratch329.lineAbsPts B t := by
    intro a b ha hb hs
    refine mem_filter.mpr ⟨mem_univ _, by simpa using ha, ?_⟩
    have h2 : 2 * (a + t) = b := by linear_combination h2t - hs
    rwa [h2]
  have hx₁ : a₁ + t ∈ Scratch329.lineAbsPts B t := hmem a₁ b₁ ha₁ hb₁ rfl
  have hx₂ : a₂ + t ∈ Scratch329.lineAbsPts B t := hmem a₂ b₂ ha₂ hb₂ heq12.symm
  have hx₃ : a₃ + t ∈ Scratch329.lineAbsPts B t := hmem a₃ b₃ ha₃ hb₃ heq13.symm
  have hne12 : a₁ + t ≠ a₂ + t := fun h => h12 (add_right_cancel h)
  have hne13 : a₁ + t ≠ a₃ + t := fun h => h13 (add_right_cancel h)
  have hne23 : a₂ + t ≠ a₃ + t := fun h => h23 (add_right_cancel h)
  by_cases htan : -2 * t ∈ B
  · have h1 := Scratch329.zmodPDS_absLine_unique_abs hB htan (mem_filter.mp hx₁).2.1 (mem_filter.mp hx₁).2.2
    have h2 := Scratch329.zmodPDS_absLine_unique_abs hB htan (mem_filter.mp hx₂).2.1 (mem_filter.mp hx₂).2.2
    exact hne12 (h1.trans h2.symm)
  · have htp : t ≠ -(a₁ + t) := by
      intro heq
      apply htan
      have : -2 * t = 2 * (a₁ + t) := by linear_combination -2 * heq
      rw [this]
      exact (mem_filter.mp hx₁).2.2
    have hcard2 := Scratch329.zmodPDS_odd_order_line_abs_card hB hodd
      (mem_filter.mp hx₁).2.2 (mem_filter.mp hx₁).2.1 htp
    have hsub : ({a₁ + t, a₂ + t, a₃ + t} : Finset (ZMod n)) ⊆ Scratch329.lineAbsPts B t := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hnot1 : a₁ + t ∉ ({a₂ + t, a₃ + t} : Finset (ZMod n)) := by
      simp only [mem_insert, mem_singleton]; push Not; exact ⟨hne12, hne13⟩
    have hnot2 : a₂ + t ∉ ({a₃ + t} : Finset (ZMod n)) := by
      simp only [mem_singleton]; exact hne23
    have hcard3 : ({a₁ + t, a₂ + t, a₃ + t} : Finset (ZMod n)).card = 3 := by
      rw [card_insert_of_notMem hnot1, card_insert_of_notMem hnot2, card_singleton]
    have hle := card_le_card hsub
    omega

/-- Baer's odd-order oval bound (tangent form): if `-s ∈ B` (where `s = b₁ - 2 * a₁`),
no two distinct `a₁, a₂ ∈ B` satisfy `b₁ - 2 * a₁ = b₂ - 2 * a₂ = s` with `b₁, b₂ ∈ B`. -/
@[category research solved, AMS 5 11]
theorem zmodPDS_odd_order_no_two_tangent {n : ℕ} [NeZero n] {B : Finset (ZMod n)}
    (hB : Scratch329.IsZModPDS B) (hodd_n : Odd n)
    {a₁ a₂ b₁ b₂ ns : ZMod n}
    (ha₁ : a₁ ∈ B) (ha₂ : a₂ ∈ B) (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (hns : ns ∈ B)
    (h12 : a₁ ≠ a₂)
    (heq1 : b₁ - 2 * a₁ = -ns)
    (heq2 : b₂ - 2 * a₂ = -ns) : False := by
  have hcop2 : Nat.Coprime 2 n := Nat.coprime_two_left.mpr hodd_n
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime 2 n).mpr hcop2
  have hu2 : (u : ZMod n) = 2 := by simpa using hu
  let t : ZMod n := ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * (-ns)
  have h2t : 2 * t = -ns := by
    dsimp [t]
    rw [← hu2, ← mul_assoc, Units.mul_inv, one_mul]
  have htan : -2 * t ∈ B := by
    have : -2 * t = ns := by linear_combination -h2t
    rwa [this]
  have h2x1 : 2 * (a₁ + t) ∈ B := by
    have : 2 * (a₁ + t) = b₁ := by linear_combination h2t - heq1
    rw [this]; exact hb₁
  have h2x2 : 2 * (a₂ + t) ∈ B := by
    have : 2 * (a₂ + t) = b₂ := by linear_combination h2t - heq2
    rw [this]; exact hb₂
  have h1 := Scratch329.zmodPDS_absLine_unique_abs hB htan (t := t) (x := a₁ + t)
    (by simpa using ha₁) h2x1
  have h2 := Scratch329.zmodPDS_absLine_unique_abs hB htan (t := t) (x := a₂ + t)
    (by simpa using ha₂) h2x2
  exact h12 (add_right_cancel (h1.trans h2.symm))

/-- Universal 2-avoidance theorem for odd-order canonical translates: for EVERY odd order `q`,
every `q`-fixed element `h : ZMod (q ^ 2 + q + 1)`, and every non-fixed `b ∈ B₀` (`q * b ≠ b`),
we have `2 * b + h ∉ B₀`. -/
@[category research solved, AMS 5 11]
theorem zmodPDS_canonical_two_avoidance {q : ℕ} (hq : Odd q)
    {B₀ : Finset (ZMod (q ^ 2 + q + 1))}
    (hB₀ : Scratch329.IsZModPDS B₀) (hcard : B₀.card = q + 1)
    (hqfix : ∀ x ∈ B₀, (q : ZMod (q ^ 2 + q + 1)) * x ∈ B₀)
    {h b : ZMod (q ^ 2 + q + 1)}
    (hh : (q : ZMod (q ^ 2 + q + 1)) * h = h)
    (hb : b ∈ B₀) (hb_nf : (q : ZMod (q ^ 2 + q + 1)) * b ≠ b) :
    2 * b + h ∉ B₀ := by
  intro h2bh
  let v := q ^ 2 + q + 1
  have : NeZero v := ⟨by positivity⟩
  have hv' : (q : ZMod v) ^ 2 + (q : ZMod v) + 1 = 0 := by
    exact_mod_cast ZMod.natCast_self v
  have hq3 : (q : ZMod v) ^ 3 = 1 := by linear_combination ((q : ZMod v) - 1) * hv'
  have hoddB : Odd (B₀.card - 1) := by rw [hcard, Nat.add_sub_cancel]; exact hq
  have hoddv : Odd v := odd_sq_add_add_one q
  -- The three elements `b, q*b, q^2*b ∈ B₀` are pairwise distinct and all satisfy `bᵢ' - 2*aᵢ = h`.
  have hqb : (q : ZMod v) * b ∈ B₀ := hqfix b hb
  have hq2b : (q : ZMod v) ^ 2 * b ∈ B₀ := by
    have := hqfix _ hqb; convert this using 1; ring
  have h2qb : (q : ZMod v) * (2 * b + h) ∈ B₀ := hqfix _ h2bh
  have h2q2b : (q : ZMod v) ^ 2 * (2 * b + h) ∈ B₀ := by
    have := hqfix _ h2qb; convert this using 1; ring
  have hne1 : b ≠ (q : ZMod v) * b := hb_nf.symm
  have hne2 : b ≠ (q : ZMod v) ^ 2 * b := by
    intro heq
    apply hb_nf
    have := congrArg (fun z => (q : ZMod v) * z) heq
    calc (q : ZMod v) * b = (q : ZMod v) ^ 3 * b := by linear_combination this
      _ = b := by rw [hq3, one_mul]
  have hne3 : (q : ZMod v) * b ≠ (q : ZMod v) ^ 2 * b := by
    intro heq
    apply hb_nf
    have := congrArg (fun z => (q : ZMod v) ^ 2 * z) heq
    have hq4 : (q : ZMod v) ^ 4 = (q : ZMod v) := by
      calc (q : ZMod v) ^ 4 = (q : ZMod v) ^ 3 * (q : ZMod v) := by ring
        _ = (q : ZMod v) := by rw [hq3, one_mul]
    calc (q : ZMod v) * b = (q : ZMod v) ^ 4 * b := by rw [hq4]
      _ = (q : ZMod v) ^ 3 * b := by linear_combination -this
      _ = b := by rw [hq3, one_mul]
  exact zmodPDS_odd_order_no_three_oval hB₀ hoddB hoddv hb hqb hq2b h2bh h2qb h2q2b
    hne1 hne2 hne3
    (by linear_combination -hh)
    (by linear_combination -((q : ZMod v) + 1) * hh)

/-- Cardinality of the `k`-torsion subgroup `{x : ZMod v | (k : ZMod v) * x = 0}` equals
`Nat.gcd k v` for positive `k` and `v`. -/
@[category API, AMS 5 11]
lemma card_mul_eq_zero_zmod {v k : ℕ} [NeZero v] (hk : 0 < k) :
    ((Finset.univ : Finset (ZMod v)).filter (fun x : ZMod v => (k : ZMod v) * x = 0)).card =
      Nat.gcd k v := by
  have hv : 0 < v := NeZero.pos v
  let g := Nat.gcd k v
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left v hk
  have hgv : g ∣ v := Nat.gcd_dvd_right k v
  have hgk : g ∣ k := Nat.gcd_dvd_left k v
  let m := v / g
  have hgm : g * m = v := Nat.mul_div_cancel' hgv
  have hm_pos : 0 < m := by
    have hm_ne : m ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hgm
      omega
    exact Nat.pos_of_ne_zero hm_ne
  have hcop : Nat.Coprime (k / g) m := by
    have := Nat.coprime_div_gcd_div_gcd hg_pos (m := k) (n := v)
    simpa [g, m] using this
  have hcard_range : ((Finset.univ : Finset (ZMod v)).filter
      (fun x : ZMod v => (k : ZMod v) * x = 0)).card = (Finset.range g).card := by
    refine Finset.card_bij (fun (x : ZMod v) _ => x.val / m) ?_ ?_ ?_
    · intro x _
      rw [mem_range]
      have hxlt : x.val < g * m := by rw [hgm]; exact x.val_lt
      exact (Nat.div_lt_iff_lt_mul hm_pos).mpr hxlt
    · intro x₁ hx₁ x₂ hx₂ heq
      have hdvd_m : ∀ x : ZMod v, (k : ZMod v) * x = 0 → m ∣ x.val := by
        intro x hkx
        have hcast : ((k * x.val : ℕ) : ZMod v) = 0 := by
          simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using hkx
        have hv_dvd : v ∣ k * x.val := (ZMod.natCast_eq_zero_iff (k * x.val) v).mp hcast
        have hm_dvd_prod : m ∣ (k / g) * x.val := by
          rcases hv_dvd with ⟨r, hr⟩
          have hkg : g * (k / g) = k := Nat.mul_div_cancel' hgk
          refine ⟨r, ?_⟩
          have : g * (m * r) = g * ((k / g) * x.val) := by
            calc g * (m * r) = (g * m) * r := by ring
              _ = v * r := by rw [hgm]
              _ = k * x.val := hr.symm
              _ = (g * (k / g)) * x.val := by rw [hkg]
              _ = g * ((k / g) * x.val) := by ring
          exact ((Nat.mul_right_inj (by omega : g ≠ 0)).mp this).symm
        exact hcop.symm.dvd_of_dvd_mul_left hm_dvd_prod
      have h1 : m ∣ x₁.val := hdvd_m x₁ (mem_filter.mp hx₁).2
      have h2 : m ∣ x₂.val := hdvd_m x₂ (mem_filter.mp hx₂).2
      exact ZMod.val_injective v (by
        rw [← Nat.div_mul_cancel h1, ← Nat.div_mul_cancel h2, heq])
    · intro r hr
      rw [mem_range] at hr
      have hrm_lt : r * m < v := by
        calc r * m < g * m := Nat.mul_lt_mul_of_pos_right hr hm_pos
          _ = v := hgm
      refine ⟨((r * m : ℕ) : ZMod v), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · have hcast : (k : ZMod v) * ((r * m : ℕ) : ZMod v) = ((k * (r * m) : ℕ) : ZMod v) := by
          push_cast; ring
        rw [hcast, ZMod.natCast_eq_zero_iff]
        have hkg : g * (k / g) = k := Nat.mul_div_cancel' hgk
        refine ⟨(k / g) * r, ?_⟩
        calc k * (r * m) = (g * (k / g)) * (r * m) := by rw [hkg]
          _ = (g * m) * ((k / g) * r) := by ring
          _ = v * ((k / g) * r) := by rw [hgm]
      · rw [ZMod.val_natCast_of_lt hrm_lt, Nat.mul_div_cancel r hm_pos]
  rw [hcard_range, Finset.card_range]

/-- General Hall–Evans–Mann multiplier-relation obstruction: if a canonical planar cyclic
PDS `B₀ ⊆ ZMod (q ^ 2 + q + 1)` admits four multipliers `t₁, t₂, t₃, t₄` with
`t₁ + t₄ = t₂ + t₃`, `t₂ < t₁`, `t₃ < t₁`, and `gcd(t₁ - t₂, v) + gcd(t₁ - t₃, v) ≤ q`,
then no such PDS exists. -/
@[category research solved, AMS 5 11]
theorem not_exists_zmodPDS_of_multiplier_relation {q : ℕ}
    {B₀ : Finset (ZMod (q ^ 2 + q + 1))}
    (hB₀ : Scratch329.IsZModPDS B₀) (hcard : B₀.card = q + 1)
    {t₁ t₂ t₃ t₄ : ℕ}
    (ht₁ : ∀ x ∈ B₀, (t₁ : ZMod (q ^ 2 + q + 1)) * x ∈ B₀)
    (ht₂ : ∀ x ∈ B₀, (t₂ : ZMod (q ^ 2 + q + 1)) * x ∈ B₀)
    (ht₃ : ∀ x ∈ B₀, (t₃ : ZMod (q ^ 2 + q + 1)) * x ∈ B₀)
    (ht₄ : ∀ x ∈ B₀, (t₄ : ZMod (q ^ 2 + q + 1)) * x ∈ B₀)
    (hrel : t₁ + t₄ = t₂ + t₃) (h12 : t₂ < t₁) (h13 : t₃ < t₁)
    (hgcd : Nat.gcd (t₁ - t₂) (q ^ 2 + q + 1) + Nat.gcd (t₁ - t₃) (q ^ 2 + q + 1) ≤ q) :
    False := by
  let v := q ^ 2 + q + 1
  have : NeZero v := ⟨by positivity⟩
  let K₁ := (Finset.univ : Finset (ZMod v)).filter (fun x : ZMod v => ((t₁ - t₂ : ℕ) : ZMod v) * x = 0)
  let K₂ := (Finset.univ : Finset (ZMod v)).filter (fun x : ZMod v => ((t₁ - t₃ : ℕ) : ZMod v) * x = 0)
  have hsub : B₀ ⊆ K₁ ∪ K₂ := by
    intro x hx
    rw [mem_union]
    by_contra hnot
    push Not at hnot
    have hnz1 : ((t₁ - t₂ : ℕ) : ZMod v) * x ≠ 0 := fun h => hnot.1 (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hnz2 : ((t₁ - t₃ : ℕ) : ZMod v) * x ≠ 0 := fun h => hnot.2 (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hdiff : (t₁ : ZMod v) * x - (t₂ : ZMod v) * x = (t₃ : ZMod v) * x - (t₄ : ZMod v) * x := by
      have hcast : (t₁ : ZMod v) + (t₄ : ZMod v) = (t₂ : ZMod v) + (t₃ : ZMod v) := by
        have := congrArg (Nat.cast (R := ZMod v)) hrel
        simpa [Nat.cast_add] using this
      linear_combination x * hcast
    have hsub1 : (t₁ : ZMod v) * x - (t₂ : ZMod v) * x ≠ 0 := by
      have hcast : (t₁ : ZMod v) - (t₂ : ZMod v) = ((t₁ - t₂ : ℕ) : ZMod v) := by
        rw [Nat.cast_sub (le_of_lt h12)]
      intro h
      apply hnz1
      linear_combination h - x * hcast
    have hne13 : (t₁ : ZMod v) * x ≠ (t₃ : ZMod v) * x := by
      have hcast : (t₁ : ZMod v) - (t₃ : ZMod v) = ((t₁ - t₃ : ℕ) : ZMod v) := by
        rw [Nat.cast_sub (le_of_lt h13)]
      intro h
      apply hnz2
      linear_combination h - x * hcast
    exact isZModPDS_no_collision hB₀ (ht₁ x hx) (ht₂ x hx) (ht₃ x hx) (ht₄ x hx) hdiff hsub1 hne13
  have hle : B₀.card ≤ K₁.card + K₂.card :=
    (card_le_card hsub).trans (Finset.card_union_le K₁ K₂)
  have hK₁ : K₁.card = Nat.gcd (t₁ - t₂) v := card_mul_eq_zero_zmod (v := v) (by omega)
  have hK₂ : K₂.card = Nat.gcd (t₁ - t₃) v := card_mul_eq_zero_zmod (v := v) (by omega)
  have hgcd' : Nat.gcd (t₁ - t₂) v + Nat.gcd (t₁ - t₃) v ≤ q := hgcd
  omega

/-- Infinite composite family 1: if `0 < q` and primes `p` and `2 * p - 1` both divide `q`
(e.g. `91 = 7 * 13`, `703 = 19 * 37`, `1891 = 31 * 61`, `2701 = 37 * 73`), then no planar cyclic
perfect difference set of order `q` exists at all (via `(2p - 1) + 1 = p + p`). -/
@[category research solved, AMS 5 11]
theorem not_exists_pds_of_cunningham_pair {q p : ℕ} (hq : 0 < q)
    (hp : p.Prime) (hp2 : (2 * p - 1).Prime) (hd1 : p ∣ q) (hd2 : (2 * p - 1) ∣ q)
    (D : Set ℕ) (hne : D.Nonempty) :
    ¬ IsPerfectDifferenceSet D (q ^ 2 + q + 1) := by
  intro hD
  let v := q ^ 2 + q + 1
  have : NeZero v := ⟨by positivity⟩
  have hp2_ge : 2 ≤ p := hp.two_le
  have hne_p : p ≠ 2 * p - 1 := by
    intro h
    have : p = 1 := by omega
    exact hp.ne_one this
  have hcop : Nat.Coprime p (2 * p - 1) := (Nat.coprime_primes hp hp2).mpr hne_p
  have hprod_dvd : p * (2 * p - 1) ∣ q := hcop.mul_dvd_of_dvd_of_dvd hd1 hd2
  have hq_ge : p * (2 * p - 1) ≤ q := Nat.le_of_dvd hq hprod_dvd
  obtain ⟨d₀, hd₀⟩ := hne
  have hsub1 : (({d₀} : Finset ℕ) : Set ℕ) ⊆ D := by
    intro x hx; simp only [coe_singleton, Set.mem_singleton_iff] at hx; rwa [hx]
  obtain ⟨B, _, hB, hcard1⟩ := pds_to_zmodPDS_subset_card hD hsub1
  have hBq : B.card = q + 1 := zmodPDS_card_eq_succ hB (by simpa using hcard1)
  obtain ⟨c, hB₀, hB₀card, _, hprime, _⟩ := zmodPDS_canonical_translate_sum_zero hq hB hBq
  let B₀ := B.image (· + c)
  have hgcd_le : Nat.gcd (p - 1) v ≤ p - 1 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left (p - 1) v)
  have hbound : Nat.gcd (2 * p - 1 - p) v + Nat.gcd (2 * p - 1 - p) v ≤ q := by
    have hsub_eq : 2 * p - 1 - p = p - 1 := by omega
    rw [hsub_eq]
    have h1 : 2 ≤ 2 * p - 1 := by omega
    have hmul_ge : 2 * p ≤ p * (2 * p - 1) := by nlinarith
    omega
  exact not_exists_zmodPDS_of_multiplier_relation hB₀ hB₀card
    (t₁ := 2 * p - 1) (t₂ := p) (t₃ := p) (t₄ := 1)
    (hprime (2 * p - 1) hp2 hd2) (hprime p hp hd1) (hprime p hp hd1)
    (fun x hx => by simpa using hx)
    (by omega) (by omega) (by omega) hbound

/-- Infinite composite family 2: if `0 < q` and primes `p` and `p ^ 2 - p + 1` both divide `q`
(e.g. `21 = 3 * 7`, `301 = 7 * 43`, `2041 = 13 * 157`), then no planar cyclic perfect difference
set of order `q` exists at all (via `p ^ 2 + 1 = (p ^ 2 - p + 1) + p`). -/
@[category research solved, AMS 5 11]
theorem not_exists_pds_of_quad_pair {q p : ℕ} (hq : 0 < q)
    (hp : p.Prime) (hp2 : (p ^ 2 - p + 1).Prime) (hd1 : p ∣ q) (hd2 : (p ^ 2 - p + 1) ∣ q)
    (D : Set ℕ) (hne : D.Nonempty) :
    ¬ IsPerfectDifferenceSet D (q ^ 2 + q + 1) := by
  intro hD
  let v := q ^ 2 + q + 1
  have : NeZero v := ⟨by positivity⟩
  have hp2_ge : 2 ≤ p := hp.two_le
  have hp_lt_sq : p < p ^ 2 := by nlinarith
  have hquad_ge : 3 ≤ p ^ 2 - p + 1 := by
    have : 2 ≤ p ^ 2 - p := by
      have : p + 2 ≤ p ^ 2 := by nlinarith
      omega
    omega
  have hne_p : p ≠ p ^ 2 - p + 1 := by
    intro h
    have hsq : p ^ 2 + 1 = 2 * p := by omega
    nlinarith
  have hcop : Nat.Coprime p (p ^ 2 - p + 1) := (Nat.coprime_primes hp hp2).mpr hne_p
  have hprod_dvd : p * (p ^ 2 - p + 1) ∣ q := hcop.mul_dvd_of_dvd_of_dvd hd1 hd2
  have hq_ge : p * (p ^ 2 - p + 1) ≤ q := Nat.le_of_dvd hq hprod_dvd
  obtain ⟨d₀, hd₀⟩ := hne
  have hsub1 : (({d₀} : Finset ℕ) : Set ℕ) ⊆ D := by
    intro x hx; simp only [coe_singleton, Set.mem_singleton_iff] at hx; rwa [hx]
  obtain ⟨B, _, hB, hcard1⟩ := pds_to_zmodPDS_subset_card hD hsub1
  have hBq : B.card = q + 1 := zmodPDS_card_eq_succ hB (by simpa using hcard1)
  obtain ⟨c, hB₀, hB₀card, _, hprime, _⟩ := zmodPDS_canonical_translate_sum_zero hq hB hBq
  let B₀ := B.image (· + c)
  have hpfix : ∀ x ∈ B₀, (p : ZMod v) * x ∈ B₀ := hprime p hp hd1
  have hp2fix : ∀ x ∈ B₀, ((p ^ 2 : ℕ) : ZMod v) * x ∈ B₀ := fun x hx => by
    have := hpfix _ (hpfix x hx)
    convert this using 1
    push_cast; ring
  have hcop_pv : Nat.Coprime p v := coprime_sq_add_add_one_of_prime_dvd hp hd1
  have hgcd1 : Nat.gcd (p ^ 2 - (p ^ 2 - p + 1)) v ≤ p - 1 := by
    have hsub1 : p ^ 2 - (p ^ 2 - p + 1) = p - 1 := by omega
    rw [hsub1]
    exact Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left (p - 1) v)
  have hgcd2 : Nat.gcd (p ^ 2 - p) v ≤ p - 1 := by
    have hfac : p ^ 2 - p = p * (p - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one, sq]
    rw [hfac, hcop_pv.gcd_mul_left_cancel]
    exact Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left (p - 1) v)
  have hbound : Nat.gcd (p ^ 2 - (p ^ 2 - p + 1)) v + Nat.gcd (p ^ 2 - p) v ≤ q := by
    have hmul_ge : 3 * p ≤ p * (p ^ 2 - p + 1) := by nlinarith
    omega
  exact not_exists_zmodPDS_of_multiplier_relation hB₀ hB₀card
    (t₁ := p ^ 2) (t₂ := p ^ 2 - p + 1) (t₃ := p) (t₄ := 1)
    hp2fix (hprime (p ^ 2 - p + 1) hp2 hd2) hpfix (fun x hx => by simpa using hx)
    (by omega) (by omega) (by omega) hbound

/-- Infinite composite family 3: if `0 < q` and `133 ∣ q` (`7 * 19 ∣ q`), no planar cyclic
perfect difference set of order `q` exists (via `19 ^ 2 + 1 = 7 ^ 3 + 19`). -/
@[category research solved, AMS 5 11]
theorem not_exists_pds_of_133_dvd {q : ℕ} (hq : 0 < q) (hd : 133 ∣ q)
    (D : Set ℕ) (hne : D.Nonempty) :
    ¬ IsPerfectDifferenceSet D (q ^ 2 + q + 1) := by
  intro hD
  let v := q ^ 2 + q + 1
  have : NeZero v := ⟨by positivity⟩
  have h7 : 7 ∣ q := dvd_trans (by decide : 7 ∣ 133) hd
  have h19 : 19 ∣ q := dvd_trans (by decide : 19 ∣ 133) hd
  have hq_ge : 133 ≤ q := Nat.le_of_dvd hq hd
  obtain ⟨d₀, hd₀⟩ := hne
  have hsub1 : (({d₀} : Finset ℕ) : Set ℕ) ⊆ D := by
    intro x hx; simp only [coe_singleton, Set.mem_singleton_iff] at hx; rwa [hx]
  obtain ⟨B, _, hB, hcard1⟩ := pds_to_zmodPDS_subset_card hD hsub1
  have hBq : B.card = q + 1 := zmodPDS_card_eq_succ hB (by simpa using hcard1)
  obtain ⟨c, hB₀, hB₀card, _, hprime, _⟩ := zmodPDS_canonical_translate_sum_zero hq hB hBq
  let B₀ := B.image (· + c)
  have h7fix : ∀ x ∈ B₀, (7 : ZMod v) * x ∈ B₀ := hprime 7 (by decide) h7
  have h19fix : ∀ x ∈ B₀, (19 : ZMod v) * x ∈ B₀ := hprime 19 (by decide) h19
  have h361fix : ∀ x ∈ B₀, ((361 : ℕ) : ZMod v) * x ∈ B₀ := fun x hx => by
    have := h19fix _ (h19fix x hx); convert this using 1; ring
  have h343fix : ∀ x ∈ B₀, ((343 : ℕ) : ZMod v) * x ∈ B₀ := fun x hx => by
    have := h7fix _ (h7fix _ (h7fix x hx)); convert this using 1; ring
  have hcop19 : Nat.Coprime 19 v := coprime_sq_add_add_one_of_prime_dvd (by decide) h19
  have hgcd1 : Nat.gcd 18 v ≤ 18 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left 18 v)
  have hgcd2 : Nat.gcd 342 v ≤ 18 := by
    have : 342 = 19 * 18 := by decide
    rw [this, hcop19.gcd_mul_left_cancel]
    exact hgcd1
  have hbound : Nat.gcd (361 - 343) v + Nat.gcd (361 - 19) v ≤ q := by
    change Nat.gcd 18 v + Nat.gcd 342 v ≤ q
    omega
  exact not_exists_zmodPDS_of_multiplier_relation hB₀ hB₀card
    (t₁ := 361) (t₂ := 343) (t₃ := 19) (t₄ := 1)
    h361fix h343fix h19fix (fun x hx => by simpa using hx)
    (by decide) (by decide) (by decide) hbound

/-- Mod-`d` residue sum-of-squares law: for any divisor `d ∣ v` (`[NeZero d]`) of `v = q ^ 2 + q + 1`
and any PDS `B ⊆ ZMod v` of size `q + 1`, the residue counts `m r = |{x ∈ B | x ≡ r (mod d)}|`
satisfy `∑ r, m r = q + 1` and `∑ r, (m r) ^ 2 = q + v / d`. -/
@[category research solved, AMS 5 11]
theorem zmodPDS_mod_divisor_sq_sum {q d : ℕ} [NeZero d] (hd : d ∣ q ^ 2 + q + 1)
    {B : Finset (ZMod (q ^ 2 + q + 1))}
    (hB : Scratch329.IsZModPDS B) (hcard : B.card = q + 1) :
    let v := q ^ 2 + q + 1
    let f : ZMod v →+* ZMod d := ZMod.castHom hd (ZMod d)
    (∑ r : ZMod d, (B.filter (fun x => f x = r)).card) = q + 1 ∧
    (∑ r : ZMod d, (B.filter (fun x => f x = r)).card ^ 2) = q + v / d := by
  let v := q ^ 2 + q + 1
  have hv_pos : 0 < v := by positivity
  have hd_pos : 0 < d := NeZero.pos d
  have : NeZero v := ⟨by positivity⟩
  let f : ZMod v →+* ZMod d := ZMod.castHom hd (ZMod d)
  let m : ZMod d → ℕ := fun r => (B.filter (fun x => f x = r)).card
  have hsum1 : ∑ r : ZMod d, m r = q + 1 := by
    have := Finset.card_eq_sum_card_fiberwise (f := f) (s := B) (t := Finset.univ)
      (fun _ _ => mem_univ _)
    simpa [m, hcard] using this.symm
  -- Count pairs `(a, b) ∈ B ×ˢ B` with `f a = f b` in two ways.
  let P := (B ×ˢ B).filter (fun p : ZMod v × ZMod v => f p.1 = f p.2)
  have hP_eq_sum : P.card = ∑ r : ZMod d, m r ^ 2 := by
    have hpart : P = (Finset.univ : Finset (ZMod d)).biUnion
        (fun r => (B.filter (fun x => f x = r)) ×ˢ (B.filter (fun x => f x = r))) := by
      ext ⟨a, b⟩
      simp only [P, mem_filter, mem_product, mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩
        exact ⟨f a, ⟨ha, rfl⟩, ⟨hb, hab.symm⟩⟩
      · rintro ⟨r, ⟨ha, hfa⟩, ⟨hb, hfb⟩⟩
        exact ⟨⟨ha, hb⟩, hfa.trans hfb.symm⟩
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (ZMod d)) : Set (ZMod d))
        (fun r => (B.filter (fun x => f x = r)) ×ˢ (B.filter (fun x => f x = r))) := by
      intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      have hr1 : f a = r₁ := (mem_filter.mp (mem_product.mp h1).1).2
      have hr2 : f a = r₂ := (mem_filter.mp (mem_product.mp h2).1).2
      exact hne (hr1.symm.trans hr2)
    rw [hpart, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.card_product, sq]
  -- Split `P` into diagonal (`p.1 = p.2`) and off-diagonal (`p.1 ≠ p.2`).
  let Pdiag := P.filter (fun p => p.1 = p.2)
  let Poff := P.filter (fun p => p.1 ≠ p.2)
  have hP_split : Pdiag.card + Poff.card = P.card := by
    have hdisj : Disjoint Pdiag Poff := by
      rw [Finset.disjoint_left]
      intro p h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have hunion : Pdiag ∪ Poff = P := by
      ext p; simp only [Pdiag, Poff, mem_union, mem_filter]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hPdiag : Pdiag.card = q + 1 := by
    rw [← hcard]
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp; exact (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (mem_filter.mp hp₁).2
      have h2 := (mem_filter.mp hp₂).2
      ext
      · exact heq
      · rw [← h1, ← h2, heq]
    · intro a ha
      exact ⟨(a, a), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha, ha⟩, rfl⟩, rfl⟩, rfl⟩
  -- Biject `Poff` onto `(ker f).erase 0` via `(a, b) ↦ a - b`.
  let K := (Finset.univ : Finset (ZMod v)).filter (fun z : ZMod v => f z = 0)
  have hPoff : Poff.card = (K.erase 0).card := by
    refine Finset.card_bij (fun p _ => p.1 - p.2) ?_ ?_ ?_
    · intro p hp
      have hp' := mem_filter.mp hp
      have hpP := mem_filter.mp hp'.1
      refine mem_erase.mpr ⟨sub_ne_zero.mpr hp'.2, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      rw [map_sub, hpP.2, sub_self]
    · intro p₁ hp₁ p₂ hp₂ heq
      have hp1' := mem_filter.mp hp₁
      have hp2' := mem_filter.mp hp₂
      have hp1B := mem_product.mp (mem_filter.mp hp1'.1).1
      have hp2B := mem_product.mp (mem_filter.mp hp2'.1).1
      have hnz : p₁.1 - p₁.2 ≠ 0 := sub_ne_zero.mpr hp1'.2
      have h1eq : p₁.1 = p₂.1 := by
        by_contra hne
        exact isZModPDS_no_collision hB hp1B.1 hp1B.2 hp2B.1 hp2B.2 heq hnz hne
      have h2eq : p₁.2 = p₂.2 := by linear_combination h1eq - heq
      exact Prod.ext h1eq h2eq
    · intro z hz
      have hznz : z ≠ 0 := (mem_erase.mp hz).1
      have hzf : f z = 0 := (mem_filter.mp (mem_erase.mp hz).2).2
      obtain ⟨⟨a, b⟩, ⟨ha, hb, hne_ab, hab⟩, _⟩ := hB z hznz
      refine ⟨(a, b), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, ?_⟩, hne_ab⟩, hab⟩
      have : f a - f b = 0 := by rw [← map_sub, hab, hzf]
      exact sub_eq_zero.mp this
  -- Compute `K.card = v / d` via `card_mul_eq_zero_zmod`.
  let k := v / d
  have hdk : d * k = v := Nat.mul_div_cancel' hd
  have hk_pos : 0 < k := by
    have hk_ne : k ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hdk
      omega
    exact Nat.pos_of_ne_zero hk_ne
  have hK_eq : K = (Finset.univ : Finset (ZMod v)).filter (fun z : ZMod v => (k : ZMod v) * z = 0) := by
    ext z
    simp only [K, mem_filter, mem_univ, true_and]
    constructor
    · intro hfz
      have hcast : ((z.val : ℕ) : ZMod d) = 0 := by
        have h1 : f ((z.val : ℕ) : ZMod v) = ((z.val : ℕ) : ZMod d) := map_natCast f z.val
        rwa [ZMod.natCast_zmod_val, hfz] at h1
      have hd_dvd : d ∣ z.val := (ZMod.natCast_eq_zero_iff z.val d).mp hcast
      have hkz_cast : (k : ZMod v) * z = ((k * z.val : ℕ) : ZMod v) := by
        simp [Nat.cast_mul]
      rw [hkz_cast, ZMod.natCast_eq_zero_iff]
      rcases hd_dvd with ⟨r, hr⟩
      exact ⟨r, by rw [hr]; calc k * (d * r) = (d * k) * r := by ring
        _ = v * r := by rw [hdk]⟩
    · intro hkz
      have hkz_cast : ((k * z.val : ℕ) : ZMod v) = 0 := by
        simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using hkz
      have hv_dvd : v ∣ k * z.val := (ZMod.natCast_eq_zero_iff (k * z.val) v).mp hkz_cast
      have hd_dvd : d ∣ z.val := by
        rcases hv_dvd with ⟨r, hr⟩
        refine ⟨r, ?_⟩
        have : k * z.val = k * (d * r) := by
          calc k * z.val = v * r := hr
            _ = (d * k) * r := by rw [hdk]
            _ = k * (d * r) := by ring
        exact (Nat.mul_right_inj (by omega : k ≠ 0)).mp this
      have h0d : ((z.val : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff z.val d).mpr hd_dvd
      have h1 : f ((z.val : ℕ) : ZMod v) = ((z.val : ℕ) : ZMod d) := map_natCast f z.val
      rwa [ZMod.natCast_zmod_val] at h1
  have hKcard : K.card = k := by
    rw [hK_eq, card_mul_eq_zero_zmod (v := v) hk_pos]
    exact Nat.gcd_eq_left ⟨d, by rw [mul_comm, hdk]⟩
  have h0K : (0 : ZMod v) ∈ K := mem_filter.mpr ⟨mem_univ _, map_zero f⟩
  have hKerase : (K.erase 0).card = k - 1 := by
    rw [card_erase_of_mem h0K, hKcard]
  refine ⟨hsum1, ?_⟩
  change ∑ r : ZMod d, m r ^ 2 = q + k
  omega

/-- At order `q = 23` (`v = 553 = 7 * 79`), the canonical `23`-invariant translate `B₀` contains
NO element divisible by `7` (`x.val % 7 ≠ 0` for all `x ∈ B₀`), forced unconditionally by the
mod-`7` sum-of-squares law `m₀² + 3 m₁² + 3 m₃² = 102` with `3 ∣ m₀`. -/
@[category research solved, AMS 5 11]
theorem zmodPDS_order_23_no_seven_dvd {B₀ : Finset (ZMod 553)}
    (hB₀ : Scratch329.IsZModPDS B₀) (hcard : B₀.card = 24)
    (hsum : ∑ x ∈ B₀, x = 0)
    (h23fix : ∀ x ∈ B₀, (23 : ZMod 553) * x ∈ B₀) :
    ∀ x ∈ B₀, x.val % 7 ≠ 0 := by
  have h0not : (0 : ZMod 553) ∉ B₀ :=
    (zmodPDS_canonical_fixed_points (q := 23) (by decide) hcard hsum h23fix).1
  let f : ZMod 553 →+* ZMod 7 := ZMod.castHom (by decide : 7 ∣ 553) (ZMod 7)
  let m : ZMod 7 → ℕ := fun r => (B₀.filter (fun x => f x = r)).card
  have hsq := zmodPDS_mod_divisor_sq_sum (q := 23) (d := 7) (by decide) hB₀ hcard
  have hsum1 : ∑ r : ZMod 7, m r = 24 := hsq.1
  have hsum2 : ∑ r : ZMod 7, m r ^ 2 = 102 := hsq.2
  -- Multiplication by `23` bijects fiber `r` onto fiber `2 * r` (since `23 ≡ 2 mod 7`).
  have hfib_eq : ∀ r : ZMod 7, m r = m (2 * r) := by
    intro r
    have hcop23 : Nat.Coprime 23 553 := by decide
    have hinj : Function.Injective (fun x : ZMod 553 => (23 : ZMod 553) * x) :=
      mul_left_injective_zmod hcop23
    have h23_cube : (23 : ZMod 553) ^ 3 = 1 := by decide
    have hf23 : f (23 : ZMod 553) = (2 : ZMod 7) := by decide
    refine Finset.card_bij (fun x _ => (23 : ZMod 553) * x) ?_ ?_ ?_
    · intro x hx
      have hx' := mem_filter.mp hx
      refine mem_filter.mpr ⟨h23fix x hx'.1, ?_⟩
      rw [map_mul, hf23, hx'.2]
    · intro x₁ _ x₂ _ h; exact hinj h
    · intro y hy
      have hy' := mem_filter.mp hy
      let x := (23 : ZMod 553) ^ 2 * y
      have hxB : x ∈ B₀ := by
        have := h23fix _ (h23fix y hy'.1); convert this using 1; ring
      have h23x : (23 : ZMod 553) * x = y := by
        dsimp [x]
        calc (23 : ZMod 553) * ((23 : ZMod 553) ^ 2 * y) = (23 : ZMod 553) ^ 3 * y := by ring
          _ = y := by rw [h23_cube, one_mul]
      have hfx : f x = r := by
        have h1 : (2 : ZMod 7) * f x = (2 : ZMod 7) * r := by
          calc (2 : ZMod 7) * f x = f (23 : ZMod 553) * f x := by rw [hf23]
            _ = f ((23 : ZMod 553) * x) := (map_mul f _ _).symm
            _ = f y := by rw [h23x]
            _ = 2 * r := hy'.2
        have h4 : (4 : ZMod 7) * (2 : ZMod 7) = 1 := by decide
        calc f x = ((4 : ZMod 7) * 2) * f x := by rw [h4, one_mul]
          _ = 4 * (2 * f x) := by ring
          _ = 4 * (2 * r) := by rw [h1]
          _ = ((4 : ZMod 7) * 2) * r := by ring
          _ = r := by rw [h4, one_mul]
      exact ⟨x, mem_filter.mpr ⟨hxB, hfx⟩, h23x⟩
  have hm12 : m 1 = m 2 := by simpa using hfib_eq 1
  have hm24 : m 2 = m 4 := by
    have h1 := hfib_eq 2; rw [(by decide : (2 : ZMod 7) * 2 = 4)] at h1; exact h1
  have hm36 : m 3 = m 6 := by
    have h1 := hfib_eq 3; rw [(by decide : (2 : ZMod 7) * 3 = 6)] at h1; exact h1
  have hm65 : m 6 = m 5 := by
    have h1 := hfib_eq 6; rw [(by decide : (2 : ZMod 7) * 6 = 5)] at h1; exact h1
  have huniv7 : (Finset.univ : Finset (ZMod 7)) = {0, 1, 2, 3, 4, 5, 6} := by decide
  rw [huniv7] at hsum1 hsum2
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hsum1 hsum2
  -- Show `3 ∣ m 0` because `23` acts fixed-point-freely of order 3 on fiber `0` (as `0 ∉ B₀`).
  have h3m0 : 3 ∣ m 0 := by
    refine three_dvd_card_of_order_three_fpf (B₀.filter (fun x => f x = 0))
      (fun x => (23 : ZMod 553) * x) ?_ ?_ ?_
    · intro x hx
      have hx' := mem_filter.mp hx
      refine mem_filter.mpr ⟨h23fix x hx'.1, ?_⟩
      rw [map_mul, hx'.2, mul_zero]
    · intro x _
      have h23_3 : (23 : ZMod 553) ^ 3 = 1 := by decide
      calc (23 : ZMod 553) * ((23 : ZMod 553) * ((23 : ZMod 553) * x)) =
            (23 : ZMod 553) ^ 3 * x := by ring
        _ = x := by rw [h23_3, one_mul]
    · intro x hx heq
      have hx' := mem_filter.mp hx
      have h22x : (22 : ZMod 553) * x = 0 := by linear_combination heq
      have hcop22 : Nat.Coprime 22 553 := by decide
      have hx0 : x = 0 := mul_left_injective_zmod hcop22 (by simpa using h22x)
      exact h0not (hx0 ▸ hx'.1)
  have hm0_eq0 : m 0 = 0 := by
    rcases h3m0 with ⟨k, hk⟩
    have hlin : k + m 1 + m 3 = 8 := by omega
    have hquad : 3 * k ^ 2 + m 1 ^ 2 + m 3 ^ 2 = 34 := by
      rw [hk, ← hm24, ← hm12, ← hm65, ← hm36] at hsum2
      linarith
    have hfin : ∀ k a b : Fin 9, k.val + a.val + b.val = 8 →
        3 * k.val ^ 2 + a.val ^ 2 + b.val ^ 2 = 34 → k.val = 0 := by decide
    have hk0 : k = 0 := hfin ⟨k, by omega⟩ ⟨m 1, by omega⟩ ⟨m 3, by omega⟩ hlin hquad
    omega
  intro x hx hmod0
  have hfx0 : f x = 0 := by
    have hdvd : 7 ∣ x.val := Nat.dvd_of_mod_eq_zero hmod0
    have h07 : ((x.val : ℕ) : ZMod 7) = 0 := (ZMod.natCast_eq_zero_iff x.val 7).mpr hdvd
    have h1 : f ((x.val : ℕ) : ZMod 553) = ((x.val : ℕ) : ZMod 7) := map_natCast f x.val
    rwa [ZMod.natCast_zmod_val, h07] at h1
  have hmem : x ∈ B₀.filter (fun z => f z = 0) := mem_filter.mpr ⟨hx, hfx0⟩
  have hpos : 0 < m 0 := Finset.card_pos.mpr ⟨x, hmem⟩
  omega

end Round2StructuralTheorems

/-! ### Companion Sidon Set `{0, 1, 4, 11}` (Separate Block Below Locked Statements) -/

section Companion01411

/-- Companion `{0, 1, 4, 11}`: no perfect difference set of even order `q` contains
`{0, 1, 4, 11}`. Unlike `{0, 1, 3, 11}`, `{0, 1, 4, 11}` does not trigger Baer's even-order
polarity obstruction directly, so we use Hall's First Multiplier Theorem for `p = 2`:
`4*(c+1) - 4*c = 4 = (c+4) - c` forces `3*c = 0`, which yields the universal collision
`32*(c+1) - 2*(c+11) = 10 = (c+11) - (c+1)` for all even `q ≥ 6`. -/
@[category research solved, AMS 5 11]
theorem not_embeds_0_1_4_11_even_order (q : ℕ) (hq : Even q) (D : Set ℕ)
    (hsub : (({0, 1, 4, 11} : Finset ℕ) : Set ℕ) ⊆ D) :
    ¬ IsPerfectDifferenceSet D (q ^ 2 + q + 1) := by
  intro hD
  let v := q ^ 2 + q + 1
  have : NeZero v := ⟨by positivity⟩
  obtain ⟨B, hBD, hB, hcard4⟩ := pds_to_zmodPDS_subset_card hD hsub
  have hS4 : (({0, 1, 4, 11} : Finset ℕ)).card = 4 := by decide
  rw [hS4] at hcard4
  have hBq : B.card = q + 1 := zmodPDS_card_eq_succ hB (by omega)
  have hq4 : 4 ≤ q := by
    rcases hq with ⟨k, hk⟩
    omega
  have hv21 : 21 ≤ v := by dsimp [v]; nlinarith
  have h2q : 2 ∣ q := even_iff_two_dvd.mp hq
  obtain ⟨c, hB₀, _, hprime, _⟩ := zmodPDS_canonical_translate (by omega) hB hBq
  let B₀ := B.image (· + c)
  have hmem : ∀ a ∈ ({0, 1, 4, 11} : Finset ℕ), ((a : ZMod v) + c) ∈ B₀ := fun a ha =>
    mem_image.mpr ⟨(a : ZMod v), hBD a (hsub ha), rfl⟩
  have hc : c ∈ B₀ := by simpa using hmem 0 (by decide)
  have hc1 : (1 : ZMod v) + c ∈ B₀ := by simpa using hmem 1 (by decide)
  have hc4 : (4 : ZMod v) + c ∈ B₀ := by simpa using hmem 4 (by decide)
  have hc11 : (11 : ZMod v) + c ∈ B₀ := by simpa using hmem 11 (by decide)
  have h2fix : ∀ x ∈ B₀, (2 : ZMod v) * x ∈ B₀ := hprime 2 Nat.prime_two h2q
  have h4fix : ∀ x ∈ B₀, (4 : ZMod v) * x ∈ B₀ := fun x hx => by
    have := h2fix _ (h2fix x hx); convert this using 1; ring
  have h3c : (3 : ZMod v) * c = 0 := by
    have h4eq : (4 : ZMod v) * ((1 : ZMod v) + c) = (4 : ZMod v) + c := by
      by_contra hne
      have h4nz : (4 : ZMod v) * ((1 : ZMod v) + c) - (4 : ZMod v) * c ≠ 0 := by
        have h : (4 : ZMod v) ≠ 0 := by
          simpa using natCast_ne_of_lt (n := v) (a := 4) (b := 0) (by omega) (by omega) (by omega)
        intro heq; exact h (by linear_combination heq)
      exact isZModPDS_no_collision hB₀ (h4fix _ hc1) (h4fix _ hc) hc4 hc (by ring) h4nz hne
    linear_combination h4eq
  by_cases hq_eq : q = 4
  · subst hq_eq
    have hB₀' : Scratch329.IsZModPDS (B₀ : Finset (ZMod 21)) := hB₀
    have hc' : (c : ZMod 21) ∈ (B₀ : Finset (ZMod 21)) := hc
    have hc1' : (1 : ZMod 21) + c ∈ (B₀ : Finset (ZMod 21)) := hc1
    have hc11' : (11 : ZMod 21) + c ∈ (B₀ : Finset (ZMod 21)) := hc11
    have h2fix' : ∀ x ∈ (B₀ : Finset (ZMod 21)), (2 : ZMod 21) * x ∈ (B₀ : Finset (ZMod 21)) := h2fix
    have h4fix' : ∀ x ∈ (B₀ : Finset (ZMod 21)), (4 : ZMod 21) * x ∈ (B₀ : Finset (ZMod 21)) := h4fix
    have h3c' : (3 : ZMod 21) * c = 0 := h3c
    have hc_cases : (c : ZMod 21) = 0 ∨ (c : ZMod 21) = 7 ∨ (c : ZMod 21) = 14 := by
      have h3nat : ((3 * (c : ZMod 21).val : ℕ) : ZMod 21) = 0 := by
        simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using h3c'
      have hdvd : 21 ∣ 3 * (c : ZMod 21).val :=
        (ZMod.natCast_eq_zero_iff (3 * (c : ZMod 21).val) 21).mp h3nat
      have hlt : (c : ZMod 21).val < 21 := (c : ZMod 21).val_lt
      have hval : (c : ZMod 21).val = 0 ∨ (c : ZMod 21).val = 7 ∨ (c : ZMod 21).val = 14 := by
        rcases hdvd with ⟨m, hm⟩; omega
      rcases hval with h | h | h
      · left; exact ZMod.val_injective 21 (by rw [h]; rfl)
      · right; left; exact ZMod.val_injective 21 (by rw [h]; rfl)
      · right; right; exact ZMod.val_injective 21 (by rw [h]; rfl)
    rcases hc_cases with hc0 | hc7 | hc14
    · rw [hc0] at hc' hc1'
      exact isZModPDS_no_collision hB₀' (h2fix' _ hc1') hc1' hc1' hc'
        (by decide) (by decide) (by decide)
    · rw [hc7] at hc' hc1'
      have h8c1 := h2fix' _ (h4fix' _ hc1')
      exact isZModPDS_no_collision hB₀' (h2fix' _ hc') hc1' hc' h8c1
        (by decide) (by decide) (by decide)
    · rw [hc14] at hc' hc1' hc11'
      exact isZModPDS_no_collision hB₀' (h2fix' _ hc11') (h2fix' _ hc') hc1' hc'
        (by decide) (by decide) (by decide)
  · have hq6 : 6 ≤ q := by
      rcases hq with ⟨k, hk⟩
      omega
    have hv43 : 43 ≤ v := by dsimp [v]; nlinarith
    have h32c1 : (32 : ZMod v) * ((1 : ZMod v) + c) ∈ B₀ := by
      have := h4fix _ (h4fix _ (h2fix _ hc1))
      convert this using 1; ring
    have h2c11 : (2 : ZMod v) * ((11 : ZMod v) + c) ∈ B₀ := h2fix _ hc11
    have hdiff : (32 : ZMod v) * ((1 : ZMod v) + c) - (2 : ZMod v) * ((11 : ZMod v) + c) =
        ((11 : ZMod v) + c) - ((1 : ZMod v) + c) := by
      linear_combination 10 * h3c
    have hnz : (32 : ZMod v) * ((1 : ZMod v) + c) - (2 : ZMod v) * ((11 : ZMod v) + c) ≠ 0 := by
      rw [hdiff]
      have h : (10 : ZMod v) ≠ 0 := by
        simpa using natCast_ne_of_lt (n := v) (a := 10) (b := 0) (by omega) (by omega) (by omega)
      intro heq; exact h (by linear_combination heq)
    have hne : (32 : ZMod v) * ((1 : ZMod v) + c) ≠ (11 : ZMod v) + c := by
      intro heq
      have h63 : (63 : ZMod v) = 0 := by linear_combination 3 * heq - 31 * h3c
      have hdvd : v ∣ 63 := (ZMod.natCast_eq_zero_iff 63 v).mp (by simpa using h63)
      have hvle : v ≤ 63 := Nat.le_of_dvd (by decide) hdvd
      have hq6' : q = 6 := by
        rcases hq with ⟨k, hk⟩
        dsimp [v] at hvle
        have hk3 : k = 3 := by rw [hk] at hvle hq6; nlinarith
        omega
      subst hq6'
      norm_num [v] at hdvd
    exact isZModPDS_no_collision hB₀ h32c1 h2c11 hc11 hc1 hdiff hnz hne

/-- Companion `{0, 1, 4, 11}`: no perfect difference set modulo `q ^ 2 + q + 1` with `7 ∣ q` and
`q % 3 = 1` (in particular, every power `q = 7 ^ k`) contains `{0, 1, 4, 11}`. -/
@[category research solved, AMS 5 11]
theorem not_embeds_0_1_4_11_of_seven_dvd_mod_three (q : ℕ) (hq7 : 7 ∣ q) (hq3 : q % 3 = 1)
    (D : Set ℕ) (hsub : (({0, 1, 4, 11} : Finset ℕ) : Set ℕ) ⊆ D) :
    ¬ IsPerfectDifferenceSet D (q ^ 2 + q + 1) := by
  rcases Nat.even_or_odd q with heven | hodd
  · exact not_embeds_0_1_4_11_even_order q heven D hsub
  · intro hD
    let v := q ^ 2 + q + 1
    have : NeZero v := ⟨by positivity⟩
    have hq_ge7 : 7 ≤ q := by
      rcases hq7 with ⟨k, rfl⟩
      rcases hodd with ⟨m, hm⟩
      omega
    have hv57 : 57 ≤ v := by dsimp [v]; nlinarith
    have h3v : 3 ∣ v := by
      refine Nat.dvd_of_mod_eq_zero ?_
      dsimp [v]
      simp [Nat.add_mod, Nat.pow_mod, hq3]
    obtain ⟨B, hBD, hB, hcard4⟩ := pds_to_zmodPDS_subset_card hD hsub
    have hBq : B.card = q + 1 := zmodPDS_card_eq_succ hB (by
      have hS4 : (({0, 1, 4, 11} : Finset ℕ)).card = 4 := by decide
      omega)
    obtain ⟨c, hB₀, _, hprime, _⟩ := zmodPDS_canonical_translate (by omega) hB hBq
    let B₀ := B.image (· + c)
    have hmem : ∀ a ∈ ({0, 1, 4, 11} : Finset ℕ), ((a : ZMod v) + c) ∈ B₀ := fun a ha =>
      mem_image.mpr ⟨(a : ZMod v), hBD a (hsub ha), rfl⟩
    have hc : c ∈ B₀ := by simpa using hmem 0 (by decide)
    have hc1 : (1 : ZMod v) + c ∈ B₀ := by simpa using hmem 1 (by decide)
    have hc4 : (4 : ZMod v) + c ∈ B₀ := by simpa using hmem 4 (by decide)
    have hc11 : (11 : ZMod v) + c ∈ B₀ := by simpa using hmem 11 (by decide)
    have h7fix : ∀ x ∈ B₀, (7 : ZMod v) * x ∈ B₀ := hprime 7 (by decide) hq7
    have h7eq : (7 : ZMod v) * ((1 : ZMod v) + c) = (11 : ZMod v) + c := by
      by_contra hne
      have h7nz : (7 : ZMod v) * ((1 : ZMod v) + c) - (7 : ZMod v) * c ≠ 0 := by
        have h : (7 : ZMod v) ≠ 0 := by
          simpa using natCast_ne_of_lt (n := v) (a := 7) (b := 0) (by omega) (by omega) (by omega)
        intro heq; exact h (by linear_combination heq)
      exact isZModPDS_no_collision hB₀ (h7fix _ hc1) (h7fix _ hc) hc11 hc4 (by ring) h7nz hne
    have h2eq : (2 : ZMod v) * ((3 : ZMod v) * c - 2) = 0 := by linear_combination h7eq
    have h3c2 : (3 : ZMod v) * c = 2 := by
      have h0 : (3 : ZMod v) * c - 2 = 0 :=
        mul_left_injective_zmod (Nat.coprime_two_left.mpr (odd_sq_add_add_one q)) (by simpa using h2eq)
      linear_combination h0
    have hcast : ((3 * c.val : ℕ) : ZMod v) = ((2 : ℕ) : ZMod v) := by
      simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using h3c2
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega)] at hval
    rcases h3v with ⟨m, hm⟩
    rw [hm, Nat.mul_mod_mul_left] at hval
    omega

/-- Companion `{0, 1, 4, 11}`: no perfect difference set modulo `q ^ 2 + q + 1` with `11 ∣ q` and
`¬ 3 ∣ q` (in particular, every power `q = 11 ^ k`) contains `{0, 1, 4, 11}`. -/
@[category research solved, AMS 5 11]
theorem not_embeds_0_1_4_11_of_eleven_dvd (q : ℕ) (hq : 11 ∣ q) (h3 : ¬ 3 ∣ q) (D : Set ℕ)
    (hsub : (({0, 1, 4, 11} : Finset ℕ) : Set ℕ) ⊆ D) :
    ¬ IsPerfectDifferenceSet D (q ^ 2 + q + 1) := by
  rcases Nat.even_or_odd q with heven | hodd
  · exact not_embeds_0_1_4_11_even_order q heven D hsub
  · intro hD
    let v := q ^ 2 + q + 1
    have : NeZero v := ⟨by positivity⟩
    have hq11 : 11 ≤ q := by
      rcases hq with ⟨k, rfl⟩
      rcases hodd with ⟨m, hm⟩
      omega
    have hv133 : 133 ≤ v := by dsimp [v]; nlinarith
    obtain ⟨B, hBD, hB, hcard4⟩ := pds_to_zmodPDS_subset_card hD hsub
    have hBq : B.card = q + 1 := zmodPDS_card_eq_succ hB (by
      have hS4 : (({0, 1, 4, 11} : Finset ℕ)).card = 4 := by decide
      omega)
    obtain ⟨c, hB₀, hB₀card, hprime, hqfix⟩ := zmodPDS_canonical_translate (by omega) hB hBq
    let B₀ := B.image (· + c)
    have hmem : ∀ a ∈ ({0, 1, 4, 11} : Finset ℕ), ((a : ZMod v) + c) ∈ B₀ := fun a ha =>
      mem_image.mpr ⟨(a : ZMod v), hBD a (hsub ha), rfl⟩
    have hc : c ∈ B₀ := by simpa using hmem 0 (by decide)
    have hc1 : (1 : ZMod v) + c ∈ B₀ := by simpa using hmem 1 (by decide)
    have hc11 : (11 : ZMod v) + c ∈ B₀ := by simpa using hmem 11 (by decide)
    have h11fix : ∀ x ∈ B₀, (11 : ZMod v) * x ∈ B₀ := hprime 11 (by decide) hq
    have hc0 : c = 0 := by
      have h11eq : (11 : ZMod v) * ((1 : ZMod v) + c) = (11 : ZMod v) + c := by
        by_contra hne
        have h11nz : (11 : ZMod v) * ((1 : ZMod v) + c) - (11 : ZMod v) * c ≠ 0 := by
          have h : (11 : ZMod v) ≠ 0 := by
            simpa using natCast_ne_of_lt (n := v) (a := 11) (b := 0) (by omega) (by omega) (by omega)
          intro heq; exact h (by linear_combination heq)
        exact isZModPDS_no_collision hB₀ (h11fix _ hc1) (h11fix _ hc) hc11 hc (by ring) h11nz hne
      have h10c : (10 : ZMod v) * c = 0 := by linear_combination h11eq
      have hcop10 : Nat.Coprime 10 v := by
        have h2 : Nat.Coprime 2 v := Nat.coprime_two_left.mpr (odd_sq_add_add_one q)
        have h5 : Nat.Coprime 5 v := coprime_five_sq_add_add_one q
        simpa using h2.mul_left h5
      exact mul_left_injective_zmod hcop10 (by simpa using h10c)
    have h0 : (0 : ZMod v) ∈ B₀ := by rwa [hc0] at hc
    have hv' : (q : ZMod v) ^ 2 + (q : ZMod v) + 1 = 0 := by
      exact_mod_cast ZMod.natCast_self v
    have hq3 : (q : ZMod v) ^ 3 = 1 := by linear_combination ((q : ZMod v) - 1) * hv'
    let F := B₀.filter (fun x : ZMod v => (q : ZMod v) * x = x)
    let N := B₀.filter (fun x : ZMod v => (q : ZMod v) * x ≠ x)
    have hFN : F.card + N.card = q + 1 := by
      have hdisj : Disjoint F N := by
        rw [Finset.disjoint_left]
        intro x hxF hxN
        exact (mem_filter.mp hxN).2 (mem_filter.mp hxF).2
      have hunion : F ∪ N = B₀ := by
        ext x; simp only [F, N, mem_union, mem_filter]; tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hB₀card]
    have h3N : 3 ∣ N.card := by
      refine three_dvd_card_of_order_three_fpf N (fun x => (q : ZMod v) * x) ?_ ?_ ?_
      · intro x hx
        have hx' := mem_filter.mp hx
        refine mem_filter.mpr ⟨hqfix x hx'.1, ?_⟩
        intro heq
        apply hx'.2
        calc (q : ZMod v) * x = (q : ZMod v) ^ 3 * ((q : ZMod v) * x) := by rw [hq3, one_mul]
          _ = (q : ZMod v) ^ 2 * ((q : ZMod v) * ((q : ZMod v) * x)) := by ring
          _ = (q : ZMod v) ^ 2 * ((q : ZMod v) * x) := by rw [heq]
          _ = (q : ZMod v) ^ 3 * x := by ring
          _ = x := by rw [hq3, one_mul]
      · intro x _
        calc (q : ZMod v) * ((q : ZMod v) * ((q : ZMod v) * x)) = (q : ZMod v) ^ 3 * x := by ring
          _ = x := by rw [hq3, one_mul]
      · intro x hx; exact (mem_filter.mp hx).2
    have hF0 : F = {0} := by
      ext x
      simp only [F, mem_filter, mem_singleton]
      constructor
      · rintro ⟨hxB, hqx⟩
        by_contra hxne
        have h3x : (3 : ZMod v) * x = 0 := by
          linear_combination x * hv' - ((q : ZMod v) + 2) * hqx
        have hnegx : -x ∈ B₀ := by
          have h11x := h11fix x hxB
          have heq : (11 : ZMod v) * x = -x := by linear_combination 4 * h3x
          rwa [heq] at h11x
        exact isZModPDS_no_collision hB₀ hxB h0 h0 hnegx (by ring) (by simpa using hxne) hxne
      · rintro rfl; exact ⟨h0, by ring⟩
    have hFcard : F.card = 1 := by rw [hF0, card_singleton]
    apply h3
    rcases h3N with ⟨k, hk⟩
    exact ⟨k, by omega⟩

/-- Companion `{0, 1, 4, 11}`: characteristic-free proof for ALL Singer (Desarguesian) PDSs
over any field `K` and cubic extension `L / K` with `K`-basis `{1, ζ, ζ ^ 2}`. -/
@[category research solved, AMS 5 11]
theorem not_embeds_0_1_4_11_singer {K L : Type*} [Field K] [Field L] [Algebra K L]
    (ζ : L)
    (hlin : ∀ c₀ c₁ c₂ : K,
      c₀ • (1 : L) + c₁ • ζ + c₂ • ζ ^ 2 = 0 → c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0)
    (hspan : ∀ x : L, ∃ c₀ c₁ c₂ : K, x = c₀ • (1 : L) + c₁ • ζ + c₂ • ζ ^ 2)
    (φ : L →ₗ[K] K) (hφ : φ ≠ 0)
    (h0 : φ 1 = 0) (h1 : φ ζ = 0) (h4 : φ (ζ ^ 4) = 0) (h11 : φ (ζ ^ 11) = 0) :
    False := by
  have hφ2 : φ (ζ ^ 2) ≠ 0 := by
    intro h2
    apply hφ
    ext x
    obtain ⟨c₀, c₁, c₂, rfl⟩ := hspan x
    simp [map_add, map_smul, h0, h1, h2]
  have hcoef2_zero : ∀ c₀ c₁ c₂ : K,
      φ (c₀ • (1 : L) + c₁ • ζ + c₂ • ζ ^ 2) = 0 → c₂ = 0 := by
    intro c₀ c₁ c₂ hx
    have hval : c₂ * φ (ζ ^ 2) = 0 := by
      simpa [map_add, map_smul, h0, h1] using hx
    exact (mul_eq_zero.mp hval).resolve_right hφ2
  -- Express `ζ ^ 3 = b • 1 + a • ζ + c • ζ ^ 2`; `φ (ζ ^ 4) = 0` forces `a = -c ^ 2`.
  obtain ⟨b, a, c, hζ3⟩ := hspan (ζ ^ 3)
  have hζ3_alg : ζ ^ 3 = algebraMap K L b + algebraMap K L a * ζ + algebraMap K L c * ζ ^ 2 := by
    simpa [Algebra.smul_def] using hζ3
  have hζ4 : ζ ^ 4 = (c * b) • (1 : L) + (b + c * a) • ζ + (a + c ^ 2) • ζ ^ 2 := by
    simp only [Algebra.smul_def, map_add, map_mul, map_pow, mul_one]
    generalize algebraMap K L a = A at hζ3_alg ⊢
    generalize algebraMap K L b = B at hζ3_alg ⊢
    generalize algebraMap K L c = C at hζ3_alg ⊢
    linear_combination (ζ + C) * hζ3_alg
  have ha : a = -c ^ 2 := by
    have h0' := hcoef2_zero _ _ _ (hζ4 ▸ h4)
    linear_combination h0'
  have hζ3' : ζ ^ 3 = algebraMap K L b - algebraMap K L c ^ 2 * ζ + algebraMap K L c * ζ ^ 2 := by
    rw [ha, map_neg, map_pow] at hζ3_alg
    linear_combination hζ3_alg
  have hζ11_eq : ζ ^ 11 =
      (3 * c ^ 2 * b ^ 3 - 2 * c ^ 5 * b ^ 2) • (1 : L) +
      (3 * c * b ^ 3 - 7 * c ^ 4 * b ^ 2 + 3 * c ^ 7 * b) • ζ +
      (b ^ 3 - 2 * c ^ 3 * b ^ 2 + 3 * c ^ 6 * b - c ^ 9) • ζ ^ 2 := by
    simp only [Algebra.smul_def, map_add, map_sub, map_mul, map_pow, map_ofNat, mul_one]
    generalize algebraMap K L b = B at hζ3' ⊢
    generalize algebraMap K L c = C at hζ3' ⊢
    linear_combination
      (ζ ^ 8 + C * ζ ^ 7 + (B - C ^ 3) * ζ ^ 5 + (2 * C * B - C ^ 4) * ζ ^ 4 +
        C ^ 2 * B * ζ ^ 3 + (B ^ 2 - 2 * C ^ 3 * B + C ^ 6) * ζ ^ 2 +
        (3 * C * B ^ 2 - 4 * C ^ 4 * B + C ^ 7) * ζ +
        (3 * C ^ 2 * B ^ 2 - 2 * C ^ 5 * B)) * hζ3'
  have hpoly : b ^ 3 - 2 * c ^ 3 * b ^ 2 + 3 * c ^ 6 * b - c ^ 9 = 0 :=
    hcoef2_zero _ _ _ (hζ11_eq ▸ h11)
  have hc : c ≠ 0 := by
    intro hc0
    rw [hc0] at hpoly hζ3'
    simp only [zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 6 ≠ 0),
      zero_pow (by norm_num : 9 ≠ 0), zero_pow (by norm_num : 2 ≠ 0),
      mul_zero, zero_mul, sub_zero, add_zero, map_zero] at hpoly hζ3'
    have hb0 : b = 0 := pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp hpoly
    rw [hb0, map_zero] at hζ3'
    have hζ0 : ζ = 0 := pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp hζ3'
    exact one_ne_zero (hlin 0 1 0 (by simp [hζ0])).2.1
  -- Characteristic-free root `t = c - b / c ^ 2 ∈ K` of `T ^ 3 - c T ^ 2 + c ^ 2 T - b`.
  let t : K := c - b / c ^ 2
  have ht_root : t ^ 3 - c * t ^ 2 + c ^ 2 * t - b = 0 := by
    dsimp [t]
    field_simp [hc]
    linear_combination -hpoly
  have hsplit : (ζ - algebraMap K L t) *
      (ζ ^ 2 + algebraMap K L (t - c) * ζ + algebraMap K L (t ^ 2 - c * t + c ^ 2)) = 0 := by
    have hrootL : (algebraMap K L t) ^ 3 - algebraMap K L c * (algebraMap K L t) ^ 2 +
        algebraMap K L c ^ 2 * algebraMap K L t - algebraMap K L b = 0 := by
      have := congrArg (algebraMap K L) ht_root
      simpa [map_sub, map_add, map_mul, map_pow, map_zero] using this
    simp only [map_sub, map_add, map_mul, map_pow]
    linear_combination hζ3' - hrootL
  rcases mul_eq_zero.mp hsplit with hlin1 | hquad
  · have h0' : (-t) • (1 : L) + (1 : K) • ζ + (0 : K) • ζ ^ 2 = 0 := by
      simp only [Algebra.smul_def, map_neg, map_one, map_zero, mul_one, zero_mul, add_zero, one_mul]
      linear_combination hlin1
    exact one_ne_zero (hlin (-t) 1 0 h0').2.1
  · have h0' : (t ^ 2 - c * t + c ^ 2) • (1 : L) + (t - c) • ζ + (1 : K) • ζ ^ 2 = 0 := by
      simp only [Algebra.smul_def, map_sub, map_add, map_mul, map_pow, map_one, mul_one, one_mul]
      simp only [map_sub, map_add, map_mul, map_pow] at hquad
      linear_combination hquad
    exact one_ne_zero (hlin (t ^ 2 - c * t + c ^ 2) (t - c) 1 h0').2.2

end Companion01411


/-! ### Round 2 Step 2: New Infinite Families & Universal `3 ∣ q` Fixed-Point Law -/

section Round2NewInfiniteFamilies

/-- Any positive divisor `m ∣ q` fixes the canonical translate `B₀` of a planar cyclic PDS. -/
@[category API, AMS 5 11]
lemma zmodPDS_canonical_dvd_mul {q : ℕ} {B₀ : Finset (ZMod (q ^ 2 + q + 1))}
    (hprime : ∀ p : ℕ, p.Prime → p ∣ q → ∀ x ∈ B₀, (p : ZMod (q ^ 2 + q + 1)) * x ∈ B₀)
    {m : ℕ} (hm : 0 < m) (hmq : m ∣ q) :
    ∀ x ∈ B₀, (m : ZMod (q ^ 2 + q + 1)) * x ∈ B₀ := by
  let v := q ^ 2 + q + 1
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x hx
    by_cases hm1 : m = 1
    · subst hm1; simpa using hx
    · have hp : m.minFac.Prime := Nat.minFac_prime hm1
      have hpm : m.minFac ∣ m := Nat.minFac_dvd m
      have hpq : m.minFac ∣ q := hpm.trans hmq
      let r := m / m.minFac
      have hmr : m.minFac * r = m := Nat.mul_div_cancel' hpm
      have hr_pos : 0 < r := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hmr; omega)
      have hr_lt : r < m := Nat.div_lt_self hm hp.one_lt
      have hrq : r ∣ q := dvd_trans ⟨m.minFac, by rw [mul_comm, hmr]⟩ hmq
      have hrx : (r : ZMod v) * x ∈ B₀ := ih r hr_lt hr_pos hrq x hx
      have hprx := hprime m.minFac hp hpq _ hrx
      have hcast : ((m.minFac : ZMod v) * ((r : ZMod v) * x)) = (m : ZMod v) * x := by
        rw [← mul_assoc, ← Nat.cast_mul, hmr]
      rwa [hcast] at hprx

/-- Scaled Sidon collision lemma: if `Nat.Coprime t n` and `a, b, c, d ∈ t • B` collide via
`a - b = c - d ≠ 0` with `a ≠ c`, then `B` cannot be a `ZMod n` PDS. -/
@[category API, AMS 5 11]
lemma isZModPDS_no_collision_scaled {n t : ℕ} [NeZero n] (hcop : Nat.Coprime t n)
    {B : Finset (ZMod n)} (hB : Scratch329.IsZModPDS B)
    {a b c d : ZMod n}
    (ha : ∃ x ∈ B, (t : ZMod n) * x = a) (hb : ∃ x ∈ B, (t : ZMod n) * x = b)
    (hc : ∃ x ∈ B, (t : ZMod n) * x = c) (hd : ∃ x ∈ B, (t : ZMod n) * x = d)
    (hdiff : a - b = c - d) (hnz : a - b ≠ 0) (hne : a ≠ c) : False := by
  obtain ⟨xa, hxa, rfl⟩ := ha
  obtain ⟨xb, hxb, rfl⟩ := hb
  obtain ⟨xc, hxc, rfl⟩ := hc
  obtain ⟨xd, hxd, rfl⟩ := hd
  have hinj := mul_left_injective_zmod hcop
  have hdiff' : xa - xb = xc - xd := by
    apply hinj
    linear_combination hdiff
  have hnz' : xa - xb ≠ 0 := by
    intro h0
    apply hnz
    linear_combination (t : ZMod n) * h0
  have hne' : xa ≠ xc := fun h => hne (by rw [h])
  exact isZModPDS_no_collision hB hxa hxb hxc hxd hdiff' hnz' hne'

/-- Universal fixed-point theorem for `3 ∣ q`: on any `q`-invariant translate `B₀` of a planar
cyclic PDS of order `q` with `3 ∣ q`, `0 ∈ B₀` is universally forced (since `0` is the unique
fixed point of `· * q` on `ZMod (q ^ 2 + q + 1)` and `|B₀| = q + 1 ≡ 1 (mod 3)`). -/
@[category research solved, AMS 5 11]
theorem zmodPDS_canonical_zero_mem_of_three_dvd {q : ℕ} (hq3 : 3 ∣ q)
    {B₀ : Finset (ZMod (q ^ 2 + q + 1))}
    (hcard : B₀.card = q + 1)
    (hqfix : ∀ x ∈ B₀, (q : ZMod (q ^ 2 + q + 1)) * x ∈ B₀) :
    (0 : ZMod (q ^ 2 + q + 1)) ∈ B₀ := by
  let v := q ^ 2 + q + 1
  have : NeZero v := ⟨by positivity⟩
  have hv' : (q : ZMod v) ^ 2 + (q : ZMod v) + 1 = 0 := by
    exact_mod_cast ZMod.natCast_self v
  have hq3' : (q : ZMod v) ^ 3 = 1 := by linear_combination ((q : ZMod v) - 1) * hv'
  by_contra h0not
  -- Show multiplication by `q` has no fixed points on `B₀`.
  have hfpf : ∀ x ∈ B₀, (q : ZMod v) * x ≠ x := by
    intro x hx hqx
    have h3x : (3 : ZMod v) * x = 0 := by
      linear_combination x * hv' - ((q : ZMod v) + 2) * hqx
    have hcop3 : Nat.Coprime 3 v := by
      refine Nat.Prime.coprime_iff_not_dvd (by decide) |>.mpr ?_
      intro h3v
      rcases hq3 with ⟨k, rfl⟩
      have hmod1 : ((3 * k) ^ 2 + 3 * k + 1) % 3 = 1 := by
        simp [Nat.add_mod, Nat.pow_mod]
      have hmod0 : ((3 * k) ^ 2 + 3 * k + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3v
      omega
    have hx0 : x = 0 := mul_left_injective_zmod hcop3 (by simpa using h3x)
    exact h0not (hx0 ▸ hx)
  have h3card : 3 ∣ B₀.card := by
    refine three_dvd_card_of_order_three_fpf B₀ (fun x => (q : ZMod v) * x) hqfix ?_ hfpf
    intro x _
    calc (q : ZMod v) * ((q : ZMod v) * ((q : ZMod v) * x)) = (q : ZMod v) ^ 3 * x := by ring
      _ = x := by rw [hq3', one_mul]
  rw [hcard] at h3card
  rcases hq3 with ⟨k, rfl⟩
  rcases h3card with ⟨m, hm⟩
  omega

/-- Infinite composite family 4 (Hall–Evans–Mann): if `0 < q` and primes `p` and `p ^ 2 + p - 1`
both divide `q` (e.g. `13 * 181 = 2353`, `19 * 379 = 7201`, `31 * 991 = 30721`), then no planar
cyclic perfect difference set of order `q` exists at all (via `(p^2 + p - 1) + 1 = p^2 + p`). -/
@[category research solved, AMS 5 11]
theorem not_exists_pds_of_quad_sub_one_pair {q p : ℕ} (hq : 0 < q)
    (hp : p.Prime) (hr : (p ^ 2 + p - 1).Prime) (hd1 : p ∣ q) (hd2 : (p ^ 2 + p - 1) ∣ q)
    (D : Set ℕ) (hne : D.Nonempty) :
    ¬ IsPerfectDifferenceSet D (q ^ 2 + q + 1) := by
  intro hD
  let v := q ^ 2 + q + 1
  have : NeZero v := ⟨by positivity⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hp2_ge4 : 4 ≤ p ^ 2 := by nlinarith
  have hp_lt_r : p < p ^ 2 + p - 1 := by omega
  have hsq_lt_r : p ^ 2 < p ^ 2 + p - 1 := by omega
  have hcop : Nat.Coprime p (p ^ 2 + p - 1) := (Nat.coprime_primes hp hr).mpr (by omega)
  have hprod : p * (p ^ 2 + p - 1) ∣ q := hcop.mul_dvd_of_dvd_of_dvd hd1 hd2
  have hq_ge : p * (p ^ 2 + p - 1) ≤ q := Nat.le_of_dvd hq hprod
  obtain ⟨d₀, hd₀⟩ := hne
  have hsub1 : (({d₀} : Finset ℕ) : Set ℕ) ⊆ D := by
    intro x hx; simp only [coe_singleton, Set.mem_singleton_iff] at hx; rwa [hx]
  obtain ⟨B, _, hB, hcard1⟩ := pds_to_zmodPDS_subset_card hD hsub1
  have hBq : B.card = q + 1 := zmodPDS_card_eq_succ hB (by simpa using hcard1)
  obtain ⟨c, hB₀, hB₀card, _, hprime, _⟩ := zmodPDS_canonical_translate_sum_zero hq hB hBq
  let B₀ := B.image (· + c)
  have hpfix : ∀ x ∈ B₀, (p : ZMod v) * x ∈ B₀ := hprime p hp hd1
  have hp2fix : ∀ x ∈ B₀, ((p ^ 2 : ℕ) : ZMod v) * x ∈ B₀ := fun x hx => by
    have := hpfix _ (hpfix x hx); push_cast; convert this using 1; ring
  have hbound : Nat.gcd (p ^ 2 + p - 1 - p ^ 2) v + Nat.gcd (p ^ 2 + p - 1 - p) v ≤ q := by
    have h1 : p ^ 2 + p - 1 - p ^ 2 = p - 1 := by omega
    have h2 : p ^ 2 + p - 1 - p = p ^ 2 - 1 := by omega
    rw [h1, h2]
    have hg1 : Nat.gcd (p - 1) v ≤ p - 1 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ v)
    have hg2 : Nat.gcd (p ^ 2 - 1) v ≤ p ^ 2 - 1 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ v)
    have hmul : p ^ 2 + p - 1 ≤ p * (p ^ 2 + p - 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  exact not_exists_zmodPDS_of_multiplier_relation hB₀ hB₀card
    (t₁ := p ^ 2 + p - 1) (t₂ := p ^ 2) (t₃ := p) (t₄ := 1)
    (hprime _ hr hd2) hp2fix hpfix (fun x hx => by simpa using hx)
    (by omega) hsq_lt_r hp_lt_r hbound

/-- Infinite composite family 5 (Hall–Evans–Mann): if `0 < q` and primes `p` and `2 * p ^ 2 - 1`
both divide `q` (e.g. `7 * 97 = 679`, `13 * 337 = 4381`, `17 * 577 = 9809`), then no planar cyclic
perfect difference set of order `q` exists at all (via `(2p^2 - 1) + 1 = p^2 + p^2`). -/
@[category research solved, AMS 5 11]
theorem not_exists_pds_of_two_sq_sub_one_pair {q p : ℕ} (hq : 0 < q)
    (hp : p.Prime) (hr : (2 * p ^ 2 - 1).Prime) (hd1 : p ∣ q) (hd2 : (2 * p ^ 2 - 1) ∣ q)
    (D : Set ℕ) (hne : D.Nonempty) :
    ¬ IsPerfectDifferenceSet D (q ^ 2 + q + 1) := by
  intro hD
  let v := q ^ 2 + q + 1
  have : NeZero v := ⟨by positivity⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hp2_ge4 : 4 ≤ p ^ 2 := by nlinarith
  have hp_le_sq : p ≤ p ^ 2 := by nlinarith
  have hp_lt_r : p < 2 * p ^ 2 - 1 := by omega
  have hsq_lt_r : p ^ 2 < 2 * p ^ 2 - 1 := by omega
  have hcop : Nat.Coprime p (2 * p ^ 2 - 1) := (Nat.coprime_primes hp hr).mpr (by omega)
  have hprod : p * (2 * p ^ 2 - 1) ∣ q := hcop.mul_dvd_of_dvd_of_dvd hd1 hd2
  have hq_ge : p * (2 * p ^ 2 - 1) ≤ q := Nat.le_of_dvd hq hprod
  obtain ⟨d₀, hd₀⟩ := hne
  have hsub1 : (({d₀} : Finset ℕ) : Set ℕ) ⊆ D := by
    intro x hx; simp only [coe_singleton, Set.mem_singleton_iff] at hx; rwa [hx]
  obtain ⟨B, _, hB, hcard1⟩ := pds_to_zmodPDS_subset_card hD hsub1
  have hBq : B.card = q + 1 := zmodPDS_card_eq_succ hB (by simpa using hcard1)
  obtain ⟨c, hB₀, hB₀card, _, hprime, _⟩ := zmodPDS_canonical_translate_sum_zero hq hB hBq
  let B₀ := B.image (· + c)
  have hpfix : ∀ x ∈ B₀, (p : ZMod v) * x ∈ B₀ := hprime p hp hd1
  have hp2fix : ∀ x ∈ B₀, ((p ^ 2 : ℕ) : ZMod v) * x ∈ B₀ := fun x hx => by
    have := hpfix _ (hpfix x hx); push_cast; convert this using 1; ring
  have hbound : Nat.gcd (2 * p ^ 2 - 1 - p ^ 2) v + Nat.gcd (2 * p ^ 2 - 1 - p ^ 2) v ≤ q := by
    have h1 : 2 * p ^ 2 - 1 - p ^ 2 = p ^ 2 - 1 := by omega
    rw [h1]
    have hg : Nat.gcd (p ^ 2 - 1) v ≤ p ^ 2 - 1 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ v)
    have hmul : 2 * p ^ 2 - 1 ≤ p * (2 * p ^ 2 - 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  exact not_exists_zmodPDS_of_multiplier_relation hB₀ hB₀card
    (t₁ := 2 * p ^ 2 - 1) (t₂ := p ^ 2) (t₃ := p ^ 2) (t₄ := 1)
    (hprime _ hr hd2) hp2fix hp2fix (fun x hx => by simpa using hx)
    (by omega) hsq_lt_r hsq_lt_r hbound

/-- Structural shift-pinning theorem for `{0, 1, 4, 11}` with `3 ∣ q` (odd `q`):
on the canonical translate `B₀ = B + c`, multiplier `3` uniquely pins `2 * c = 1`,
`0 ∈ B₀`, and every `x ∈ {0, 1, 3, 9, 23, 27}` lies in `2 • B₀`, which is closed under
multiplication by every positive divisor `m ∣ q` and every power `3 ^ k`. -/
@[category research solved, AMS 5 11]
theorem embeds_0_1_4_11_three_dvd_pin {q : ℕ} (hodd : Odd q) (hq3 : 3 ∣ q)
    {D : Set ℕ} (hsub : (({0, 1, 4, 11} : Finset ℕ) : Set ℕ) ⊆ D)
    (hD : IsPerfectDifferenceSet D (q ^ 2 + q + 1)) :
    ∃ (B₀ : Finset (ZMod (q ^ 2 + q + 1))) (c : ZMod (q ^ 2 + q + 1)),
      Scratch329.IsZModPDS B₀ ∧
      B₀.card = q + 1 ∧
      (2 : ZMod (q ^ 2 + q + 1)) * c = 1 ∧
      (∀ a ∈ ({0, 1, 4, 11} : Finset ℕ), ((a : ZMod (q ^ 2 + q + 1)) + c) ∈ B₀) ∧
      (0 : ZMod (q ^ 2 + q + 1)) ∈ B₀ ∧
      (∀ m : ℕ, 0 < m → m ∣ q → ∀ x ∈ B₀, (m : ZMod (q ^ 2 + q + 1)) * x ∈ B₀) ∧
      (∀ k : ℕ, ∃ x ∈ B₀, (2 : ZMod (q ^ 2 + q + 1)) * x = ((3 ^ k : ℕ) : ZMod (q ^ 2 + q + 1))) ∧
      (∃ x ∈ B₀, (2 : ZMod (q ^ 2 + q + 1)) * x = (23 : ZMod (q ^ 2 + q + 1))) := by
  let v := q ^ 2 + q + 1
  have : NeZero v := ⟨by positivity⟩
  have hq3_ge : 3 ≤ q := by
    rcases hq3 with ⟨k, rfl⟩; rcases hodd with ⟨m, hm⟩; omega
  have hv13 : 13 ≤ v := by dsimp [v]; nlinarith
  obtain ⟨B, hBD, hB, hcard4⟩ := pds_to_zmodPDS_subset_card hD hsub
  have hS4 : (({0, 1, 4, 11} : Finset ℕ)).card = 4 := by decide
  have hBq : B.card = q + 1 := zmodPDS_card_eq_succ hB (by omega)
  obtain ⟨c, hB₀, hB₀card, _, hprime, hqfix⟩ := zmodPDS_canonical_translate_sum_zero (by omega) hB hBq
  let B₀ := B.image (· + c)
  have hmem : ∀ a ∈ ({0, 1, 4, 11} : Finset ℕ), ((a : ZMod v) + c) ∈ B₀ := fun a ha =>
    mem_image.mpr ⟨(a : ZMod v), hBD a (hsub ha), rfl⟩
  have hc : c ∈ B₀ := by simpa using hmem 0 (by decide)
  have hc1 : (1 : ZMod v) + c ∈ B₀ := by simpa using hmem 1 (by decide)
  have hc4 : (4 : ZMod v) + c ∈ B₀ := by simpa using hmem 4 (by decide)
  have hc11 : (11 : ZMod v) + c ∈ B₀ := by simpa using hmem 11 (by decide)
  have h3fix : ∀ x ∈ B₀, (3 : ZMod v) * x ∈ B₀ := hprime 3 (by decide) hq3
  -- `3*(c+1) - 3*c = 3 = (c+4) - (c+1)` pins `3*c = c + 1`, i.e. `2*c = 1`.
  have h2c : (2 : ZMod v) * c = 1 := by
    have h3eq : (3 : ZMod v) * ((1 : ZMod v) + c) = (4 : ZMod v) + c := by
      by_contra hne
      have h3nz : (3 : ZMod v) * ((1 : ZMod v) + c) - (3 : ZMod v) * c ≠ 0 := by
        have h : (3 : ZMod v) ≠ 0 := by
          simpa using natCast_ne_of_lt (n := v) (a := 3) (b := 0) (by omega) (by omega) (by omega)
        intro heq; exact h (by linear_combination heq)
      exact isZModPDS_no_collision hB₀ (h3fix _ hc1) (h3fix _ hc) hc4 hc1 (by ring) h3nz hne
    linear_combination h3eq
  have h0B : (0 : ZMod v) ∈ B₀ := zmodPDS_canonical_zero_mem_of_three_dvd hq3 hB₀card hqfix
  have hdvd_fix : ∀ m : ℕ, 0 < m → m ∣ q → ∀ x ∈ B₀, (m : ZMod v) * x ∈ B₀ :=
    fun m hm hmq => zmodPDS_canonical_dvd_mul hprime hm hmq
  have h3pow : ∀ k : ℕ, ∃ x ∈ B₀, (2 : ZMod v) * x = ((3 ^ k : ℕ) : ZMod v) := by
    intro k
    induction k with
    | zero => exact ⟨c, hc, by simpa using h2c⟩
    | succ k ih =>
      obtain ⟨x, hx, h2x⟩ := ih
      refine ⟨(3 : ZMod v) * x, h3fix x hx, ?_⟩
      push_cast at h2x ⊢
      linear_combination (3 : ZMod v) * h2x
  have h23 : ∃ x ∈ B₀, (2 : ZMod v) * x = (23 : ZMod v) :=
    ⟨(11 : ZMod v) + c, hc11, by linear_combination h2c⟩
  exact ⟨B₀, c, hB₀, hB₀card, h2c, hmem, h0B, hdvd_fix, h3pow, h23⟩

/-- Companion `{0, 1, 4, 11}`: UNCONDITIONAL elimination for ALL `q` with `11 ∣ q` (removing the
`¬ 3 ∣ q` side condition of `not_embeds_0_1_4_11_of_eleven_dvd`).
When `3 ∣ q`, multiplier `3` pins `2 * c = 1` while multiplier `11` pins `10 * c = 0`, forcing
`5 = 5 * (2 * c) = 10 * c = 0 (mod v)`, contradicting `gcd(5, q^2 + q + 1) = 1`. -/
@[category research solved, AMS 5 11]
theorem not_embeds_0_1_4_11_of_eleven_dvd_uncond (q : ℕ) (hq : 11 ∣ q) (D : Set ℕ)
    (hsub : (({0, 1, 4, 11} : Finset ℕ) : Set ℕ) ⊆ D) :
    ¬ IsPerfectDifferenceSet D (q ^ 2 + q + 1) := by
  by_cases h3 : 3 ∣ q
  · rcases Nat.even_or_odd q with heven | hodd
    · exact not_embeds_0_1_4_11_even_order q heven D hsub
    · intro hD
      let v := q ^ 2 + q + 1
      have : NeZero v := ⟨by positivity⟩
      have hq33 : 33 ≤ q := by
        have hcop : Nat.Coprime 3 11 := by decide
        have h33 : 33 ∣ q := hcop.mul_dvd_of_dvd_of_dvd h3 hq
        rcases h33 with ⟨k, rfl⟩; rcases hodd with ⟨m, hm⟩; omega
      have hv1000 : 1000 ≤ v := by dsimp [v]; nlinarith
      obtain ⟨B₀, c, hB₀, _, h2c, hmem, _, hdvd_fix, _, _⟩ :=
        embeds_0_1_4_11_three_dvd_pin hodd h3 hsub hD
      have hc : c ∈ B₀ := by simpa using hmem 0 (by decide)
      have hc1 : (1 : ZMod v) + c ∈ B₀ := by simpa using hmem 1 (by decide)
      have hc11 : (11 : ZMod v) + c ∈ B₀ := by simpa using hmem 11 (by decide)
      have h11fix : ∀ x ∈ B₀, (11 : ZMod v) * x ∈ B₀ := hdvd_fix 11 (by decide) hq
      have h10c : (10 : ZMod v) * c = 0 := by
        have h11eq : (11 : ZMod v) * ((1 : ZMod v) + c) = (11 : ZMod v) + c := by
          by_contra hne
          have h11nz : (11 : ZMod v) * ((1 : ZMod v) + c) - (11 : ZMod v) * c ≠ 0 := by
            have h : (11 : ZMod v) ≠ 0 := by
              simpa using natCast_ne_of_lt (n := v) (a := 11) (b := 0) (by omega) (by omega) (by omega)
            intro heq; exact h (by linear_combination heq)
          exact isZModPDS_no_collision hB₀ (h11fix _ hc1) (h11fix _ hc) hc11 hc (by ring) h11nz hne
        linear_combination h11eq
      have h5zero : (5 : ZMod v) = 0 := by linear_combination h10c - 5 * h2c
      have h5ne : (5 : ZMod v) ≠ 0 := by
        simpa using natCast_ne_of_lt (n := v) (a := 5) (b := 0) (by omega) (by omega) (by omega)
      exact h5ne h5zero
  · exact not_embeds_0_1_4_11_of_eleven_dvd q hq h3 D hsub

/-- Companion `{0, 1, 4, 11}`: elimination for ALL `q` with `7 ∣ q` and `q % 3 ≠ 2`
(covers every prime power `q = 7 ^ k` AND every multiple of `21 = 3 * 7`).
When `q % 3 = 0`, multiplier `3` pins `2 * c = 1` while multiplier `7` pins `6 * c = 4`,
giving `1 = 6 * c - 3 * (2 * c) = 0 (mod v)` — impossible since `v ≥ 463`. -/
@[category research solved, AMS 5 11]
theorem not_embeds_0_1_4_11_of_seven_dvd_of_mod_three_ne_two (q : ℕ) (hq7 : 7 ∣ q)
    (hq3 : q % 3 ≠ 2) (D : Set ℕ)
    (hsub : (({0, 1, 4, 11} : Finset ℕ) : Set ℕ) ⊆ D) :
    ¬ IsPerfectDifferenceSet D (q ^ 2 + q + 1) := by
  have hmod : q % 3 = 0 ∨ q % 3 = 1 := by omega
  rcases hmod with h0 | h1
  · rcases Nat.even_or_odd q with heven | hodd
    · exact not_embeds_0_1_4_11_even_order q heven D hsub
    · intro hD
      let v := q ^ 2 + q + 1
      have : NeZero v := ⟨by positivity⟩
      have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
      have hq21 : 21 ≤ q := by
        have hcop : Nat.Coprime 3 7 := by decide
        have h21 : 21 ∣ q := hcop.mul_dvd_of_dvd_of_dvd h3q hq7
        rcases h21 with ⟨k, rfl⟩; rcases hodd with ⟨m, hm⟩; omega
      have hv400 : 400 ≤ v := by dsimp [v]; nlinarith
      obtain ⟨B₀, c, hB₀, _, h2c, hmem, _, hdvd_fix, _, _⟩ :=
        embeds_0_1_4_11_three_dvd_pin hodd h3q hsub hD
      have hc : c ∈ B₀ := by simpa using hmem 0 (by decide)
      have hc1 : (1 : ZMod v) + c ∈ B₀ := by simpa using hmem 1 (by decide)
      have hc4 : (4 : ZMod v) + c ∈ B₀ := by simpa using hmem 4 (by decide)
      have hc11 : (11 : ZMod v) + c ∈ B₀ := by simpa using hmem 11 (by decide)
      have h7fix : ∀ x ∈ B₀, (7 : ZMod v) * x ∈ B₀ := hdvd_fix 7 (by decide) hq7
      have h6c : (6 : ZMod v) * c = 4 := by
        have h7eq : (7 : ZMod v) * ((1 : ZMod v) + c) = (11 : ZMod v) + c := by
          by_contra hne
          have h7nz : (7 : ZMod v) * ((1 : ZMod v) + c) - (7 : ZMod v) * c ≠ 0 := by
            have h : (7 : ZMod v) ≠ 0 := by
              simpa using natCast_ne_of_lt (n := v) (a := 7) (b := 0) (by omega) (by omega) (by omega)
            intro heq; exact h (by linear_combination heq)
          exact isZModPDS_no_collision hB₀ (h7fix _ hc1) (h7fix _ hc) hc11 hc4 (by ring) h7nz hne
        linear_combination h7eq
      have h1zero : (1 : ZMod v) = 0 := by linear_combination -(h6c - 3 * h2c)
      have h1ne : (1 : ZMod v) ≠ 0 := by
        simpa using natCast_ne_of_lt (n := v) (a := 1) (b := 0) (by omega) (by omega) (by omega)
      exact h1ne h1zero
  · exact not_embeds_0_1_4_11_of_seven_dvd_mod_three q hq7 h1 D hsub

/-- Companion `{0, 1, 4, 11}`: every prime power `q = 7 ^ k` is unconditionally ruled out. -/
@[category research solved, AMS 5 11]
theorem not_embeds_0_1_4_11_of_seven_prime_pow (q : ℕ) (hpp : IsPrimePow q) (hq7 : 7 ∣ q)
    (D : Set ℕ) (hsub : (({0, 1, 4, 11} : Finset ℕ) : Set ℕ) ⊆ D) :
    ¬ IsPerfectDifferenceSet D (q ^ 2 + q + 1) := by
  obtain ⟨p, k, hp, _, rfl⟩ := hpp
  have hp' : p.Prime := hp.nat_prime
  have h7p : 7 ∣ p := (by decide : Nat.Prime 7).dvd_of_dvd_pow hq7
  have hp7 : p = 7 := ((hp'.eq_one_or_self_of_dvd 7 h7p).resolve_left (by decide)).symm
  subst hp7
  have hmod : 7 ^ k % 3 = 1 := by
    rw [Nat.pow_mod]; simp
  exact not_embeds_0_1_4_11_of_seven_dvd_mod_three (7 ^ k) hq7 hmod D hsub

/-- Companion `{0, 1, 4, 11}`: elimination for ALL `q` with `35 ∣ q` (closes the `5 * 7 ∣ q`
branch of `q % 3 = 2` via universal 2-avoidance: `3 * c = 2` puts `2, 5` in `3 • B₀`, and
multiplier `5` puts `10 = 5 * 2 = 2 * 5` in `3 • B₀`, contradicting `zmodPDS_canonical_two_avoidance`). -/
@[category research solved, AMS 5 11]
theorem not_embeds_0_1_4_11_of_thirtyfive_dvd (q : ℕ) (hq35 : 35 ∣ q) (D : Set ℕ)
    (hsub : (({0, 1, 4, 11} : Finset ℕ) : Set ℕ) ⊆ D) :
    ¬ IsPerfectDifferenceSet D (q ^ 2 + q + 1) := by
  have hq7 : 7 ∣ q := dvd_trans (by decide : 7 ∣ 35) hq35
  have hq5 : 5 ∣ q := dvd_trans (by decide : 5 ∣ 35) hq35
  by_cases hmod2 : q % 3 = 2
  · rcases Nat.even_or_odd q with heven | hodd
    · exact not_embeds_0_1_4_11_even_order q heven D hsub
    · intro hD
      let v := q ^ 2 + q + 1
      have : NeZero v := ⟨by positivity⟩
      have hq_ge : 35 ≤ q := by rcases hq35 with ⟨k, rfl⟩; rcases hodd with ⟨m, hm⟩; omega
      have hv1200 : 1200 ≤ v := by dsimp [v]; nlinarith
      obtain ⟨B, hBD, hB, hcard4⟩ := pds_to_zmodPDS_subset_card hD hsub
      have hS4 : (({0, 1, 4, 11} : Finset ℕ)).card = 4 := by decide
      have hBq : B.card = q + 1 := zmodPDS_card_eq_succ hB (by omega)
      obtain ⟨c, hB₀, hB₀card, _, hprime, hqfix⟩ :=
        zmodPDS_canonical_translate_sum_zero (by omega) hB hBq
      let B₀ := B.image (· + c)
      have hmem : ∀ a ∈ ({0, 1, 4, 11} : Finset ℕ), ((a : ZMod v) + c) ∈ B₀ := fun a ha =>
        mem_image.mpr ⟨(a : ZMod v), hBD a (hsub ha), rfl⟩
      have hc : c ∈ B₀ := by simpa using hmem 0 (by decide)
      have hc1 : (1 : ZMod v) + c ∈ B₀ := by simpa using hmem 1 (by decide)
      have hc4 : (4 : ZMod v) + c ∈ B₀ := by simpa using hmem 4 (by decide)
      have hc11 : (11 : ZMod v) + c ∈ B₀ := by simpa using hmem 11 (by decide)
      have h7fix : ∀ x ∈ B₀, (7 : ZMod v) * x ∈ B₀ := hprime 7 (by decide) hq7
      have h5fix : ∀ x ∈ B₀, (5 : ZMod v) * x ∈ B₀ := hprime 5 (by decide) hq5
      have h3c2 : (3 : ZMod v) * c = 2 := by
        have h7eq : (7 : ZMod v) * ((1 : ZMod v) + c) = (11 : ZMod v) + c := by
          by_contra hne
          have h7nz : (7 : ZMod v) * ((1 : ZMod v) + c) - (7 : ZMod v) * c ≠ 0 := by
            have h : (7 : ZMod v) ≠ 0 := by
              simpa using natCast_ne_of_lt (n := v) (a := 7) (b := 0) (by omega) (by omega) (by omega)
            intro heq; exact h (by linear_combination heq)
          exact isZModPDS_no_collision hB₀ (h7fix _ hc1) (h7fix _ hc) hc11 hc4 (by ring) h7nz hne
        have h2eq : (2 : ZMod v) * ((3 : ZMod v) * c - 2) = 0 := by linear_combination h7eq
        have h0 : (3 : ZMod v) * c - 2 = 0 :=
          mul_left_injective_zmod (Nat.coprime_two_left.mpr (odd_sq_add_add_one q)) (by simpa using h2eq)
        linear_combination h0
      -- `2 * (1 + c) = 5 * c` in `ZMod v` since `3 * (2*(1+c) - 5*c) = 6 - 9*c = 6 - 3*(3*c) = 0`!
      have hcop3 : Nat.Coprime 3 v := by
        refine (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr ?_
        intro h3v
        have hmodv : v % 3 = 0 := Nat.mod_eq_zero_of_dvd h3v
        have hmodv' : v % 3 = 1 := by
          dsimp [v]; simp [Nat.add_mod, Nat.pow_mod, hmod2]
        omega
      have h2eq5 : (2 : ZMod v) * ((1 : ZMod v) + c) = (5 : ZMod v) * c := by
        have h3eq : (3 : ZMod v) * ((2 : ZMod v) * ((1 : ZMod v) + c) - (5 : ZMod v) * c) = 0 := by
          linear_combination -3 * h3c2
        have h0 : (2 : ZMod v) * ((1 : ZMod v) + c) - (5 : ZMod v) * c = 0 :=
          mul_left_injective_zmod hcop3 (by simpa using h3eq)
        linear_combination h0
      have h2in : (2 : ZMod v) * ((1 : ZMod v) + c) + (0 : ZMod v) ∈ B₀ := by
        rw [add_zero, h2eq5]; exact h5fix c hc
      -- Show `q * (1 + c) ≠ 1 + c`, else `3 * (1 + c) = 0`, contradicting `3*(1+c) = 5 ≠ 0`.
      have hnf : (q : ZMod v) * ((1 : ZMod v) + c) ≠ (1 : ZMod v) + c := by
        intro hq1
        have hv' : (q : ZMod v) ^ 2 + (q : ZMod v) + 1 = 0 := by
          exact_mod_cast ZMod.natCast_self v
        have h3z : (3 : ZMod v) * ((1 : ZMod v) + c) = 0 := by
          linear_combination ((1 : ZMod v) + c) * hv' - ((q : ZMod v) + 2) * hq1
        have h5z : (5 : ZMod v) = 0 := by linear_combination h3z - h3c2
        have h5ne : (5 : ZMod v) ≠ 0 := by
          simpa using natCast_ne_of_lt (n := v) (a := 5) (b := 0) (by omega) (by omega) (by omega)
        exact h5ne h5z
      exact zmodPDS_canonical_two_avoidance hodd hB₀ hB₀card hqfix (by simp) hc1 hnf h2in
  · exact not_embeds_0_1_4_11_of_seven_dvd_of_mod_three_ne_two q hq7 hmod2 D hsub

/-- Companion `{0, 1, 4, 11}`: parametric infinite family `3 ∣ q ∧ (3^k + 2) ∣ q` (`k ≥ 1`, e.g.
`15, 33, 87, 249, ...`), via `(3^k + 2) - 3^k = 3 - 1` in `2 • B₀`. -/
@[category research solved, AMS 5 11]
theorem not_embeds_0_1_4_11_of_three_dvd_and_pow3_add_two (q k : ℕ) (hk : 1 ≤ k)
    (hq3 : 3 ∣ q) (hm : (3 ^ k + 2) ∣ q) (D : Set ℕ)
    (hsub : (({0, 1, 4, 11} : Finset ℕ) : Set ℕ) ⊆ D) :
    ¬ IsPerfectDifferenceSet D (q ^ 2 + q + 1) := by
  rcases Nat.even_or_odd q with heven | hodd
  · exact not_embeds_0_1_4_11_even_order q heven D hsub
  · intro hD
    let m := 3 ^ k + 2
    let v := q ^ 2 + q + 1
    have : NeZero v := ⟨by positivity⟩
    have h3k_ge : 3 ≤ 3 ^ k := by
      have : 3 ^ 1 ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
      simpa using this
    have hm_ge : 5 ≤ m := by dsimp [m]; omega
    have hcop3m : Nat.Coprime 3 m := by
      refine (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr ?_
      intro h3m
      have h3pow : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
      have h32 : 3 ∣ 2 := (Nat.dvd_add_right h3pow).mp h3m
      omega
    have hq_ge : 3 * m ≤ q := Nat.le_of_dvd hodd.pos (hcop3m.mul_dvd_of_dvd_of_dvd hq3 hm)
    have hm_lt_v : m < v := by dsimp [v]; nlinarith
    obtain ⟨B₀, c, hB₀, _, h2c, _, _, hdvd_fix, h3pow, _⟩ :=
      embeds_0_1_4_11_three_dvd_pin hodd hq3 hsub hD
    obtain ⟨x1, hx1, h2x1⟩ := h3pow 0
    obtain ⟨x3, hx3, h2x3⟩ := h3pow 1
    obtain ⟨xk, hxk, h2xk⟩ := h3pow k
    have hm_mem : ∃ x ∈ B₀, (2 : ZMod v) * x = (m : ZMod v) := by
      refine ⟨(m : ZMod v) * x1, hdvd_fix m (by omega) hm x1 hx1, ?_⟩
      have h1 : (2 : ZMod v) * x1 = 1 := by simpa using h2x1
      linear_combination (m : ZMod v) * h1
    have hdiff : (m : ZMod v) - ((3 ^ k : ℕ) : ZMod v) = ((3 ^ 1 : ℕ) : ZMod v) - ((3 ^ 0 : ℕ) : ZMod v) := by
      dsimp [m]; push_cast; ring
    have hnz : (m : ZMod v) - ((3 ^ k : ℕ) : ZMod v) ≠ 0 := by
      rw [hdiff]
      have h2ne : ((2 : ℕ) : ZMod v) ≠ ((0 : ℕ) : ZMod v) :=
        natCast_ne_of_lt (by omega) (by omega) (by omega)
      intro h0; apply h2ne; push_cast at h0 ⊢; linear_combination h0
    have hne : (m : ZMod v) ≠ ((3 ^ 1 : ℕ) : ZMod v) :=
      natCast_ne_of_lt hm_lt_v (by omega) (by omega)
    exact isZModPDS_no_collision_scaled (Nat.coprime_two_left.mpr (odd_sq_add_add_one q)) hB₀
      hm_mem ⟨xk, hxk, h2xk⟩ ⟨x3, hx3, h2x3⟩ ⟨x1, hx1, h2x1⟩ hdiff hnz hne

/-- Companion `{0, 1, 4, 11}`: parametric infinite family `3 ∣ q ∧ (3^k - 2) ∣ q` (`k ≥ 2`, e.g.
`21, 75, 237, ...`), via `3^k - (3^k - 2) = 3 - 1` in `2 • B₀`. -/
@[category research solved, AMS 5 11]
theorem not_embeds_0_1_4_11_of_three_dvd_and_pow3_sub_two (q k : ℕ) (hk : 2 ≤ k)
    (hq3 : 3 ∣ q) (hm : (3 ^ k - 2) ∣ q) (D : Set ℕ)
    (hsub : (({0, 1, 4, 11} : Finset ℕ) : Set ℕ) ⊆ D) :
    ¬ IsPerfectDifferenceSet D (q ^ 2 + q + 1) := by
  rcases Nat.even_or_odd q with heven | hodd
  · exact not_embeds_0_1_4_11_even_order q heven D hsub
  · intro hD
    let m := 3 ^ k - 2
    let v := q ^ 2 + q + 1
    have : NeZero v := ⟨by positivity⟩
    have h3k_ge : 9 ≤ 3 ^ k := by
      have : 3 ^ 2 ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
      simpa using this
    have hm_ge : 7 ≤ m := by dsimp [m]; omega
    have hcop3m : Nat.Coprime 3 m := by
      refine (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr ?_
      intro h3m
      have h3pow : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
      have hm2 : m + 2 = 3 ^ k := by dsimp [m]; omega
      have h32 : 3 ∣ 2 := (Nat.dvd_add_right h3m).mp (hm2.symm ▸ h3pow)
      omega
    have hq_ge : 3 * m ≤ q := Nat.le_of_dvd hodd.pos (hcop3m.mul_dvd_of_dvd_of_dvd hq3 hm)
    have hm2_eq : m + 2 = 3 ^ k := by dsimp [m]; omega
    have h3k_lt_v : 3 ^ k < v := by dsimp [v]; nlinarith
    obtain ⟨B₀, c, hB₀, _, _, _, _, hdvd_fix, h3pow, _⟩ :=
      embeds_0_1_4_11_three_dvd_pin hodd hq3 hsub hD
    obtain ⟨x1, hx1, h2x1⟩ := h3pow 0
    obtain ⟨x3, hx3, h2x3⟩ := h3pow 1
    obtain ⟨xk, hxk, h2xk⟩ := h3pow k
    have hm_mem : ∃ x ∈ B₀, (2 : ZMod v) * x = (m : ZMod v) := by
      refine ⟨(m : ZMod v) * x1, hdvd_fix m (by omega) hm x1 hx1, ?_⟩
      have h1 : (2 : ZMod v) * x1 = 1 := by simpa using h2x1
      linear_combination (m : ZMod v) * h1
    have hdiff : ((3 ^ k : ℕ) : ZMod v) - (m : ZMod v) = ((3 ^ 1 : ℕ) : ZMod v) - ((3 ^ 0 : ℕ) : ZMod v) := by
      have hm2 : m + 2 = 3 ^ k := by dsimp [m]; omega
      have hcast := congrArg (Nat.cast (R := ZMod v)) hm2
      push_cast at hcast ⊢
      linear_combination -hcast
    have hnz : ((3 ^ k : ℕ) : ZMod v) - (m : ZMod v) ≠ 0 := by
      rw [hdiff]
      have h2ne : ((2 : ℕ) : ZMod v) ≠ ((0 : ℕ) : ZMod v) :=
        natCast_ne_of_lt (by omega) (by omega) (by omega)
      intro h0; apply h2ne; push_cast at h0 ⊢; linear_combination h0
    have hne : ((3 ^ k : ℕ) : ZMod v) ≠ ((3 ^ 1 : ℕ) : ZMod v) :=
      natCast_ne_of_lt h3k_lt_v (by omega) (by omega)
    exact isZModPDS_no_collision_scaled (Nat.coprime_two_left.mpr (odd_sq_add_add_one q)) hB₀
      ⟨xk, hxk, h2xk⟩ hm_mem ⟨x3, hx3, h2x3⟩ ⟨x1, hx1, h2x1⟩ hdiff hnz hne

/-- Companion `{0, 1, 4, 11}`: parametric infinite family `3 ∣ q ∧ (3^k + 4) ∣ q` (`k ≥ 2`, e.g.
`39, 93, 255, ...`), via `(3^k + 4) - 3^k = 27 - 23` in `2 • B₀`. -/
@[category research solved, AMS 5 11]
theorem not_embeds_0_1_4_11_of_three_dvd_and_pow3_add_four (q k : ℕ) (hk : 2 ≤ k)
    (hq3 : 3 ∣ q) (hm : (3 ^ k + 4) ∣ q) (D : Set ℕ)
    (hsub : (({0, 1, 4, 11} : Finset ℕ) : Set ℕ) ⊆ D) :
    ¬ IsPerfectDifferenceSet D (q ^ 2 + q + 1) := by
  rcases Nat.even_or_odd q with heven | hodd
  · exact not_embeds_0_1_4_11_even_order q heven D hsub
  · intro hD
    let m := 3 ^ k + 4
    let v := q ^ 2 + q + 1
    have : NeZero v := ⟨by positivity⟩
    have h3k_ge : 9 ≤ 3 ^ k := by
      have : 3 ^ 2 ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
      simpa using this
    have hm_ge : 13 ≤ m := by dsimp [m]; omega
    have hcop3m : Nat.Coprime 3 m := by
      refine (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr ?_
      intro h3m
      have h3pow : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
      have h34 : 3 ∣ 4 := (Nat.dvd_add_right h3pow).mp h3m
      omega
    have hq_ge : 3 * m ≤ q := Nat.le_of_dvd hodd.pos (hcop3m.mul_dvd_of_dvd_of_dvd hq3 hm)
    have hm_lt_v : m < v := by dsimp [v]; nlinarith
    have h27_lt_v : 27 < v := by dsimp [v]; nlinarith
    have hm_ne_27 : m ≠ 27 := by
      intro h
      have h3m : 3 ∣ m := h ▸ (by decide : 3 ∣ 27)
      exact (Nat.Prime.coprime_iff_not_dvd (by decide)).mp hcop3m h3m
    obtain ⟨B₀, c, hB₀, _, _, _, _, hdvd_fix, h3pow, h23⟩ :=
      embeds_0_1_4_11_three_dvd_pin hodd hq3 hsub hD
    obtain ⟨x1, hx1, h2x1⟩ := h3pow 0
    obtain ⟨x27, hx27, h2x27⟩ := h3pow 3
    obtain ⟨xk, hxk, h2xk⟩ := h3pow k
    have hm_mem : ∃ x ∈ B₀, (2 : ZMod v) * x = (m : ZMod v) := by
      refine ⟨(m : ZMod v) * x1, hdvd_fix m (by omega) hm x1 hx1, ?_⟩
      have h1 : (2 : ZMod v) * x1 = 1 := by simpa using h2x1
      linear_combination (m : ZMod v) * h1
    have hdiff : (m : ZMod v) - ((3 ^ k : ℕ) : ZMod v) = ((3 ^ 3 : ℕ) : ZMod v) - (23 : ZMod v) := by
      dsimp [m]; push_cast; ring
    have hnz : (m : ZMod v) - ((3 ^ k : ℕ) : ZMod v) ≠ 0 := by
      rw [hdiff]
      have h4ne : ((4 : ℕ) : ZMod v) ≠ ((0 : ℕ) : ZMod v) :=
        natCast_ne_of_lt (by omega) (by omega) (by omega)
      intro h0; apply h4ne; push_cast at h0 ⊢; linear_combination h0
    have hne : (m : ZMod v) ≠ ((3 ^ 3 : ℕ) : ZMod v) :=
      natCast_ne_of_lt hm_lt_v h27_lt_v hm_ne_27
    exact isZModPDS_no_collision_scaled (Nat.coprime_two_left.mpr (odd_sq_add_add_one q)) hB₀
      hm_mem ⟨xk, hxk, h2xk⟩ ⟨x27, hx27, h2x27⟩ h23 hdiff hnz hne

/-- Companion `{0, 1, 4, 11}`: parametric infinite family `3 ∣ q ∧ (3^k + 8) ∣ q` (`k ≥ 2`, e.g.
`51, 105, 267, ...`), via `(3^k + 8) - 3^k = 9 - 1` in `2 • B₀`. -/
@[category research solved, AMS 5 11]
theorem not_embeds_0_1_4_11_of_three_dvd_and_pow3_add_eight (q k : ℕ) (hk : 2 ≤ k)
    (hq3 : 3 ∣ q) (hm : (3 ^ k + 8) ∣ q) (D : Set ℕ)
    (hsub : (({0, 1, 4, 11} : Finset ℕ) : Set ℕ) ⊆ D) :
    ¬ IsPerfectDifferenceSet D (q ^ 2 + q + 1) := by
  rcases Nat.even_or_odd q with heven | hodd
  · exact not_embeds_0_1_4_11_even_order q heven D hsub
  · intro hD
    let m := 3 ^ k + 8
    let v := q ^ 2 + q + 1
    have : NeZero v := ⟨by positivity⟩
    have h3k_ge : 9 ≤ 3 ^ k := by
      have : 3 ^ 2 ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
      simpa using this
    have hm_ge : 17 ≤ m := by dsimp [m]; omega
    have hcop3m : Nat.Coprime 3 m := by
      refine (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr ?_
      intro h3m
      have h3pow : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
      have h38 : 3 ∣ 8 := (Nat.dvd_add_right h3pow).mp h3m
      omega
    have hq_ge : 3 * m ≤ q := Nat.le_of_dvd hodd.pos (hcop3m.mul_dvd_of_dvd_of_dvd hq3 hm)
    have hm_lt_v : m < v := by dsimp [v]; nlinarith
    obtain ⟨B₀, c, hB₀, _, _, _, _, hdvd_fix, h3pow, _⟩ :=
      embeds_0_1_4_11_three_dvd_pin hodd hq3 hsub hD
    obtain ⟨x1, hx1, h2x1⟩ := h3pow 0
    obtain ⟨x9, hx9, h2x9⟩ := h3pow 2
    obtain ⟨xk, hxk, h2xk⟩ := h3pow k
    have hm_mem : ∃ x ∈ B₀, (2 : ZMod v) * x = (m : ZMod v) := by
      refine ⟨(m : ZMod v) * x1, hdvd_fix m (by omega) hm x1 hx1, ?_⟩
      have h1 : (2 : ZMod v) * x1 = 1 := by simpa using h2x1
      linear_combination (m : ZMod v) * h1
    have hdiff : (m : ZMod v) - ((3 ^ k : ℕ) : ZMod v) = ((3 ^ 2 : ℕ) : ZMod v) - ((3 ^ 0 : ℕ) : ZMod v) := by
      dsimp [m]; push_cast; ring
    have hnz : (m : ZMod v) - ((3 ^ k : ℕ) : ZMod v) ≠ 0 := by
      rw [hdiff]
      have h8ne : ((8 : ℕ) : ZMod v) ≠ ((0 : ℕ) : ZMod v) :=
        natCast_ne_of_lt (by omega) (by omega) (by omega)
      intro h0; apply h8ne; push_cast at h0 ⊢; linear_combination h0
    have hne : (m : ZMod v) ≠ ((3 ^ 2 : ℕ) : ZMod v) :=
      natCast_ne_of_lt hm_lt_v (by omega) (by omega)
    exact isZModPDS_no_collision_scaled (Nat.coprime_two_left.mpr (odd_sq_add_add_one q)) hB₀
      hm_mem ⟨xk, hxk, h2xk⟩ ⟨x9, hx9, h2x9⟩ ⟨x1, hx1, h2x1⟩ hdiff hnz hne

/-- Companion `{0, 1, 4, 11}`: elimination for ALL `q` with `57 ∣ q` (`3 * 19 ∣ q`), via
`27 - 23 = 23 - 19` in `2 • B₀`. -/
@[category research solved, AMS 5 11]
theorem not_embeds_0_1_4_11_of_fiftyseven_dvd (q : ℕ) (hq57 : 57 ∣ q) (D : Set ℕ)
    (hsub : (({0, 1, 4, 11} : Finset ℕ) : Set ℕ) ⊆ D) :
    ¬ IsPerfectDifferenceSet D (q ^ 2 + q + 1) := by
  rcases Nat.even_or_odd q with heven | hodd
  · exact not_embeds_0_1_4_11_even_order q heven D hsub
  · intro hD
    let v := q ^ 2 + q + 1
    have : NeZero v := ⟨by positivity⟩
    have hq3 : 3 ∣ q := dvd_trans (by decide : 3 ∣ 57) hq57
    have hq19 : 19 ∣ q := dvd_trans (by decide : 19 ∣ 57) hq57
    have hq_ge : 57 ≤ q := Nat.le_of_dvd hodd.pos hq57
    have hv3000 : 3000 ≤ v := by dsimp [v]; nlinarith
    obtain ⟨B₀, c, hB₀, _, _, _, _, hdvd_fix, h3pow, h23⟩ :=
      embeds_0_1_4_11_three_dvd_pin hodd hq3 hsub hD
    obtain ⟨x1, hx1, h2x1⟩ := h3pow 0
    obtain ⟨x27, hx27, h2x27⟩ := h3pow 3
    have h19_mem : ∃ x ∈ B₀, (2 : ZMod v) * x = (19 : ZMod v) := by
      refine ⟨(19 : ZMod v) * x1, hdvd_fix 19 (by decide) hq19 x1 hx1, ?_⟩
      have h1 : (2 : ZMod v) * x1 = 1 := by simpa using h2x1
      linear_combination (19 : ZMod v) * h1
    have hdiff : ((3 ^ 3 : ℕ) : ZMod v) - (23 : ZMod v) = (23 : ZMod v) - (19 : ZMod v) := by
      push_cast; ring
    have hnz : ((3 ^ 3 : ℕ) : ZMod v) - (23 : ZMod v) ≠ 0 := by
      have h4ne : ((4 : ℕ) : ZMod v) ≠ ((0 : ℕ) : ZMod v) :=
        natCast_ne_of_lt (by omega) (by omega) (by omega)
      intro h0; apply h4ne; push_cast at h0 ⊢; linear_combination h0
    have hne : ((3 ^ 3 : ℕ) : ZMod v) ≠ (23 : ZMod v) := by
      simpa using natCast_ne_of_lt (n := v) (a := 27) (b := 23) (by omega) (by omega) (by decide)
    exact isZModPDS_no_collision_scaled (Nat.coprime_two_left.mpr (odd_sq_add_add_one q)) hB₀
      ⟨x27, hx27, h2x27⟩ h23 h23 h19_mem hdiff hnz hne

/-- Companion `{0, 1, 4, 11}`: combined prime-power elimination for all prime powers `q` not coprime
to `154 = 2 * 7 * 11` (i.e. all powers `2 ^ k`, `7 ^ k`, and `11 ^ k`). -/
@[category research solved, AMS 5 11]
theorem not_embeds_0_1_4_11_of_prime_pow_not_coprime_154 (q : ℕ) (hpp : IsPrimePow q)
    (hcop : ¬ Nat.Coprime q 154) (D : Set ℕ)
    (hsub : (({0, 1, 4, 11} : Finset ℕ) : Set ℕ) ⊆ D) :
    ¬ IsPerfectDifferenceSet D (q ^ 2 + q + 1) := by
  have hcases : 2 ∣ q ∨ 7 ∣ q ∨ 11 ∣ q := by
    by_contra hnone
    push Not at hnone
    apply hcop
    have h2 : Nat.Coprime q 2 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnone.1 |>.symm
    have h7 : Nat.Coprime q 7 := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hnone.2.1 |>.symm
    have h11 : Nat.Coprime q 11 := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hnone.2.2 |>.symm
    have h14 : Nat.Coprime q 14 := h2.mul_right h7
    exact h14.mul_right h11
  rcases hcases with h2 | h7 | h11
  · exact not_embeds_0_1_4_11_even_order q (even_iff_two_dvd.mpr h2) D hsub
  · exact not_embeds_0_1_4_11_of_seven_prime_pow q hpp h7 D hsub
  · exact not_embeds_0_1_4_11_of_eleven_dvd_uncond q h11 D hsub

end Round2NewInfiniteFamilies

section Round2Phase2CGeneralization

/-! ### Phase 2C: Whole-Class-of-Primes Generalization Theorems

Unified generalization of the multiplier-`p` shift-pinning mechanism across **every prime `p ≠ 3`**,
verified across all 46 primes `p < 200` in Phase 2B (`scripts/size4/phase2b_final_verify.py`):
- **Conjecture 1a (`p % 3 = 2`, prime powers `q = p ^ k`)**: `not_embeds_triple_prime_pow_of_mod_three_eq_two`
- **Conjecture 1b (Property `X₁*`: all primes `r ∣ p - 1` have `r % 3 = 2`, ALL orders `p ∣ q, 3 ∤ q`)**:
  `not_embeds_triple_of_prime_sub_one_mod_three_eq_two`
- **Conjecture 2 (`p % 3 = 1`, ALL `p ∣ q` with `q % 3 = 1`, incl. ALL prime powers `q = p ^ k`)**:
  `not_embeds_quad_of_prime_mod_three_eq_one` and `not_embeds_quad_prime_pow_of_mod_three_eq_one`.
-/

/-- No prime `r ≡ 2 (mod 3)` (including `r = 2`) can divide `q ^ 2 + q + 1`, proved uniformly via
Fermat's Little Theorem in `ZMod r`. -/
@[category API, AMS 5 11]
lemma not_dvd_sq_add_add_one_of_prime_mod_three_eq_two {r : ℕ} (hr : r.Prime)
    (hmod : r % 3 = 2) (q : ℕ) : ¬ r ∣ q ^ 2 + q + 1 := by
  have : Fact r.Prime := ⟨hr⟩
  intro hdvd
  have hzero : (q : ZMod r) ^ 2 + (q : ZMod r) + 1 = 0 := by
    have hcast : ((q ^ 2 + q + 1 : ℕ) : ZMod r) = 0 :=
      (ZMod.natCast_eq_zero_iff (q ^ 2 + q + 1) r).mpr hdvd
    push_cast at hcast
    exact hcast
  have hq0 : (q : ZMod r) ≠ 0 := by
    intro h0
    rw [h0] at hzero
    norm_num at hzero
  have hq3 : (q : ZMod r) ^ 3 = 1 := by
    have hmul : ((q : ZMod r) - 1) * ((q : ZMod r) ^ 2 + (q : ZMod r) + 1) = 0 := by
      rw [hzero, mul_zero]
    linear_combination hmul
  have hflt : (q : ZMod r) ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one hq0
  have hsub : r - 1 = 3 * (r / 3) + 1 := by omega
  have hq1 : (q : ZMod r) = 1 := by
    rw [hsub, pow_add, pow_mul, hq3, one_pow, one_mul, pow_one] at hflt
    exact hflt
  rw [hq1] at hzero
  have h3zero : ((3 : ℕ) : ZMod r) = 0 := by
    push_cast
    linear_combination hzero
  have hr3 : r ∣ 3 := (ZMod.natCast_eq_zero_iff 3 r).mp h3zero
  have hr_le : r ≤ 3 := Nat.le_of_dvd (by decide) hr3
  have hr_ge : 2 ≤ r := hr.two_le
  interval_cases r <;> omega

/-- If every prime factor of `m` satisfies `r % 3 = 2` (which includes `r = 2`), then
`Nat.Coprime m (q ^ 2 + q + 1)` holds for every `q : ℕ`. -/
@[category API, AMS 5 11]
lemma coprime_sq_add_add_one_of_prime_factors_mod_three_eq_two {m : ℕ}
    (hm : ∀ r : ℕ, r.Prime → r ∣ m → r % 3 = 2) (q : ℕ) :
    Nat.Coprime m (q ^ 2 + q + 1) := by
  by_contra hnc
  have hne1 : Nat.gcd m (q ^ 2 + q + 1) ≠ 1 := hnc
  obtain ⟨r, hrp, hrd⟩ := Nat.exists_prime_and_dvd hne1
  have hrm : r ∣ m := dvd_trans hrd (Nat.gcd_dvd_left _ _)
  have hrv : r ∣ q ^ 2 + q + 1 := dvd_trans hrd (Nat.gcd_dvd_right _ _)
  exact not_dvd_sq_add_add_one_of_prime_mod_three_eq_two hrp (hm r hrp hrm) q hrv

/-- For every prime `p ≡ 2 (mod 3)` and every `k : ℕ`,
`Nat.Coprime (p - 1) ((p ^ k) ^ 2 + p ^ k + 1)` follows directly from
`(p ^ k) ^ 2 + p ^ k + 1 = (p ^ k - 1) * (p ^ k + 2) + 3`. -/
@[category API, AMS 5 11]
lemma coprime_pred_sq_add_add_one_of_prime_pow_mod_three_eq_two {p k : ℕ}
    (hp : p.Prime) (hp3 : p % 3 = 2) :
    Nat.Coprime (p - 1) ((p ^ k) ^ 2 + p ^ k + 1) := by
  have hdvd : p - 1 ∣ p ^ k - 1 := by
    induction k with
    | zero => simp
    | succ m ih =>
      have h1 : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos
      have h2 : 1 ≤ p ^ (m + 1) := Nat.one_le_pow (m + 1) p hp.pos
      have hsplit : p ^ (m + 1) - 1 = (p - 1) * p ^ m + (p ^ m - 1) := by
        zify [hp.one_le, h1, h2]
        rw [pow_succ']
        ring
      rw [hsplit]
      exact dvd_add (dvd_mul_right _ _) ih
  set q := p ^ k
  have hq1 : 1 ≤ q := Nat.one_le_pow k p hp.pos
  have hv_eq : q ^ 2 + q + 1 = (q - 1) * (q + 2) + 3 := by
    zify [hq1]; ring
  rw [hv_eq]
  have hdvd_mul : p - 1 ∣ (q - 1) * (q + 2) := dvd_mul_of_dvd_left hdvd (q + 2)
  have hcop3 : Nat.Coprime (p - 1) 3 := by
    refine (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr ?_ |>.symm
    omega
  rcases hdvd_mul with ⟨t, ht⟩
  rw [ht, add_comm, Nat.coprime_add_mul_left_right]
  exact hcop3

/-- Unified prime-ratio shift-pinning lemma: if `B ⊆ ZMod (q^2 + q + 1)` is a planar cyclic PDS of
order `q > 0` with prime `p ∣ q`, `Nat.Coprime d (q^2 + q + 1)`, and `{a₁, a₁ + d, a₃, a₃ + p * d} ⊆ B`,
then the canonical translate `B₀ = B + c` satisfies the exact pinning congruence
`(p - 1) * c = a₃ - p * a₁` in `ZMod (q^2 + q + 1)`. -/
@[category API, AMS 5 11]
lemma zmodPDS_canonical_pin_of_prime_ratio {q p a₁ a₃ d : ℕ}
    (hq : 0 < q) (hp : p.Prime) (hpq : p ∣ q)
    (hd : Nat.Coprime d (q ^ 2 + q + 1))
    {B : Finset (ZMod (q ^ 2 + q + 1))}
    (hB : Scratch329.IsZModPDS B) (hcard : B.card = q + 1)
    (ha₁ : (a₁ : ZMod (q ^ 2 + q + 1)) ∈ B)
    (ha₂ : ((a₁ + d : ℕ) : ZMod (q ^ 2 + q + 1)) ∈ B)
    (ha₃ : (a₃ : ZMod (q ^ 2 + q + 1)) ∈ B)
    (ha₄ : ((a₃ + p * d : ℕ) : ZMod (q ^ 2 + q + 1)) ∈ B) :
    ∃ c : ZMod (q ^ 2 + q + 1),
      let B₀ := B.image (· + c)
      Scratch329.IsZModPDS B₀ ∧
      B₀.card = q + 1 ∧
      (∑ x ∈ B₀, x = 0) ∧
      (∀ r : ℕ, r.Prime → r ∣ q → ∀ x ∈ B₀, (r : ZMod (q ^ 2 + q + 1)) * x ∈ B₀) ∧
      (∀ x ∈ B₀, (q : ZMod (q ^ 2 + q + 1)) * x ∈ B₀) ∧
      ((p : ZMod (q ^ 2 + q + 1)) - 1) * c =
        (a₃ : ZMod (q ^ 2 + q + 1)) - (p : ZMod (q ^ 2 + q + 1)) * (a₁ : ZMod (q ^ 2 + q + 1)) := by
  let v := q ^ 2 + q + 1
  have : NeZero v := ⟨by positivity⟩
  obtain ⟨c, hB₀, hcard₀, hsum₀, hpfix, hqfix⟩ :=
    zmodPDS_canonical_translate_sum_zero hq hB hcard
  refine ⟨c, hB₀, hcard₀, hsum₀, hpfix, hqfix, ?_⟩
  let B₀ := B.image (· + c)
  have hc1 : (a₁ : ZMod v) + c ∈ B₀ := Finset.mem_image_of_mem _ ha₁
  have hc2 : ((a₁ + d : ℕ) : ZMod v) + c ∈ B₀ := Finset.mem_image_of_mem _ ha₂
  have hc3 : (a₃ : ZMod v) + c ∈ B₀ := Finset.mem_image_of_mem _ ha₃
  have hc4 : ((a₃ + p * d : ℕ) : ZMod v) + c ∈ B₀ := Finset.mem_image_of_mem _ ha₄
  have hpc1 : (p : ZMod v) * ((a₁ : ZMod v) + c) ∈ B₀ := hpfix p hp hpq _ hc1
  have hpc2 : (p : ZMod v) * (((a₁ + d : ℕ) : ZMod v) + c) ∈ B₀ := hpfix p hp hpq _ hc2
  have hdiff : (p : ZMod v) * (((a₁ + d : ℕ) : ZMod v) + c) -
      (p : ZMod v) * ((a₁ : ZMod v) + c) =
      (((a₃ + p * d : ℕ) : ZMod v) + c) - ((a₃ : ZMod v) + c) := by
    push_cast; ring
  have hv_gt1 : 1 < v := by dsimp [v]; nlinarith
  have hcop_pd : Nat.Coprime (p * d) v :=
    (coprime_sq_add_add_one_of_prime_dvd hp hpq).mul_left hd
  have hnz : (p : ZMod v) * (((a₁ + d : ℕ) : ZMod v) + c) -
      (p : ZMod v) * ((a₁ : ZMod v) + c) ≠ 0 := by
    intro h0
    have hpd0 : ((p * d : ℕ) : ZMod v) = 0 := by
      push_cast at h0 ⊢; linear_combination h0
    have hvdvd : v ∣ p * d := (ZMod.natCast_eq_zero_iff (p * d) v).mp hpd0
    have hv1 : v ∣ 1 := hcop_pd.symm.dvd_of_dvd_mul_left (by simpa using hvdvd)
    exact absurd (Nat.le_of_dvd (by decide) hv1) (by omega)
  have heq : (p : ZMod v) * (((a₁ + d : ℕ) : ZMod v) + c) =
      (((a₃ + p * d : ℕ) : ZMod v) + c) := by
    by_contra hne
    exact isZModPDS_no_collision hB₀ hpc2 hpc1 hc4 hc3 hdiff hnz hne
  push_cast at heq
  linear_combination heq

/-- Phase 2C (Conjecture 1a): For **every** prime `p ≡ 2 (mod 3)` (an infinite class of primes by
Dirichlet's theorem) and every prime power `q = p ^ k` (`k ≥ 1`), no planar cyclic PDS of order `q`
contains any affine triple `{a, a + d, a + p * d}` with `Nat.Coprime d (q ^ 2 + q + 1)`.
Unifies and generalizes `5 ∣ q` (`{1, 3, 11} = 1 + 2 • {0, 1, 5}`) and `11 ∣ q` (`{0, 1, 11}`). -/
@[category research solved, AMS 5 11]
theorem not_embeds_triple_prime_pow_of_mod_three_eq_two
    (p k a d : ℕ) (hp : p.Prime) (hp3 : p % 3 = 2) (hk : 1 ≤ k)
    (hd : Nat.Coprime d ((p ^ k) ^ 2 + p ^ k + 1))
    (D : Set ℕ) (ha : a ∈ D) (ha1 : a + d ∈ D) (hap : a + p * d ∈ D) :
    ¬ IsPerfectDifferenceSet D ((p ^ k) ^ 2 + p ^ k + 1) := by
  intro hD
  set q := p ^ k
  let v := q ^ 2 + q + 1
  have : NeZero v := ⟨by positivity⟩
  have hq_pos : 0 < q := pow_pos hp.pos k
  have hpq : p ∣ q := dvd_pow_self p (by omega)
  have hq3 : ¬ 3 ∣ q := by
    intro h3q
    have h3p : 3 ∣ p := (Nat.Prime.dvd_of_dvd_pow (by decide) h3q)
    omega
  obtain ⟨B, hBD, hB⟩ := Scratch329.pds_to_zmodPDS hD
  have hcard : B.card = q + 1 :=
    zmodPDS_card_eq_succ hB (Finset.card_pos.mpr ⟨_, hBD a ha⟩)
  obtain ⟨c, _, hcard₀, hsum₀, _, hqfix, hpin⟩ :=
    zmodPDS_canonical_pin_of_prime_ratio hq_pos hp hpq hd hB hcard
      (hBD a ha) (hBD (a + d) ha1) (hBD a ha) (hBD (a + p * d) hap)
  have hcop : Nat.Coprime (p - 1) v :=
    coprime_pred_sq_add_add_one_of_prime_pow_mod_three_eq_two hp hp3
  have hca_zero : (a : ZMod v) + c = 0 := by
    apply mul_left_injective_zmod hcop
    dsimp only
    rw [mul_zero, Nat.cast_sub hp.one_le, Nat.cast_one]
    linear_combination hpin
  have h0_mem : (0 : ZMod v) ∈ B.image (· + c) := by
    rw [← hca_zero]
    exact Finset.mem_image_of_mem _ (hBD a ha)
  exact (zmodPDS_canonical_fixed_points hq3 hcard₀ hsum₀ hqfix).1 h0_mem

/-- Phase 2C (Conjecture 1b): For **every** prime `p` whose prime divisors of `p - 1` all satisfy
`r % 3 = 2` (covering `p = 2, 3, 5, 11, 17, 23, 41, 47, 59, 83, 89, 101, 107, 137, 167, 179, ...`),
and for **every** order `q > 0` (prime power or composite) with `p ∣ q` and `¬ 3 ∣ q`, no planar
cyclic PDS of order `q` contains `{a, a + d, a + p * d}` with `Nat.Coprime d (q ^ 2 + q + 1)`. -/
@[category research solved, AMS 5 11]
theorem not_embeds_triple_of_prime_sub_one_mod_three_eq_two
    (p q a d : ℕ) (hp : p.Prime) (hq : 0 < q) (hpq : p ∣ q) (hq3 : ¬ 3 ∣ q)
    (hX1 : ∀ r : ℕ, r.Prime → r ∣ p - 1 → r % 3 = 2)
    (hd : Nat.Coprime d (q ^ 2 + q + 1))
    (D : Set ℕ) (ha : a ∈ D) (ha1 : a + d ∈ D) (hap : a + p * d ∈ D) :
    ¬ IsPerfectDifferenceSet D (q ^ 2 + q + 1) := by
  intro hD
  let v := q ^ 2 + q + 1
  have : NeZero v := ⟨by positivity⟩
  obtain ⟨B, hBD, hB⟩ := Scratch329.pds_to_zmodPDS hD
  have hcard : B.card = q + 1 :=
    zmodPDS_card_eq_succ hB (Finset.card_pos.mpr ⟨_, hBD a ha⟩)
  obtain ⟨c, _, hcard₀, hsum₀, _, hqfix, hpin⟩ :=
    zmodPDS_canonical_pin_of_prime_ratio hq hp hpq hd hB hcard
      (hBD a ha) (hBD (a + d) ha1) (hBD a ha) (hBD (a + p * d) hap)
  have hcop : Nat.Coprime (p - 1) v :=
    coprime_sq_add_add_one_of_prime_factors_mod_three_eq_two hX1 q
  have hca_zero : (a : ZMod v) + c = 0 := by
    apply mul_left_injective_zmod hcop
    dsimp only
    rw [mul_zero, Nat.cast_sub hp.one_le, Nat.cast_one]
    linear_combination hpin
  have h0_mem : (0 : ZMod v) ∈ B.image (· + c) := by
    rw [← hca_zero]
    exact Finset.mem_image_of_mem _ (hBD a ha)
  exact (zmodPDS_canonical_fixed_points hq3 hcard₀ hsum₀ hqfix).1 h0_mem

/-- Phase 2C (Conjecture 2): For **every** prime `p ≡ 1 (mod 3)` (half of all primes by Dirichlet's
theorem: `p = 7, 13, 19, 31, 37, 43, ...`) and every order `q` with `p ∣ q` and `q % 3 = 1`, no
planar cyclic PDS of order `q` contains any disjoint-endpoint quadruple `{a₁, a₁ + d, a₃, a₃ + p * d}`
with `Nat.Coprime d (q ^ 2 + q + 1)` and `a₁ % 3 ≠ a₃ % 3`.
Generalizes `not_embeds_0_1_4_11_of_seven_dvd_mod_three` (`p = 7, a₁ = 0, a₃ = 4, d = 1`). -/
@[category research solved, AMS 5 11]
theorem not_embeds_quad_of_prime_mod_three_eq_one
    (p q a₁ a₃ d : ℕ) (hp : p.Prime) (hp3 : p % 3 = 1)
    (hpq : p ∣ q) (hq3 : q % 3 = 1)
    (hd : Nat.Coprime d (q ^ 2 + q + 1))
    (ha13 : a₁ % 3 ≠ a₃ % 3)
    (D : Set ℕ) (h1 : a₁ ∈ D) (h2 : a₁ + d ∈ D) (h3 : a₃ ∈ D) (h4 : a₃ + p * d ∈ D) :
    ¬ IsPerfectDifferenceSet D (q ^ 2 + q + 1) := by
  intro hD
  let v := q ^ 2 + q + 1
  have : NeZero v := ⟨by positivity⟩
  have hq_pos : 0 < q := by omega
  obtain ⟨B, hBD, hB⟩ := Scratch329.pds_to_zmodPDS hD
  have hcard : B.card = q + 1 :=
    zmodPDS_card_eq_succ hB (Finset.card_pos.mpr ⟨_, hBD a₁ h1⟩)
  obtain ⟨c, _, _, _, _, _, hpin⟩ :=
    zmodPDS_canonical_pin_of_prime_ratio hq_pos hp hpq hd hB hcard
      (hBD a₁ h1) (hBD (a₁ + d) h2) (hBD a₃ h3) (hBD (a₃ + p * d) h4)
  have h3v : 3 ∣ v := by
    dsimp [v]
    have hmod : (q ^ 2 + q + 1) % 3 = 0 := by
      simp [Nat.add_mod, Nat.pow_mod, hq3]
    exact Nat.dvd_of_mod_eq_zero hmod
  let φ : ZMod v →+* ZMod 3 := ZMod.castHom h3v (ZMod 3)
  have hφ := congrArg φ hpin
  simp only [map_mul, map_sub, map_one, map_natCast] at hφ
  have hp_zmod3 : (p : ZMod 3) = 1 := by
    have : (p : ZMod 3) = ((p % 3 : ℕ) : ZMod 3) := by
      rw [ZMod.natCast_mod]
    rw [this, hp3, Nat.cast_one]
  rw [hp_zmod3] at hφ
  have ha_eq : (a₁ : ZMod 3) = (a₃ : ZMod 3) := by linear_combination hφ
  exact ha13 ((ZMod.natCast_eq_natCast_iff' a₁ a₃ 3).mp ha_eq)

/-- Phase 2C (Conjecture 2, prime-power specialization): For **every** prime `p ≡ 1 (mod 3)` and
**every** prime power `q = p ^ k` (`k ≥ 1`), no planar cyclic PDS of order `q` contains
`{a₁, a₁ + d, a₃, a₃ + p * d}` with `Nat.Coprime d (q ^ 2 + q + 1)` and `a₁ % 3 ≠ a₃ % 3`. -/
@[category research solved, AMS 5 11]
theorem not_embeds_quad_prime_pow_of_mod_three_eq_one
    (p k a₁ a₃ d : ℕ) (hp : p.Prime) (hp3 : p % 3 = 1) (hk : 1 ≤ k)
    (hd : Nat.Coprime d ((p ^ k) ^ 2 + p ^ k + 1))
    (ha13 : a₁ % 3 ≠ a₃ % 3)
    (D : Set ℕ) (h1 : a₁ ∈ D) (h2 : a₁ + d ∈ D) (h3 : a₃ ∈ D) (h4 : a₃ + p * d ∈ D) :
    ¬ IsPerfectDifferenceSet D ((p ^ k) ^ 2 + p ^ k + 1) := by
  have hpq : p ∣ p ^ k := dvd_pow_self p (by omega)
  have hq3 : p ^ k % 3 = 1 := by
    rw [Nat.pow_mod, hp3, one_pow]
    rfl
  exact not_embeds_quad_of_prime_mod_three_eq_one p (p ^ k) a₁ a₃ d hp hp3 hpq hq3 hd ha13 D
    h1 h2 h3 h4

end Round2Phase2CGeneralization

section Round4UnconditionalTheorems

/-- Canonical zero-sum rigidity: in any canonical planar cyclic PDS `B₀ ⊆ ZMod (q ^ 2 + q + 1)`
(fixed by multiplier `q`), three elements `a, b, c ∈ B₀` sum to `0` if and only if they form the
`q`-orbit `{a, q * a, q ^ 2 * a}` (in either order for `b, c`). -/
@[category research solved, AMS 5 11]
theorem zmodPDS_canonical_zero_sum_iff {q : ℕ} {B₀ : Finset (ZMod (q ^ 2 + q + 1))}
    (hB₀ : Scratch329.IsZModPDS B₀)
    (hqfix : ∀ x ∈ B₀, (q : ZMod (q ^ 2 + q + 1)) * x ∈ B₀)
    {a b c : ZMod (q ^ 2 + q + 1)} (ha : a ∈ B₀) (hb : b ∈ B₀) (hc : c ∈ B₀) :
    a + b + c = 0 ↔
      (b = (q : ZMod (q ^ 2 + q + 1)) * a ∧ c = (q : ZMod (q ^ 2 + q + 1)) ^ 2 * a) ∨
      (b = (q : ZMod (q ^ 2 + q + 1)) ^ 2 * a ∧ c = (q : ZMod (q ^ 2 + q + 1)) * a) := by
  let v := q ^ 2 + q + 1
  have hv0 : ((q : ZMod v) ^ 2 + (q : ZMod v) + 1) = 0 := by
    have h : ((q ^ 2 + q + 1 : ℕ) : ZMod v) = 0 := ZMod.natCast_self v
    push_cast at h
    exact h
  have horb0 : a + (q : ZMod v) * a + (q : ZMod v) ^ 2 * a = 0 := by
    calc a + (q : ZMod v) * a + (q : ZMod v) ^ 2 * a
        = ((q : ZMod v) ^ 2 + (q : ZMod v) + 1) * a := by ring
      _ = 0 * a := by rw [hv0]
      _ = 0 := zero_mul a
  constructor
  · intro hsum
    have hqa : (q : ZMod v) * a ∈ B₀ := hqfix a ha
    have hq2a : (q : ZMod v) ^ 2 * a ∈ B₀ := by
      have := hqfix ((q : ZMod v) * a) hqa
      simpa [sq, mul_assoc] using this
    have hdiff : (q : ZMod v) * a - b = c - (q : ZMod v) ^ 2 * a := by
      linear_combination horb0 - hsum
    by_cases h1 : (q : ZMod v) * a = b
    · left
      exact ⟨h1.symm, by linear_combination h1 - hdiff⟩
    · right
      by_cases h2 : (q : ZMod v) * a = c
      · exact ⟨by linear_combination h2 - hdiff, h2.symm⟩
      · exfalso
        exact isZModPDS_no_collision hB₀ hqa hb hc hq2a hdiff (sub_ne_zero.mpr h1) h2
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact horb0
    · linear_combination horb0

/-- Baer Involution Multiplier Theorem: if a planar cyclic PDS `B₀ ⊆ ZMod (q ^ 2 + q + 1)` of
order `q > 0` admits a nontrivial involution multiplier `s` (meaning `s * B₀ = B₀`,
`(s : ZMod v) ^ 2 = 1`, and `(s : ZMod v) ≠ 1`), then `q` is a perfect square. -/
@[category research solved, AMS 5 11]
theorem zmodPDS_involution_multiplier_isSquare {q s : ℕ} (hq : 0 < q)
    {B₀ : Finset (ZMod (q ^ 2 + q + 1))}
    (hB₀ : Scratch329.IsZModPDS B₀) (hcard : B₀.card = q + 1)
    (hsfix : ∀ x ∈ B₀, (s : ZMod (q ^ 2 + q + 1)) * x ∈ B₀)
    (hs2 : (s : ZMod (q ^ 2 + q + 1)) ^ 2 = 1)
    (hs1 : (s : ZMod (q ^ 2 + q + 1)) ≠ 1) :
    ∃ m : ℕ, q = m ^ 2 := by
  by_cases hq1 : q = 1
  · exact ⟨1, by omega⟩
  have hq2 : 2 ≤ q := by omega
  let v := q ^ 2 + q + 1
  have hv_pos : 0 < v := by positivity
  have : NeZero v := ⟨by positivity⟩
  have hv_odd : Odd v := odd_sq_add_add_one q
  -- First show `(s : ZMod v) ≠ -1` when `q ≥ 2`.
  have hs_neg : (s : ZMod v) ≠ -1 := by
    intro hneg
    have hneg_mem : ∀ x ∈ B₀, -x ∈ B₀ := fun x hx => by
      have := hsfix x hx
      rwa [hneg, neg_one_mul] at this
    have hcard_ge3 : 3 ≤ B₀.card := by omega
    have hne0_nonempty : (B₀.erase 0).Nonempty := by
      have : 2 ≤ (B₀.erase 0).card := by
        have := Finset.pred_card_le_card_erase (s := B₀) (a := (0 : ZMod v))
        omega
      exact Finset.card_pos.mp (by omega)
    obtain ⟨x, hx_er⟩ := hne0_nonempty
    have hx0 : x ≠ 0 := (mem_erase.mp hx_er).1
    have hxB : x ∈ B₀ := (mem_erase.mp hx_er).2
    have hnxB : -x ∈ B₀ := hneg_mem x hxB
    have hnx_ne : -x ≠ x := by
      intro h
      have h2x : (2 : ZMod v) * x = 0 := by linear_combination -h
      have hcop2 : Nat.Coprime 2 v := hv_odd.coprime_two_left
      exact hx0 (mul_left_injective_zmod hcop2 (by simpa using h2x))
    have hrem : ((B₀.erase x).erase (-x)).Nonempty := by
      have h1 : B₀.card - 1 ≤ (B₀.erase x).card := Finset.pred_card_le_card_erase
      have h2 : (B₀.erase x).card - 1 ≤ ((B₀.erase x).erase (-x)).card :=
        Finset.pred_card_le_card_erase
      exact Finset.card_pos.mp (by omega)
    obtain ⟨y, hy_er⟩ := hrem
    have hynx : y ≠ -x := (mem_erase.mp hy_er).1
    have hyx : y ≠ x := (mem_erase.mp (mem_erase.mp hy_er).2).1
    have hyB : y ∈ B₀ := (mem_erase.mp (mem_erase.mp hy_er).2).2
    have hnyB : -y ∈ B₀ := hneg_mem y hyB
    have hdiff : x - y = (-y) - (-x) := by ring
    exact isZModPDS_no_collision hB₀ hxB hyB hnyB hnxB hdiff
      (sub_ne_zero.mpr hyx.symm) (fun h => hynx (by linear_combination h))
  -- Work with canonical representative `s' = (s : ZMod v).val` (`2 ≤ s' < v`).
  let s' : ℕ := (s : ZMod v).val
  have hs'_cast : (s' : ZMod v) = (s : ZMod v) := ZMod.natCast_zmod_val (s : ZMod v)
  have hs'_lt : s' < v := ZMod.val_lt (s : ZMod v)
  have hs'_ne0 : s' ≠ 0 := by
    intro h0
    have hsz : (s : ZMod v) = 0 := by rw [← hs'_cast, h0, Nat.cast_zero]
    rw [hsz, zero_pow (by decide : 2 ≠ 0)] at hs2
    have hv_gt1 : 1 < v := by dsimp [v]; nlinarith
    have : Fact (1 < v) := ⟨hv_gt1⟩
    exact zero_ne_one hs2
  have hs'_ne1 : s' ≠ 1 := by
    intro h1
    apply hs1
    rw [← hs'_cast, h1, Nat.cast_one]
  have hs'_ge2 : 2 ≤ s' := by omega
  let d₁ : ℕ := Nat.gcd (s' - 1) v
  let d₂ : ℕ := Nat.gcd (s' + 1) v
  have hd₁ : d₁ ∣ v := Nat.gcd_dvd_right (s' - 1) v
  have hd₂ : d₂ ∣ v := Nat.gcd_dvd_right (s' + 1) v
  have hd₁_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos hd₁ hv_pos
  have hd₂_pos : 0 < d₂ := Nat.pos_of_dvd_of_pos hd₂ hv_pos
  have : NeZero d₁ := ⟨by omega⟩
  have : NeZero d₂ := ⟨by omega⟩
  have hd₁_odd : Odd d₁ := hv_odd.of_dvd_nat hd₁
  have hd₂_odd : Odd d₂ := hv_odd.of_dvd_nat hd₂
  have hcop12 : Nat.Coprime d₁ d₂ := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    obtain ⟨r, hrp, hrd⟩ := Nat.exists_prime_and_dvd hne1
    have hrd1 : r ∣ d₁ := dvd_trans hrd (Nat.gcd_dvd_left d₁ d₂)
    have hrd2 : r ∣ d₂ := dvd_trans hrd (Nat.gcd_dvd_right d₁ d₂)
    have hr_sub : r ∣ s' - 1 := dvd_trans hrd1 (Nat.gcd_dvd_left (s' - 1) v)
    have hr_add : r ∣ s' + 1 := dvd_trans hrd2 (Nat.gcd_dvd_left (s' + 1) v)
    have hr2 : r ∣ 2 := by
      have heq : (s' + 1) - (s' - 1) = 2 := by omega
      rw [← heq]
      exact Nat.dvd_sub hr_add hr_sub
    have hr_eq2 : r = 2 := (Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp hr2
    have h2v : 2 ∣ v := hr_eq2 ▸ dvd_trans hrd1 hd₁
    obtain ⟨k, hk⟩ := hv_odd
    omega
  have hv_dvd_prod : v ∣ (s' - 1) * (s' + 1) := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast [Nat.cast_sub (by omega : 1 ≤ s')]
    rw [hs'_cast]
    linear_combination hs2
  have hd1d2_eq_v : d₁ * d₂ = v := by
    apply Nat.dvd_antisymm
    · exact hcop12.mul_dvd_of_dvd_of_dvd hd₁ hd₂
    · obtain ⟨k, hk⟩ := hd₁
      have hkdvd : k ∣ (s' - 1) / d₁ * (s' + 1) := by
        have h1 : d₁ * k ∣ d₁ * ((s' - 1) / d₁ * (s' + 1)) := by
          rw [← hk, ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left (s' - 1) v)]
          exact hv_dvd_prod
        exact (mul_dvd_mul_iff_left hd₁_pos.ne').mp h1
      have hcop_k : Nat.Coprime ((s' - 1) / d₁) k := by
        have := Nat.coprime_div_gcd_div_gcd (m := s' - 1) (n := v) hd₁_pos
        have hvk : v / d₁ = k := by rw [hk, Nat.mul_div_cancel_left _ hd₁_pos]
        simpa [d₁, hvk] using this
      have hk_s1 : k ∣ s' + 1 := hcop_k.symm.dvd_of_dvd_mul_left hkdvd
      have hk_v : k ∣ v := ⟨d₁, by rw [hk, mul_comm]⟩
      have hk_d2 : k ∣ d₂ := Nat.dvd_gcd hk_s1 hk_v
      rw [hk]
      exact mul_dvd_mul_left d₁ hk_d2
  have hd₁_lt_v : d₁ < v := by
    refine lt_of_le_of_ne (Nat.le_of_dvd hv_pos hd₁) ?_
    intro heq
    have hv_sub : v ∣ s' - 1 := heq ▸ Nat.gcd_dvd_left (s' - 1) v
    have h0 : ((s' - 1 : ℕ) : ZMod v) = 0 := (ZMod.natCast_eq_zero_iff _ v).mpr hv_sub
    rw [Nat.cast_sub (by omega : 1 ≤ s'), Nat.cast_one, hs'_cast] at h0
    exact hs1 (sub_eq_zero.mp h0)
  have hd₂_lt_v : d₂ < v := by
    refine lt_of_le_of_ne (Nat.le_of_dvd hv_pos hd₂) ?_
    intro heq
    have hv_add : v ∣ s' + 1 := heq ▸ Nat.gcd_dvd_left (s' + 1) v
    have h0 : ((s' + 1 : ℕ) : ZMod v) = 0 := (ZMod.natCast_eq_zero_iff _ v).mpr hv_add
    rw [Nat.cast_add, Nat.cast_one, hs'_cast] at h0
    exact hs_neg (by linear_combination h0)
  have hd₁_gt1 : 1 < d₁ := by
    by_contra hle
    have hd1_1 : d₁ = 1 := by omega
    rw [hd1_1, one_mul] at hd1d2_eq_v
    omega
  -- CRT projection homomorphisms `f₁ : ZMod v →+* ZMod d₁` and `f₂ : ZMod v →+* ZMod d₂`.
  let f₁ : ZMod v →+* ZMod d₁ := ZMod.castHom hd₁ (ZMod d₁)
  let f₂ : ZMod v →+* ZMod d₂ := ZMod.castHom hd₂ (ZMod d₂)
  have hf₁_s : f₁ (s : ZMod v) = 1 := by
    rw [← hs'_cast, map_natCast]
    have hsub : ((s' - 1 : ℕ) : ZMod d₁) = 0 :=
      (ZMod.natCast_eq_zero_iff _ d₁).mpr (Nat.gcd_dvd_left (s' - 1) v)
    rw [Nat.cast_sub (by omega : 1 ≤ s'), Nat.cast_one] at hsub
    exact sub_eq_zero.mp hsub
  have hf₂_s : f₂ (s : ZMod v) = -1 := by
    rw [← hs'_cast, map_natCast]
    have hadd : ((s' + 1 : ℕ) : ZMod d₂) = 0 :=
      (ZMod.natCast_eq_zero_iff _ d₂).mpr (Nat.gcd_dvd_left (s' + 1) v)
    rw [Nat.cast_add, Nat.cast_one] at hadd
    linear_combination hadd
  have hcrt_inj : ∀ x y : ZMod v, f₁ x = f₁ y → f₂ x = f₂ y → x = y := by
    intro x y h1 h2
    have h1' : f₁ (x - y) = 0 := by rw [map_sub, h1, sub_self]
    have h2' : f₂ (x - y) = 0 := by rw [map_sub, h2, sub_self]
    have hd1z : d₁ ∣ (x - y).val := by
      rw [← ZMod.natCast_eq_zero_iff]
      rw [← ZMod.natCast_zmod_val (x - y), map_natCast] at h1'
      exact h1'
    have hd2z : d₂ ∣ (x - y).val := by
      rw [← ZMod.natCast_eq_zero_iff]
      rw [← ZMod.natCast_zmod_val (x - y), map_natCast] at h2'
      exact h2'
    have hvz : v ∣ (x - y).val := by
      have hmul_dvd : d₁ * d₂ ∣ (x - y).val := hcop12.mul_dvd_of_dvd_of_dvd hd1z hd2z
      rwa [hd1d2_eq_v] at hmul_dvd
    have hxy0 : x - y = 0 := by
      rw [← ZMod.natCast_zmod_val (x - y)]
      exact (ZMod.natCast_eq_zero_iff _ v).mpr hvz
    exact sub_eq_zero.mp hxy0
  have hfix_iff : ∀ x : ZMod v, (s : ZMod v) * x = x ↔ f₂ x = 0 := by
    intro x
    constructor
    · intro hx
      have h2 := congrArg f₂ hx
      rw [map_mul, hf₂_s, neg_one_mul] at h2
      have h2x : (2 : ZMod d₂) * f₂ x = 0 := by linear_combination -h2
      exact mul_left_injective_zmod hd₂_odd.coprime_two_left (by simpa using h2x)
    · intro hx0
      apply hcrt_inj
      · rw [map_mul, hf₁_s, one_mul]
      · rw [map_mul, hf₂_s, hx0, mul_zero]
  -- Fixed subset `F_B = {x ∈ B₀ | f₂ x = 0}` and mod-`d₁` fibers `fib r`.
  let F_B : Finset (ZMod v) := B₀.filter (fun x => f₂ x = 0)
  let fib : ZMod d₁ → Finset (ZMod v) := fun r => B₀.filter (fun x => f₁ x = r)
  -- Lemma A: every `x ∈ F_B` has fiber `{x}` of size `1`.
  have hfib_eq_one : ∀ x ∈ F_B, (fib (f₁ x)).card = 1 := by
    intro x hxFB
    have hxB : x ∈ B₀ := (mem_filter.mp hxFB).1
    have hfx2 : f₂ x = 0 := (mem_filter.mp hxFB).2
    have hsub : fib (f₁ x) = {x} := by
      ext y
      simp only [fib, mem_filter, mem_singleton]
      constructor
      · rintro ⟨hyB, hfy1⟩
        by_contra hyx
        have hsyB : (s : ZMod v) * y ∈ B₀ := hsfix y hyB
        have hdiff : y - x = x - (s : ZMod v) * y := by
          apply hcrt_inj
          · rw [map_sub, map_sub, map_mul, hf₁_s, one_mul, hfy1]
          · rw [map_sub, map_sub, map_mul, hf₂_s, hfx2]; ring
        exact isZModPDS_no_collision hB₀ hyB hxB hxB hsyB hdiff (sub_ne_zero.mpr hyx) hyx
      · rintro rfl
        exact ⟨hxB, rfl⟩
    rw [hsub, card_singleton]
  -- Lemma B: every `r ∉ F_B.image f₁` has fiber of size `0` or `2`.
  have hfib_zero_or_two : ∀ r : ZMod d₁, r ∉ F_B.image f₁ →
      (fib r).card = 0 ∨ (fib r).card = 2 := by
    intro r hr_not
    by_cases hemp : (fib r).Nonempty
    · right
      obtain ⟨x, hx_fib⟩ := hemp
      have hxB : x ∈ B₀ := (mem_filter.mp hx_fib).1
      have hfx1 : f₁ x = r := (mem_filter.mp hx_fib).2
      have hfx2 : f₂ x ≠ 0 := fun h0 => hr_not (mem_image.mpr ⟨x, mem_filter.mpr ⟨hxB, h0⟩, hfx1⟩)
      have hsx_ne : (s : ZMod v) * x ≠ x := fun h => hfx2 ((hfix_iff x).mp h)
      have hsxB : (s : ZMod v) * x ∈ B₀ := hsfix x hxB
      have hsx_fib : (s : ZMod v) * x ∈ fib r :=
        mem_filter.mpr ⟨hsxB, by rw [map_mul, hf₁_s, one_mul, hfx1]⟩
      have hpair : fib r = {x, (s : ZMod v) * x} := by
        ext y
        simp only [fib, mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hyB, hfy1⟩
          by_contra hnot
          push Not at hnot
          obtain ⟨hyx, hysx⟩ := hnot
          have hsyB : (s : ZMod v) * y ∈ B₀ := hsfix y hyB
          have hdiff : x - (s : ZMod v) * y = y - (s : ZMod v) * x := by
            apply hcrt_inj
            · rw [map_sub, map_sub, map_mul, map_mul, hf₁_s, one_mul, one_mul, hfx1, hfy1]
            · rw [map_sub, map_sub, map_mul, map_mul, hf₂_s]; ring
          have hnz : x - (s : ZMod v) * y ≠ 0 := by
            intro h0
            have hx_sy : x = (s : ZMod v) * y := sub_eq_zero.mp h0
            apply hysx
            calc y = 1 * y := (one_mul y).symm
              _ = (s : ZMod v) ^ 2 * y := by rw [hs2]
              _ = (s : ZMod v) * ((s : ZMod v) * y) := by ring
              _ = (s : ZMod v) * x := by rw [← hx_sy]
          exact isZModPDS_no_collision hB₀ hxB hsyB hyB hsxB hdiff hnz hyx.symm
        · rintro (rfl | rfl)
          · exact ⟨hxB, hfx1⟩
          · exact ⟨hsxB, by rw [map_mul, hf₁_s, one_mul, hfx1]⟩
      rw [hpair, Finset.card_pair hsx_ne.symm]
    · left
      exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hemp)
  -- Lemma C: `F_B` is a PDS in `ker f₂`, giving `d₁ = m ^ 2 + m + 1` where `m = F_B.card - 1`.
  let ker2 : Finset (ZMod v) := Finset.univ.filter (fun z => f₂ z = 0)
  have hker2_card : ker2.card = d₁ := by
    rw [← Fintype.card_fin d₁]
    refine Finset.card_bij
      (fun z _ => (⟨z.val / d₂,
        (Nat.div_lt_iff_lt_mul hd₂_pos).mpr (by rw [hd1d2_eq_v]; exact ZMod.val_lt z)⟩ : Fin d₁))
      ?_ ?_ ?_
    · intro z _
      exact mem_univ _
    · intro z₁ hz₁ z₂ hz₂ heq
      have hfz1 : f₂ z₁ = 0 := (mem_filter.mp hz₁).2
      have hfz2 : f₂ z₂ = 0 := (mem_filter.mp hz₂).2
      have hd2z1 : d₂ ∣ z₁.val := by
        rw [← ZMod.natCast_eq_zero_iff]
        rw [← ZMod.natCast_zmod_val z₁, map_natCast] at hfz1
        exact hfz1
      have hd2z2 : d₂ ∣ z₂.val := by
        rw [← ZMod.natCast_eq_zero_iff]
        rw [← ZMod.natCast_zmod_val z₂, map_natCast] at hfz2
        exact hfz2
      have hdiv_eq : z₁.val / d₂ = z₂.val / d₂ := congrArg Fin.val heq
      have hval_eq : z₁.val = z₂.val := by
        rw [← Nat.div_mul_cancel hd2z1, ← Nat.div_mul_cancel hd2z2, hdiv_eq]
      exact (ZMod.val_injective v) hval_eq
    · intro k _
      let z : ZMod v := ((k.1 * d₂ : ℕ) : ZMod v)
      have hz_lt : k.1 * d₂ < v := by
        rw [← hd1d2_eq_v]
        exact Nat.mul_lt_mul_of_pos_right k.2 hd₂_pos
      have hz_mem : z ∈ ker2 := by
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        change f₂ ((k.1 * d₂ : ℕ) : ZMod v) = 0
        rw [map_natCast, Nat.cast_mul, ZMod.natCast_self, mul_zero]
      refine ⟨z, hz_mem, ?_⟩
      ext
      simp only [z, ZMod.val_natCast_of_lt hz_lt, Nat.mul_div_cancel _ hd₂_pos]
  have hFB_offDiag_card : F_B.offDiag.card = d₁ - 1 := by
    have h0_mem_ker2 : (0 : ZMod v) ∈ ker2 := mem_filter.mpr ⟨mem_univ _, map_zero f₂⟩
    have her_card : (ker2.erase 0).card = d₁ - 1 := by
      rw [Finset.card_erase_of_mem h0_mem_ker2, hker2_card]
    rw [← her_card]
    refine Finset.card_bij (fun p _ => p.1 - p.2) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      rw [mem_offDiag] at hp
      obtain ⟨ha, hb, hab⟩ := hp
      refine mem_erase.mpr ⟨sub_ne_zero.mpr hab, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      rw [map_sub, (mem_filter.mp ha).2, (mem_filter.mp hb).2, sub_self]
    · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ hdiff
      rw [mem_offDiag] at hp₁ hp₂
      have hnz : a₁ - b₁ ≠ 0 := sub_ne_zero.mpr hp₁.2.2
      by_contra hne
      have ha_ne : a₁ ≠ a₂ := fun ha => hne (Prod.ext ha (by linear_combination ha - hdiff))
      exact isZModPDS_no_collision hB₀ (mem_filter.mp hp₁.1).1 (mem_filter.mp hp₁.2.1).1
        (mem_filter.mp hp₂.1).1 (mem_filter.mp hp₂.2.1).1 hdiff hnz ha_ne
    · intro z hz
      have hz0 : z ≠ 0 := (mem_erase.mp hz).1
      have hfz : f₂ z = 0 := (mem_filter.mp (mem_erase.mp hz).2).2
      obtain ⟨⟨a, b⟩, ⟨haB, hbB, hab, hdiff⟩, _⟩ := hB₀ z hz0
      have hfab2 : f₂ a = f₂ b := by
        have := congrArg f₂ hdiff
        rw [map_sub, hfz] at this
        exact sub_eq_zero.mp this
      have hfa2 : f₂ a = 0 := by
        by_contra hfa_nz
        have hsa_ne : (s : ZMod v) * a ≠ a := fun h => hfa_nz ((hfix_iff a).mp h)
        have hsd : (s : ZMod v) * a - (s : ZMod v) * b = a - b := by
          apply hcrt_inj
          · rw [map_sub, map_sub, map_mul, map_mul, hf₁_s, one_mul, one_mul]
          · rw [map_sub, map_sub, map_mul, map_mul, hf₂_s, hfab2]; ring
        exact isZModPDS_no_collision hB₀ (hsfix a haB) (hsfix b hbB) haB hbB hsd
          (by rw [hsd, hdiff]; exact hz0) hsa_ne
      have hfb2 : f₂ b = 0 := hfab2.symm.trans hfa2
      exact ⟨(a, b), mem_offDiag.mpr ⟨mem_filter.mpr ⟨haB, hfa2⟩, mem_filter.mpr ⟨hbB, hfb2⟩, hab⟩,
        hdiff⟩
  have hFB_pos : 1 ≤ F_B.card := by
    by_contra h0
    have hcard0 : F_B.card = 0 := by omega
    rw [Finset.offDiag_card, hcard0] at hFB_offDiag_card
    omega
  let m : ℕ := F_B.card - 1
  have hFB_card : F_B.card = m + 1 := by omega
  have hd₁_eq : d₁ = m ^ 2 + m + 1 := by
    have hoff : F_B.offDiag.card = F_B.card * F_B.card - F_B.card := F_B.offDiag_card
    rw [hoff, hFB_card] at hFB_offDiag_card
    have hmul : (m + 1) * (m + 1) - (m + 1) = m ^ 2 + m := by
      have : (m + 1) * (m + 1) = (m ^ 2 + m) + (m + 1) := by ring
      omega
    omega
  -- Final algebraic punchline via `zmodPDS_mod_divisor_sq_sum`.
  obtain ⟨hsum1, hsum2⟩ := zmodPDS_mod_divisor_sq_sum hd₁ hB₀ hcard
  let R₁ : Finset (ZMod d₁) := F_B.image f₁
  have hR₁_card : R₁.card = m + 1 := by
    rw [← hFB_card]
    refine Finset.card_image_of_injOn ?_
    intro x hx y hy hxy
    exact hcrt_inj x y hxy ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  let R₂ : Finset (ZMod d₁) := (Finset.univ \ R₁).filter (fun r => (fib r).card = 2)
  have hsum_part : ∀ g : ℕ → ℕ, g 0 = 0 →
      (∑ r : ZMod d₁, g (fib r).card) = R₁.card * g 1 + R₂.card * g 2 := by
    intro g hg0
    have hdisj : Disjoint R₁ (Finset.univ \ R₁) := disjoint_sdiff_self_right
    have hunion : R₁ ∪ (Finset.univ \ R₁) = Finset.univ := Finset.union_sdiff_of_subset (subset_univ _)
    rw [← hunion, Finset.sum_union hdisj]
    have h1 : ∑ r ∈ R₁, g (fib r).card = R₁.card * g 1 := by
      calc ∑ r ∈ R₁, g (fib r).card
          = ∑ _r ∈ R₁, g 1 := by
              refine Finset.sum_congr rfl (fun r hr => ?_)
              obtain ⟨x, hxFB, rfl⟩ := mem_image.mp hr
              rw [hfib_eq_one x hxFB]
        _ = R₁.card * g 1 := by simp
    have h2 : ∑ r ∈ Finset.univ \ R₁, g (fib r).card = R₂.card * g 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ \ R₁)
            (p := fun r => (fib r).card = 2)]
      have hzero : ∑ r ∈ (Finset.univ \ R₁).filter (fun r => ¬ (fib r).card = 2),
          g (fib r).card = 0 := by
        refine Finset.sum_eq_zero (fun r hr => ?_)
        have hr_not : r ∉ R₁ := (mem_sdiff.mp (mem_filter.mp hr).1).2
        have hne2 : (fib r).card ≠ 2 := (mem_filter.mp hr).2
        have h0 : (fib r).card = 0 := (hfib_zero_or_two r hr_not).resolve_right hne2
        rw [h0, hg0]
      rw [hzero, add_zero]
      calc ∑ r ∈ R₂, g (fib r).card
          = ∑ _r ∈ R₂, g 2 := Finset.sum_congr rfl (fun r hr => by rw [(mem_filter.mp hr).2])
        _ = R₂.card * g 2 := by simp
    rw [h1, h2]
  have heq1 : (m + 1) + 2 * R₂.card = q + 1 := by
    have h := hsum_part id rfl
    simp only [id_eq, mul_one, hR₁_card] at h
    have hsum1' : ∑ r : ZMod d₁, (fib r).card = q + 1 := hsum1
    omega
  have heq2 : (m + 1) + 4 * R₂.card = q + d₂ := by
    have h := hsum_part (fun n => n ^ 2) (by decide)
    simp only [one_pow, mul_one, hR₁_card] at h
    have hdiv : (q ^ 2 + q + 1) / d₁ = d₂ := by
      change v / d₁ = d₂
      rw [← hd1d2_eq_v, Nat.mul_div_cancel_left _ hd₁_pos]
    have hsum2' : ∑ r : ZMod d₁, (fib r).card ^ 2 = q + d₂ := by
      change ∑ r : ZMod d₁, (B₀.filter (fun x => ZMod.castHom hd₁ (ZMod d₁) x = r)).card ^ 2 =
        q + d₂
      rw [← hdiv]
      exact hsum2
    omega
  have hd2_add_m : d₂ + m = q + 1 := by omega
  have hm_lt_q : m < q := by
    by_contra hge
    have hqm : q ≤ m := by omega
    have hsq : q ^ 2 ≤ m ^ 2 := by simpa [sq] using Nat.mul_le_mul hqm hqm
    omega
  have hquad_z : ((q : ℤ) - (m : ℤ) ^ 2) * ((q : ℤ) - (m : ℤ)) = 0 := by
    have h1z : (d₁ : ℤ) * (d₂ : ℤ) = (q : ℤ) ^ 2 + (q : ℤ) + 1 := by
      exact_mod_cast hd1d2_eq_v
    have h2z : (d₁ : ℤ) = (m : ℤ) ^ 2 + (m : ℤ) + 1 := by exact_mod_cast hd₁_eq
    have h3z : (d₂ : ℤ) + (m : ℤ) = (q : ℤ) + 1 := by exact_mod_cast hd2_add_m
    linear_combination -h1z + ((q : ℤ) + 1 - (m : ℤ)) * h2z + (d₁ : ℤ) * h3z
  have hqm_ne : (q : ℤ) - (m : ℤ) ≠ 0 := by omega
  have hqm2 : (q : ℤ) = (m : ℤ) ^ 2 := sub_eq_zero.mp ((mul_eq_zero.mp hquad_z).resolve_right hqm_ne)
  exact ⟨m, by exact_mod_cast hqm2⟩

/-- Even-order multiplier theorem: if a planar cyclic PDS `B₀ ⊆ ZMod (q ^ 2 + q + 1)` of order
`q > 0` is fixed by a coprime multiplier `t` whose multiplicative order in `(ZMod v)ˣ` is even,
then `q` is a perfect square. -/
@[category research solved, AMS 5 11]
theorem zmodPDS_even_order_multiplier_isSquare {q t : ℕ} (hq : 0 < q)
    (hcop : Nat.Coprime t (q ^ 2 + q + 1))
    {B₀ : Finset (ZMod (q ^ 2 + q + 1))}
    (hB₀ : Scratch329.IsZModPDS B₀) (hcard : B₀.card = q + 1)
    (htfix : ∀ x ∈ B₀, (t : ZMod (q ^ 2 + q + 1)) * x ∈ B₀)
    (heven : Even (orderOf (ZMod.unitOfCoprime t hcop))) :
    ∃ m : ℕ, q = m ^ 2 := by
  let v := q ^ 2 + q + 1
  have : NeZero v := ⟨by positivity⟩
  let u : (ZMod v)ˣ := ZMod.unitOfCoprime t hcop
  have hord_pos : 0 < orderOf u := orderOf_pos u
  obtain ⟨j, hj⟩ := heven
  change orderOf u = j + j at hj
  have hj_pos : 0 < j := by omega
  have hj_lt : j < orderOf u := by omega
  have hpow_fix : ∀ k : ℕ, ∀ x ∈ B₀, ((t ^ k : ℕ) : ZMod v) * x ∈ B₀ := by
    intro k
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
      intro x hx
      have hmul : ((t ^ (k + 1) : ℕ) : ZMod v) * x = (t : ZMod v) * (((t ^ k : ℕ) : ZMod v) * x) := by
        push_cast; ring
      rw [hmul]
      exact htfix _ (ih x hx)
  have hu_cast : (u : ZMod v) = (t : ZMod v) := ZMod.coe_unitOfCoprime t hcop
  have hs2 : ((t ^ j : ℕ) : ZMod v) ^ 2 = 1 := by
    have hpow : u ^ (j + j) = 1 := by rw [← hj]; exact pow_orderOf_eq_one u
    have hcast := congrArg (fun x : (ZMod v)ˣ => (x : ZMod v)) hpow
    simp only [Units.val_pow_eq_pow_val, hu_cast, Units.val_one] at hcast
    push_cast
    rw [← pow_mul, mul_two]
    exact hcast
  have hs1 : ((t ^ j : ℕ) : ZMod v) ≠ 1 := by
    intro h1
    have huj : u ^ j = 1 := by
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, hu_cast, Units.val_one]
      simpa using h1
    have hle := orderOf_le_of_pow_eq_one hj_pos huj
    omega
  exact zmodPDS_involution_multiplier_isSquare hq hB₀ hcard (hpow_fix j) hs2 hs1

/-- Full Hall–Ostrom–Mann Jacobi-`-1` criterion: if a planar cyclic PDS `B₀ ⊆ ZMod (q ^ 2 + q + 1)`
of order `q > 0` is fixed by a coprime multiplier `t`, and there exists a divisor
`d ∣ q ^ 2 + q + 1` with `jacobiSym (t : ℤ) d = -1`, then `q` is a perfect square. -/
@[category research solved, AMS 5 11]
theorem zmodPDS_jacobi_neg_one_multiplier_isSquare {q t d : ℕ} (hq : 0 < q)
    (hcop : Nat.Coprime t (q ^ 2 + q + 1)) (hd : d ∣ q ^ 2 + q + 1)
    {B₀ : Finset (ZMod (q ^ 2 + q + 1))}
    (hB₀ : Scratch329.IsZModPDS B₀) (hcard : B₀.card = q + 1)
    (htfix : ∀ x ∈ B₀, (t : ZMod (q ^ 2 + q + 1)) * x ∈ B₀)
    (hjac : jacobiSym (t : ℤ) d = -1) :
    ∃ m : ℕ, q = m ^ 2 := by
  let v := q ^ 2 + q + 1
  have : NeZero v := ⟨by positivity⟩
  let u : (ZMod v)ˣ := ZMod.unitOfCoprime t hcop
  apply zmodPDS_even_order_multiplier_isSquare hq hcop hB₀ hcard htfix
  by_contra hnot_even
  have hodd : Odd (orderOf u) := Nat.not_even_iff_odd.mp hnot_even
  have hu_pow : u ^ orderOf u = 1 := pow_orderOf_eq_one u
  have htk_zmod : ((t ^ orderOf u : ℕ) : ZMod v) = 1 := by
    have h := congrArg (fun x : (ZMod v)ˣ => (x : ZMod v)) hu_pow
    simp only [Units.val_pow_eq_pow_val, Units.val_one] at h
    have hu_c : (u : ZMod v) = (t : ZMod v) := ZMod.coe_unitOfCoprime t hcop
    rw [hu_c] at h
    push_cast
    exact h
  have hd_dvd : (d : ℤ) ∣ ((t : ℤ) ^ orderOf u - 1) := by
    have hpos : 1 ≤ t ^ orderOf u := by
      have ht0 : t ≠ 0 := by
        intro ht0
        rw [ht0, Nat.coprime_zero_left] at hcop
        omega
      exact Nat.one_le_pow _ _ (Nat.pos_of_ne_zero ht0)
    have hv_dvd : v ∣ t ^ orderOf u - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpos, Nat.cast_one, htk_zmod, sub_self]
    have hd_nat : d ∣ t ^ orderOf u - 1 := dvd_trans hd hv_dvd
    have hzd : (d : ℤ) ∣ ((t ^ orderOf u - 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hd_nat
    rwa [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_one] at hzd
  have hmod : ((t : ℤ) ^ orderOf u) % (d : ℤ) = (1 : ℤ) % (d : ℤ) :=
    Int.modEq_iff_dvd.mpr (by simpa using dvd_neg.mpr hd_dvd)
  have hj1 : jacobiSym ((t : ℤ) ^ orderOf u) d = 1 := by
    rw [jacobiSym.mod_left' hmod, jacobiSym.one_left]
  have hj2 : jacobiSym ((t : ℤ) ^ orderOf u) d = -1 := by
    rw [jacobiSym.pow_left, hjac, hodd.neg_one_pow]
  omega

/-- Hall–Ostrom–Mann Quadratic Reciprocity Theorem (known; Ghinelli–Jungnickel Thm. 3.14):
no planar cyclic perfect difference set of non-square order `q > 0` exists when
`q % 4 = 1 ∨ q % 4 = 2` and `q` is divisible by a prime `p ≡ 3 (mod 4)`. -/
@[category research solved, AMS 5 11]
theorem not_exists_pds_of_nonsquare_prime_mod_four_eq_three
    {q p : ℕ} (hq : 0 < q) (hnsq : ∀ m : ℕ, q ≠ m ^ 2)
    (hp : p.Prime) (hpq : p ∣ q) (hp4 : p % 4 = 3)
    (hq4 : q % 4 = 1 ∨ q % 4 = 2)
    (D : Set ℕ) :
    ¬ IsPerfectDifferenceSet D (q ^ 2 + q + 1) := by
  intro hD
  let v := q ^ 2 + q + 1
  have : NeZero v := ⟨by positivity⟩
  obtain ⟨B, hBD, hB⟩ := Scratch329.pds_to_zmodPDS hD
  have hBne : B.Nonempty := by
    by_contra hemp
    have hBe : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
    have hv_gt1 : 1 < v := by dsimp [v]; nlinarith
    have h1nz : (1 : ZMod v) ≠ 0 := by
      intro h0
      have := (ZMod.natCast_eq_zero_iff 1 v).mp (by simpa using h0)
      have := Nat.le_of_dvd (by decide) this
      omega
    obtain ⟨⟨a, _⟩, ⟨ha, _, _, _⟩, _⟩ := hB 1 h1nz
    rw [hBe] at ha
    exact Finset.notMem_empty a ha
  have hcard : B.card = q + 1 := zmodPDS_card_eq_succ hB (Finset.card_pos.mpr hBne)
  obtain ⟨c, hB₀, hB₀card, hprime, _⟩ := zmodPDS_canonical_translate hq hB hcard
  have hpfix := hprime p hp hpq
  have hcop : Nat.Coprime p v := coprime_sq_add_add_one_of_prime_dvd hp hpq
  have hv4 : v % 4 = 3 := by
    dsimp [v]
    rcases hq4 with h | h <;> simp [Nat.add_mod, Nat.pow_mod, h]
  have hjac : jacobiSym (p : ℤ) v = -1 := by
    rw [jacobiSym.quadratic_reciprocity_three_mod_four hp4 hv4]
    have hvp : (v : ℤ) % (p : ℤ) = (1 : ℤ) % (p : ℤ) := by
      rw [← Int.ModEq, Int.modEq_iff_dvd]
      obtain ⟨k, hk⟩ := hpq
      refine ⟨-(q * k + k : ℤ), ?_⟩
      dsimp [v]
      push_cast [hk]
      ring
    rw [jacobiSym.mod_left' hvp, jacobiSym.one_left]
  obtain ⟨m, hm⟩ :=
    zmodPDS_jacobi_neg_one_multiplier_isSquare hq hcop (dvd_refl v) hB₀ hB₀card hpfix hjac
  exact hnsq m hm

/-- Corollary for `{0, 1, 3, 11}`: eliminates every odd non-square order `q ≡ 1 (mod 4)` divisible
by any prime `p ≡ 3 (mod 4)` (directly narrowing `not_embeds_0_1_3_11_remaining` on composite
orders such as `q = 7 * 19, 7 * 23, 19 * 23, ...`). -/
@[category research solved, AMS 5 11]
theorem not_embeds_0_1_3_11_of_nonsquare_prime_mod_four_eq_three
    {q p : ℕ} (hq : 0 < q) (hnsq : ∀ m : ℕ, q ≠ m ^ 2)
    (hp : p.Prime) (hpq : p ∣ q) (hp4 : p % 4 = 3) (hq4 : q % 4 = 1 ∨ q % 4 = 2)
    (D : Set ℕ) (_hsub : (({0, 1, 3, 11} : Finset ℕ) : Set ℕ) ⊆ D) :
    ¬ IsPerfectDifferenceSet D (q ^ 2 + q + 1) :=
  not_exists_pds_of_nonsquare_prime_mod_four_eq_three hq hnsq hp hpq hp4 hq4 D

/-- Strengthened `7 ∣ q` exclusion for `{0, 1, 4, 11}`: no planar cyclic PDS of order `q` with
`7 ∣ q` and `q % 12 ≠ 11` contains `{0, 1, 4, 11}` (combining even-order exclusion, Round 2's
`q % 3 ≠ 2` theorem, and Hall–Ostrom–Mann Quadratic Reciprocity for `p = 7 ≡ 3 (mod 4)`). -/
@[category research solved, AMS 5 11]
theorem not_embeds_0_1_4_11_of_seven_dvd_mod_twelve_ne_eleven
    (q : ℕ) (hq7 : 7 ∣ q) (hq12 : q % 12 ≠ 11) (D : Set ℕ)
    (hsub : (({0, 1, 4, 11} : Finset ℕ) : Set ℕ) ⊆ D) :
    ¬ IsPerfectDifferenceSet D (q ^ 2 + q + 1) := by
  by_cases hev : Even q
  · exact not_embeds_0_1_4_11_even_order q hev D hsub
  · by_cases hmod3 : q % 3 = 2
    · have hq_pos : 0 < q := by omega
      have hnsq : ∀ m : ℕ, q ≠ m ^ 2 := by
        intro m hm
        have hsq3 : m ^ 2 % 3 = 0 ∨ m ^ 2 % 3 = 1 := by
          have : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
          rcases this with h | h | h <;> simp [Nat.pow_mod, h]
        omega
      have hodd : q % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hev)
      have hq4 : q % 4 = 1 ∨ q % 4 = 2 := Or.inl (by clear hq7 D hsub hev hq_pos hnsq; omega)
      exact not_exists_pds_of_nonsquare_prime_mod_four_eq_three hq_pos hnsq
        (by decide : Nat.Prime 7) hq7 (by decide) hq4 D
    · exact not_embeds_0_1_4_11_of_seven_dvd_of_mod_three_ne_two q hq7 hmod3 D hsub

/-- Coefficient of a product of indicator sums in `AddMonoidAlgebra ℤ (ZMod v)`. -/
@[category API, AMS 5 11]
lemma addMonoidAlgebra_int_sum_single_mul_apply {v : ℕ} (S₁ S₂ : Finset (ZMod v))
    (f₁ f₂ : ZMod v → ZMod v) (g : ZMod v) :
    (((∑ a ∈ S₁, AddMonoidAlgebra.single (f₁ a) (1 : ℤ)) *
      (∑ b ∈ S₂, AddMonoidAlgebra.single (f₂ b) (1 : ℤ))).coeff g) =
      (((S₁ ×ˢ S₂).filter (fun xy => f₁ xy.1 + f₂ xy.2 = g)).card : ℤ) := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, AddMonoidAlgebra.single_mul_single, one_mul]
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp_rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  rw [← Finset.sum_product']
  rw [Finset.sum_boole]

/-- Abstract idempotent-lift step for Wilbrink's theorem at `p = 3`: in any commutative ring `R`
with reduction `π : R →+* R₃` and a mod-9 divisibility predicate `div9` closed under subtraction,
products of `ker π` elements, and `3`-multiples of `ker π` elements, if `D, Dneg, T` satisfy
`D * Dneg = q • 1 + T`, `T * T = v • T`, `π D ^ 3 = π D`, `π Dneg ^ 3 = π Dneg`,
`π T * π T = π T`, `π D * π Dneg = π T`, `π D * π T = π T`, `π Dneg * π T = π T`,
and `div9 (q • a) → π a = 0`, then `π (D ^ 2 + Dneg ^ 2 - 1 - T) = 0`. -/
@[category API, AMS 5 11]
lemma wilbrink_three_abstract_ring {R R₃ : Type*} [CommRing R] [CommRing R₃]
    (π : R →+* R₃) (div9 : R → Prop) (q v : ℕ)
    (hdiv9_sub : ∀ a b, div9 a → div9 b → div9 (a - b))
    (hdiv9_mul : ∀ a b, π a = 0 → π b = 0 → div9 (a * b))
    (hdiv9_mul_left : ∀ a b, div9 a → div9 (a * b))
    (hdiv9_smul : ∀ (m : ℤ) (a : R), (3 : ℤ) ∣ m → π a = 0 → div9 (m • a))
    (hq9_cancel : ∀ a : R, div9 ((q : ℤ) • a) → π a = 0)
    (h3_vsub1 : (3 : ℤ) ∣ (v : ℤ) - 1)
    (D Dneg T : R)
    (hDDneg : D * Dneg = (q : ℤ) • (1 : R) + T)
    (hTT : T * T = (v : ℤ) • T)
    (hπD3 : π D ^ 3 = π D) (hπDneg3 : π Dneg ^ 3 = π Dneg)
    (hπT2 : π T * π T = π T) (hπDDneg : π D * π Dneg = π T)
    (hπDT : π D * π T = π T) (hπDnegT : π Dneg * π T = π T) :
    π (D ^ 2 + Dneg ^ 2 - 1 - T) = 0 := by
  obtain ⟨E₀, hE₀⟩ : ∃ E₀ : R, E₀ = (1 - D ^ 2) * (1 - Dneg ^ 2) * (1 - T) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : R, E = 3 * E₀ ^ 2 - 2 * E₀ ^ 3 := ⟨_, rfl⟩
  have hπE₀_D : π (E₀ * D) = 0 := by
    have h : E₀ * D = (1 - Dneg ^ 2) * (1 - T) * (D - D ^ 3) := by rw [hE₀]; ring
    rw [h, map_mul, map_sub, map_pow, hπD3, sub_self, mul_zero]
  have hπE₀_Dneg : π (E₀ * Dneg) = 0 := by
    have h : E₀ * Dneg = (1 - D ^ 2) * (1 - T) * (Dneg - Dneg ^ 3) := by rw [hE₀]; ring
    rw [h, map_mul, map_sub, map_pow, hπDneg3, sub_self, mul_zero]
  have hπE₀_T : π (E₀ * T) = 0 := by
    have h : E₀ * T = (1 - D ^ 2) * (1 - Dneg ^ 2) * (T - T * T) := by rw [hE₀]; ring
    simp only [h, map_mul, map_sub, hπT2, sub_self, mul_zero]
  have hπE₀_idem : π (E₀ ^ 2 - E₀) = 0 := by
    have h1 : (1 - π D ^ 2) ^ 2 = 1 - π D ^ 2 := by
      have : π D ^ 4 = π D ^ 2 := by
        calc π D ^ 4 = π D ^ 3 * π D := by ring
          _ = π D * π D := by rw [hπD3]
          _ = π D ^ 2 := by ring
      linear_combination this
    have h2 : (1 - π Dneg ^ 2) ^ 2 = 1 - π Dneg ^ 2 := by
      have : π Dneg ^ 4 = π Dneg ^ 2 := by
        calc π Dneg ^ 4 = π Dneg ^ 3 * π Dneg := by ring
          _ = π Dneg * π Dneg := by rw [hπDneg3]
          _ = π Dneg ^ 2 := by ring
      linear_combination this
    have h3 : (1 - π T) ^ 2 = 1 - π T := by linear_combination hπT2
    rw [map_sub, map_pow, hE₀]
    simp only [map_mul, map_sub, map_one, map_pow]
    rw [mul_pow, mul_pow, h1, h2, h3, sub_self]
  have hπE_sub : π (E - E₀) = 0 := by
    have h : E - E₀ = (E₀ ^ 2 - E₀) * (1 - 2 * E₀) := by rw [hE]; ring
    rw [h, map_mul, hπE₀_idem, zero_mul]
  have hπE_D : π (E * D) = 0 := by
    have h : E * D = (E - E₀) * D + E₀ * D := by ring
    rw [h, map_add, map_mul, hπE_sub, zero_mul, zero_add, hπE₀_D]
  have hπE_Dneg : π (E * Dneg) = 0 := by
    have h : E * Dneg = (E - E₀) * Dneg + E₀ * Dneg := by ring
    rw [h, map_add, map_mul, hπE_sub, zero_mul, zero_add, hπE₀_Dneg]
  have h9_Eidem : div9 (E ^ 2 - E) := by
    have h : E ^ 2 - E = ((E₀ ^ 2 - E₀) * (E₀ ^ 2 - E₀)) * (-(3 - 2 * E₀) * (2 * E₀ + 1)) := by
      rw [hE]; ring
    rw [h]
    exact hdiv9_mul_left _ _ (hdiv9_mul _ _ hπE₀_idem hπE₀_idem)
  have h9_ET : div9 (E * T) := by
    have h1 : div9 ((E₀ * T) * (E₀ * T)) := hdiv9_mul _ _ hπE₀_T hπE₀_T
    have h2 : (E₀ * T) * (E₀ * T) - ((v : ℤ) - 1) • (E₀ * (E₀ * T)) = E₀ ^ 2 * T := by
      have hm : (E₀ * T) * (E₀ * T) = (v : ℤ) • (E₀ * (E₀ * T)) := by
        calc (E₀ * T) * (E₀ * T) = E₀ ^ 2 * (T * T) := by ring
          _ = E₀ ^ 2 * ((v : ℤ) • T) := by rw [hTT]
          _ = (v : ℤ) • (E₀ * (E₀ * T)) := by rw [mul_smul_comm, sq, mul_assoc]
      have hsq : E₀ * (E₀ * T) = E₀ ^ 2 * T := by ring
      rw [hm, sub_smul, one_smul, sub_sub_cancel, hsq]
    have h3 : div9 (E₀ ^ 2 * T) := by
      rw [← h2]
      exact hdiv9_sub _ _ h1
        (hdiv9_smul ((v : ℤ) - 1) (E₀ * (E₀ * T)) h3_vsub1 (by rw [map_mul, hπE₀_T, mul_zero]))
    have hET : E * T = (E₀ ^ 2 * T) * (3 - 2 * E₀) := by rw [hE]; ring
    rw [hET]
    exact hdiv9_mul_left _ _ h3
  have h9_qE : div9 ((q : ℤ) • E) := by
    have hident : (q : ℤ) • E =
        (E * D) * (E * Dneg) - (E ^ 2 - E) * ((q : ℤ) • (1 : R) + T) - E * T := by
      calc (q : ℤ) • E
          = E * ((q : ℤ) • (1 : R) + T) - E * T := by
              rw [mul_add, mul_smul_comm, mul_one, add_sub_cancel_right]
        _ = E ^ 2 * ((q : ℤ) • (1 : R) + T) - (E ^ 2 - E) * ((q : ℤ) • (1 : R) + T) - E * T := by
              ring
        _ = E ^ 2 * (D * Dneg) - (E ^ 2 - E) * ((q : ℤ) • (1 : R) + T) - E * T := by
              rw [hDDneg]
        _ = (E * D) * (E * Dneg) - (E ^ 2 - E) * ((q : ℤ) • (1 : R) + T) - E * T := by
              ring
    rw [hident]
    exact hdiv9_sub _ _ (hdiv9_sub _ _ (hdiv9_mul _ _ hπE_D hπE_Dneg)
      (hdiv9_mul_left _ _ h9_Eidem)) h9_ET
  have hπE_zero : π E = 0 := hq9_cancel E h9_qE
  have hπE₀_zero : π E₀ = 0 := by
    rw [map_sub, hπE_zero, zero_sub, neg_eq_zero] at hπE_sub
    exact hπE_sub
  have hexp : π E₀ = 1 + π T - π D ^ 2 - π Dneg ^ 2 := by
    rw [hE₀]
    simp only [map_mul, map_sub, map_one, map_pow]
    have h1 : π D ^ 2 * π Dneg ^ 2 = π T := by
      calc π D ^ 2 * π Dneg ^ 2 = (π D * π Dneg) * (π D * π Dneg) := by ring
        _ = π T * π T := by rw [hπDDneg]
        _ = π T := hπT2
    have h2 : π D ^ 2 * π T = π T := by rw [sq, mul_assoc, hπDT, hπDT]
    have h3 : π Dneg ^ 2 * π T = π T := by rw [sq, mul_assoc, hπDnegT, hπDnegT]
    calc (1 - π D ^ 2) * (1 - π Dneg ^ 2) * (1 - π T)
        = (1 - π D ^ 2 - π Dneg ^ 2 + π D ^ 2 * π Dneg ^ 2) * (1 - π T) := by ring
      _ = (1 - π D ^ 2 - π Dneg ^ 2 + π T) * (1 - π T) := by rw [h1]
      _ = 1 - π T - π D ^ 2 + π D ^ 2 * π T - π Dneg ^ 2 + π Dneg ^ 2 * π T +
            π T - π T * π T := by ring
      _ = 1 - π T - π D ^ 2 + π T - π Dneg ^ 2 + π T + π T - π T := by
            rw [h2, h3, hπT2]
      _ = 1 + π T - π D ^ 2 - π Dneg ^ 2 := by ring
  rw [hπE₀_zero] at hexp
  simp only [map_sub, map_add, map_one, map_pow]
  linear_combination hexp

/-- Wilbrink's Theorem (1985) for `p = 3`: if a planar cyclic perfect difference set of order
`q > 0` exists with `3 ∣ q` and `¬ 9 ∣ q` (`3 ∥ q`), then `q = 3`.
Proved unconditionally via an elementary zero-cyclotomic idempotent lift
`E = 3 * E₀ ^ 2 - 2 * E₀ ^ 3` in `AddMonoidAlgebra ℤ (ZMod v)`. -/
@[category research solved, AMS 5 11]
theorem zmodPDS_wilbrink_three {q : ℕ} (hq : 0 < q) (hq3 : 3 ∣ q) (hq9 : ¬ 9 ∣ q)
    {B : Finset (ZMod (q ^ 2 + q + 1))}
    (hB : Scratch329.IsZModPDS B) (hcard : B.card = q + 1) :
    q = 3 := by
  let v := q ^ 2 + q + 1
  have hv_pos : 0 < v := by positivity
  have : NeZero v := ⟨by positivity⟩
  have hv_odd : Odd v := odd_sq_add_add_one q
  obtain ⟨c, hB₀, hB₀card, hprime, hqfix⟩ := zmodPDS_canonical_translate hq hB hcard
  let B₀ := B.image (· + c)
  have h3fix : ∀ x ∈ B₀, (3 : ZMod v) * x ∈ B₀ := hprime 3 Nat.prime_three hq3
  have h0_mem : (0 : ZMod v) ∈ B₀ := zmodPDS_canonical_zero_mem_of_three_dvd hq3 hB₀card hqfix
  -- Work in `R = AddMonoidAlgebra ℤ (ZMod v)` with reduction `π : R →+* R₃`.
  let R := AddMonoidAlgebra ℤ (ZMod v)
  let R₃ := AddMonoidAlgebra (ZMod 3) (ZMod v)
  let π : R →+* R₃ :=
    ((AddMonoidAlgebra.toMultiplicative (ZMod 3) (ZMod v)).symm.toRingHom.comp
      (MonoidAlgebra.mapRingHom (Multiplicative (ZMod v)) (Int.castRingHom (ZMod 3)))).comp
        (AddMonoidAlgebra.toMultiplicative ℤ (ZMod v)).toRingHom
  have hcoeff_smul : ∀ (m : ℤ) (f : R) (x : ZMod v), (m • f).coeff x = m * f.coeff x :=
    fun m f x => by rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
  have hcoeff_add : ∀ (f g : R) (x : ZMod v), (f + g).coeff x = f.coeff x + g.coeff x :=
    fun f g x => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  have hcoeff_sub : ∀ (f g : R) (x : ZMod v), (f - g).coeff x = f.coeff x - g.coeff x :=
    fun f g x => by rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
  have hπ_coeff : ∀ (f : R) (x : ZMod v), (π f).coeff x = ((f.coeff x : ℤ) : ZMod 3) := by
    intro f x
    change (Finsupp.mapDomain Multiplicative.toAdd
      ((MonoidAlgebra.mapRingHom (Multiplicative (ZMod v)) (Int.castRingHom (ZMod 3)))
        (MonoidAlgebra.ofCoeff (Finsupp.mapDomain Multiplicative.ofAdd f.coeff))).coeff) x = _
    have h1 : Multiplicative.toAdd (Multiplicative.ofAdd x) = x := rfl
    conv_lhs => rw [← h1]
    rw [Finsupp.mapDomain_apply Multiplicative.toAdd.injective, MonoidAlgebra.coeff_mapRingHom,
      MonoidAlgebra.coeff_ofCoeff, Finsupp.mapDomain_apply Multiplicative.ofAdd.injective]
    rfl
  have hπ_single : ∀ (x : ZMod v) (a : ℤ),
      π (AddMonoidAlgebra.single x a) = AddMonoidAlgebra.single x (a : ZMod 3) := by
    intro x a
    apply AddMonoidAlgebra.coeff_injective
    ext y
    rw [hπ_coeff, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> simp
  have hdiv3_iff : ∀ f : R, (∀ x : ZMod v, (3 : ℤ) ∣ f.coeff x) ↔ π f = 0 := by
    intro f
    constructor
    · intro h
      apply AddMonoidAlgebra.coeff_injective
      ext x
      rw [hπ_coeff]
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (f.coeff x) 3).mpr (h x)
    · intro h x
      have hx := congrArg (fun g : R₃ => g.coeff x) h
      rw [hπ_coeff] at hx
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (f.coeff x) 3).mp (by simpa using hx)
  -- Helper: divisibility of products by `9` when both factors are divisible by `3`.
  have hdiv9_mul : ∀ f g : R, π f = 0 → π g = 0 → ∀ x : ZMod v, (9 : ℤ) ∣ (f * g).coeff x := by
    intro f g hf hg x
    have hf3 : ∀ a : ZMod v, (3 : ℤ) ∣ f.coeff a := (hdiv3_iff f).mpr hf
    have hg3 : ∀ b : ZMod v, (3 : ℤ) ∣ g.coeff b := (hdiv3_iff g).mpr hg
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    refine Finset.dvd_sum (fun a _ => ?_)
    rw [Finsupp.sum]
    refine Finset.dvd_sum (fun b _ => ?_)
    split_ifs
    · have h9 : (3 : ℤ) * 3 ∣ f.coeff a * g.coeff b := mul_dvd_mul (hf3 a) (hg3 b)
      simpa using h9
    · exact dvd_zero 9
  have hdiv9_mul_left : ∀ f g : R, (∀ x, (9 : ℤ) ∣ f.coeff x) →
      ∀ x : ZMod v, (9 : ℤ) ∣ (f * g).coeff x := by
    intro f g hf x
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    refine Finset.dvd_sum (fun a _ => ?_)
    rw [Finsupp.sum]
    refine Finset.dvd_sum (fun b _ => ?_)
    split_ifs
    · exact dvd_mul_of_dvd_left (hf a) _
    · exact dvd_zero 9
  have hdiv9_smul : ∀ (m : ℤ) (f : R), (3 : ℤ) ∣ m → π f = 0 →
      ∀ x : ZMod v, (9 : ℤ) ∣ (m • f).coeff x := by
    intro m f hm hf x
    have hf3 := (hdiv3_iff f).mpr hf x
    have h9 : (3 : ℤ) * 3 ∣ m * f.coeff x := mul_dvd_mul hm hf3
    rw [hcoeff_smul]
    simpa using h9
  have hq9_cancel : ∀ a : R, (∀ x : ZMod v, (9 : ℤ) ∣ ((q : ℤ) • a).coeff x) → π a = 0 := by
    intro a ha9
    apply (hdiv3_iff a).mp
    intro x
    have hx9 := ha9 x
    rw [hcoeff_smul] at hx9
    obtain ⟨k, hk⟩ := hq3
    have hk3 : ¬ (3 : ℤ) ∣ (k : ℤ) := by
      intro h3k
      obtain ⟨m, hm⟩ := h3k
      apply hq9
      have hkm : k = 3 * m.toNat := by omega
      exact ⟨m.toNat, by omega⟩
    have h3_dvd : (3 : ℤ) ∣ (k : ℤ) * a.coeff x := by
      have h9' : (3 : ℤ) * 3 ∣ (3 : ℤ) * ((k : ℤ) * a.coeff x) := by
        have : (q : ℤ) * a.coeff x = 3 * ((k : ℤ) * a.coeff x) := by push_cast [hk]; ring
        simpa [← this] using hx9
      exact (mul_dvd_mul_iff_left (by decide : (3 : ℤ) ≠ 0)).mp h9'
    exact ((Int.prime_three.dvd_mul).mp h3_dvd).resolve_left hk3
  -- Define `D, Dneg, T` in `R`.
  let D : R := ∑ b ∈ B₀, AddMonoidAlgebra.single b (1 : ℤ)
  let Dneg : R := ∑ b ∈ B₀, AddMonoidAlgebra.single (-b) (1 : ℤ)
  let T : R := ∑ x : ZMod v, AddMonoidAlgebra.single x (1 : ℤ)
  have hT_coeff : ∀ x : ZMod v, T.coeff x = 1 := by
    intro x
    dsimp only [T]
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  -- Exact PDS identity `D * Dneg = (q : R) + T`.
  have hDDneg : D * Dneg = (q : ℤ) • (1 : R) + T := by
    apply AddMonoidAlgebra.coeff_injective
    ext x
    rw [addMonoidAlgebra_int_sum_single_mul_apply, hcoeff_add, hcoeff_smul, hT_coeff]
    by_cases hx : x = 0
    · subst hx
      have hfilt : ((B₀ ×ˢ B₀).filter (fun xy => xy.1 + -xy.2 = 0)).card = B₀.card := by
        refine Finset.card_bij (fun xy _ => xy.1) ?_ ?_ ?_
        · intro xy hxy; exact (mem_product.mp (mem_filter.mp hxy).1).1
        · intro xy₁ h₁ xy₂ h₂ heq
          have h1' : xy₁.1 = xy₁.2 := by have := (mem_filter.mp h₁).2; linear_combination this
          have h2' : xy₂.1 = xy₂.2 := by have := (mem_filter.mp h₂).2; linear_combination this
          exact Prod.ext heq (by rw [← h1', ← h2', heq])
        · intro b hb
          exact ⟨(b, b), mem_filter.mpr ⟨mem_product.mpr ⟨hb, hb⟩, by ring⟩, rfl⟩
      rw [hfilt, hB₀card,
        show (1 : R) = AddMonoidAlgebra.single 0 1 from AddMonoidAlgebra.one_def,
        AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      push_cast; ring
    · obtain ⟨⟨a, b⟩, ⟨ha, hb, _, hdiff⟩, huniq⟩ := hB₀ x hx
      have hfilt : (B₀ ×ˢ B₀).filter (fun xy => xy.1 + -xy.2 = x) = {(a, b)} := by
        ext ⟨u, w⟩
        simp only [mem_filter, mem_product, mem_singleton]
        constructor
        · rintro ⟨⟨hu, hw⟩, hsub⟩
          have hsub' : u - w = x := by linear_combination hsub
          have hne : u ≠ w := fun h => hx (by rw [← hsub', h, sub_self])
          exact huniq (u, w) ⟨hu, hw, hne, hsub'⟩
        · intro h
          rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          exact ⟨⟨ha, hb⟩, by linear_combination hdiff⟩
      rw [hfilt, card_singleton,
        show (1 : R) = AddMonoidAlgebra.single 0 1 from AddMonoidAlgebra.one_def,
        AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hx]
      simp
  have hDT : D * T = ((q + 1 : ℕ) : ℤ) • T := by
    apply AddMonoidAlgebra.coeff_injective
    ext x
    rw [addMonoidAlgebra_int_sum_single_mul_apply, hcoeff_smul, hT_coeff]
    have hfilt : ((B₀ ×ˢ (Finset.univ : Finset (ZMod v))).filter
        (fun xy => xy.1 + xy.2 = x)).card = B₀.card := by
      refine Finset.card_bij (fun xy _ => xy.1) ?_ ?_ ?_
      · intro xy hxy; exact (mem_product.mp (mem_filter.mp hxy).1).1
      · intro xy₁ h₁ xy₂ h₂ heq
        have h1' := (mem_filter.mp h₁).2
        have h2' := (mem_filter.mp h₂).2
        exact Prod.ext heq (by linear_combination h1' - h2' - heq)
      · intro b hb
        exact ⟨(b, x - b), mem_filter.mpr ⟨mem_product.mpr ⟨hb, mem_univ _⟩, by ring⟩, rfl⟩
    rw [hfilt, hB₀card]
    simp
  have hDnegT : Dneg * T = ((q + 1 : ℕ) : ℤ) • T := by
    apply AddMonoidAlgebra.coeff_injective
    ext x
    rw [addMonoidAlgebra_int_sum_single_mul_apply, hcoeff_smul, hT_coeff]
    have hfilt : ((B₀ ×ˢ (Finset.univ : Finset (ZMod v))).filter
        (fun xy => -xy.1 + xy.2 = x)).card = B₀.card := by
      refine Finset.card_bij (fun xy _ => xy.1) ?_ ?_ ?_
      · intro xy hxy; exact (mem_product.mp (mem_filter.mp hxy).1).1
      · intro xy₁ h₁ xy₂ h₂ heq
        have h1' := (mem_filter.mp h₁).2
        have h2' := (mem_filter.mp h₂).2
        exact Prod.ext heq (by linear_combination h1' - h2' + heq)
      · intro b hb
        exact ⟨(b, x + b), mem_filter.mpr ⟨mem_product.mpr ⟨hb, mem_univ _⟩, by ring⟩, rfl⟩
    rw [hfilt, hB₀card]
    simp
  have hTT : T * T = (v : ℤ) • T := by
    apply AddMonoidAlgebra.coeff_injective
    ext x
    rw [addMonoidAlgebra_int_sum_single_mul_apply, hcoeff_smul, hT_coeff]
    have hfilt : (((Finset.univ : Finset (ZMod v)) ×ˢ (Finset.univ : Finset (ZMod v))).filter
        (fun xy => xy.1 + xy.2 = x)).card = v := by
      trans (Finset.univ : Finset (ZMod v)).card
      · refine Finset.card_bij (fun xy _ => xy.1) ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro xy₁ h₁ xy₂ h₂ heq
          have h1' := (mem_filter.mp h₁).2
          have h2' := (mem_filter.mp h₂).2
          exact Prod.ext heq (by linear_combination h1' - h2' - heq)
        · intro a _
          exact ⟨(a, x - a), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, by ring⟩, rfl⟩
      · exact ZMod.card v
    rw [hfilt]
    simp
  -- Establish `π (D ^ 3) = π D`, `π (Dneg ^ 3) = π Dneg`, `π (T ^ 2) = π T`, etc.
  have hchar3 : CharP R₃ 3 := by
    refine charP_of_injective_ringHom
      (f := AddMonoidAlgebra.singleZeroRingHom (R := ZMod 3) (M := ZMod v)) ?_ 3
    intro a b hab
    have h0 := congrArg (fun f : R₃ => f.coeff 0) hab
    simpa [AddMonoidAlgebra.singleZeroRingHom, AddMonoidAlgebra.coeff_single] using h0
  have : ExpChar R₃ 3 := .prime Nat.prime_three
  have hcop3v : Nat.Coprime 3 v := coprime_sq_add_add_one_of_prime_dvd Nat.prime_three hq3
  have h3inj : Function.Injective (fun x : ZMod v => (3 : ZMod v) * x) :=
    mul_left_injective_zmod hcop3v
  have hB₀_img3 : B₀.image (fun x => (3 : ZMod v) * x) = B₀ := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact h3fix x hx
    · rw [Finset.card_image_of_injective _ h3inj]
  have hπD3 : π D ^ 3 = π D := by
    have hπD : π D = ∑ b ∈ B₀, AddMonoidAlgebra.single b (1 : ZMod 3) := by
      simp [D, map_sum, hπ_single]
    rw [hπD, sum_pow_char]
    calc ∑ b ∈ B₀, AddMonoidAlgebra.single b (1 : ZMod 3) ^ 3
        = ∑ b ∈ B₀, AddMonoidAlgebra.single ((3 : ZMod v) * b) (1 : ZMod 3) := by
            refine Finset.sum_congr rfl (fun b _ => ?_)
            rw [AddMonoidAlgebra.single_pow, nsmul_eq_mul, one_pow, Nat.cast_ofNat]
      _ = ∑ y ∈ B₀.image (fun b => (3 : ZMod v) * b), AddMonoidAlgebra.single y (1 : ZMod 3) := by
            rw [Finset.sum_image (fun a _ b _ h => h3inj h)]
      _ = ∑ b ∈ B₀, AddMonoidAlgebra.single b (1 : ZMod 3) := by rw [hB₀_img3]
  have hπDneg3 : π Dneg ^ 3 = π Dneg := by
    have hπDn : π Dneg = ∑ b ∈ B₀, AddMonoidAlgebra.single (-b) (1 : ZMod 3) := by
      simp [Dneg, map_sum, hπ_single]
    rw [hπDn, sum_pow_char]
    calc ∑ b ∈ B₀, AddMonoidAlgebra.single (-b) (1 : ZMod 3) ^ 3
        = ∑ b ∈ B₀, AddMonoidAlgebra.single (-((3 : ZMod v) * b)) (1 : ZMod 3) := by
            refine Finset.sum_congr rfl (fun b _ => ?_)
            rw [AddMonoidAlgebra.single_pow, nsmul_eq_mul, one_pow, mul_neg, Nat.cast_ofNat]
      _ = ∑ y ∈ B₀.image (fun b => (3 : ZMod v) * b), AddMonoidAlgebra.single (-y) (1 : ZMod 3) := by
            rw [Finset.sum_image (fun a _ b _ h => h3inj h)]
      _ = ∑ b ∈ B₀, AddMonoidAlgebra.single (-b) (1 : ZMod 3) := by rw [hB₀_img3]
  have h3_dvd_vsub1 : (3 : ℤ) ∣ (v : ℤ) - 1 := by
    obtain ⟨k, hk⟩ := hq3
    refine ⟨3 * k ^ 2 + k, ?_⟩
    dsimp [v]; push_cast [hk]; ring
  have hπT2 : π T * π T = π T := by
    have h : T * T - T = ((v : ℤ) - 1) • T := by rw [hTT, sub_smul, one_smul]
    have h0 : π (T * T - T) = 0 := by
      apply (hdiv3_iff _).mp
      intro x
      rw [h, hcoeff_smul, hT_coeff, mul_one]
      exact h3_dvd_vsub1
    rw [map_sub, map_mul] at h0
    exact sub_eq_zero.mp h0
  have hπDDneg : π D * π Dneg = π T := by
    have h : D * Dneg - T = (q : ℤ) • (1 : R) := by rw [hDDneg, add_sub_cancel_right]
    have h0 : π (D * Dneg - T) = 0 := by
      apply (hdiv3_iff _).mp
      intro x
      rw [h, hcoeff_smul]
      exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hq3) _
    rw [map_sub, map_mul] at h0
    exact sub_eq_zero.mp h0
  have hπDT : π D * π T = π T := by
    have h : D * T - T = (q : ℤ) • T := by
      rw [hDT, Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_sub_cancel_right]
    have h0 : π (D * T - T) = 0 := by
      apply (hdiv3_iff _).mp
      intro x
      rw [h, hcoeff_smul, hT_coeff, mul_one]
      exact Int.natCast_dvd_natCast.mpr hq3
    rw [map_sub, map_mul] at h0
    exact sub_eq_zero.mp h0
  have hπDnegT : π Dneg * π T = π T := by
    have h : Dneg * T - T = (q : ℤ) • T := by
      rw [hDnegT, Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_sub_cancel_right]
    have h0 : π (Dneg * T - T) = 0 := by
      apply (hdiv3_iff _).mp
      intro x
      rw [h, hcoeff_smul, hT_coeff, mul_one]
      exact Int.natCast_dvd_natCast.mpr hq3
    rw [map_sub, map_mul] at h0
    exact sub_eq_zero.mp h0
  have hwilbrink_R₃ : π (D ^ 2 + Dneg ^ 2 - 1 - T) = 0 :=
    wilbrink_three_abstract_ring π (fun f => ∀ x : ZMod v, (9 : ℤ) ∣ f.coeff x) q v
      (fun a b ha hb x => by rw [hcoeff_sub]; exact dvd_sub (ha x) (hb x))
      hdiv9_mul hdiv9_mul_left hdiv9_smul hq9_cancel h3_dvd_vsub1
      D Dneg T hDDneg hTT hπD3 hπDneg3 hπT2 hπDDneg hπDT hπDnegT
  -- Read off coefficientwise: for every `x ≠ 0`, `3 ∣ r(x) + r(-x) - 1`.
  let r : ZMod v → ℕ := fun x => ((B₀ ×ˢ B₀).filter (fun xy => xy.1 + xy.2 = x)).card
  have hD2_coeff : ∀ x : ZMod v, (D ^ 2).coeff x = (r x : ℤ) := by
    intro x
    rw [sq, addMonoidAlgebra_int_sum_single_mul_apply]
  have hDneg2_coeff : ∀ x : ZMod v, (Dneg ^ 2).coeff x = (r (-x) : ℤ) := by
    intro x
    rw [sq, addMonoidAlgebra_int_sum_single_mul_apply]
    congr 1
    refine Finset.card_bij (fun xy _ => xy) ?_ ?_ ?_
    · intro xy hxy
      obtain ⟨hmem, heq⟩ := mem_filter.mp hxy
      exact mem_filter.mpr ⟨hmem, by linear_combination -heq⟩
    · intro _ _ _ _ h; exact h
    · intro xy hxy
      obtain ⟨hmem, heq⟩ := mem_filter.mp hxy
      exact ⟨xy, mem_filter.mpr ⟨hmem, by linear_combination -heq⟩, rfl⟩
  have hwilbrink_coeff : ∀ x : ZMod v, x ≠ 0 → (3 : ℤ) ∣ (r x : ℤ) + (r (-x) : ℤ) - 1 := by
    intro x hx
    have h3 := (hdiv3_iff _).mpr hwilbrink_R₃ x
    rw [hcoeff_sub, hcoeff_sub, hcoeff_add, hD2_coeff, hDneg2_coeff, hT_coeff] at h3
    have h1x : ((1 : R).coeff x) = 0 := by
      rw [show (1 : R) = AddMonoidAlgebra.single 0 1 from AddMonoidAlgebra.one_def,
        AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hx]
    rw [h1x, sub_zero] at h3
    exact h3
  -- Sidon property implies `r x ∈ {0, 1, 2}` for all `x`, with `r x = 1 ↔ x ∈ B₀.image (2 * ·)`.
  have h2inj : Function.Injective (fun x : ZMod v => (2 : ZMod v) * x) :=
    mul_left_injective_zmod hv_odd.coprime_two_left
  have hr_dichotomy : ∀ x : ZMod v,
      (x ∈ B₀.image (fun b => (2 : ZMod v) * b) → r x = 1) ∧
      (x ∉ B₀.image (fun b => (2 : ZMod v) * b) → r x = 0 ∨ r x = 2) := by
    intro x
    constructor
    · intro hx2
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hx2
      have hfilt : (B₀ ×ˢ B₀).filter (fun xy => xy.1 + xy.2 = 2 * b) = {(b, b)} := by
        ext ⟨u, w⟩
        simp only [mem_filter, mem_product, mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hu, hw⟩, hsum⟩
          by_cases hub : u = b
          · exact ⟨hub, by linear_combination hsum - hub⟩
          · exfalso
            have hdiff : u - b = b - w := by linear_combination hsum
            exact isZModPDS_no_collision hB₀ hu hb hb hw hdiff (sub_ne_zero.mpr hub) hub
        · rintro ⟨rfl, rfl⟩
          exact ⟨⟨hb, hb⟩, by ring⟩
      change ((B₀ ×ˢ B₀).filter _).card = 1
      rw [hfilt, card_singleton]
    · intro hx2
      by_cases hemp : ((B₀ ×ˢ B₀).filter (fun xy => xy.1 + xy.2 = x)).Nonempty
      · right
        obtain ⟨⟨a, b⟩, hab_mem⟩ := hemp
        have haB : a ∈ B₀ := (mem_product.mp (mem_filter.mp hab_mem).1).1
        have hbB : b ∈ B₀ := (mem_product.mp (mem_filter.mp hab_mem).1).2
        have hab_sum : a + b = x := (mem_filter.mp hab_mem).2
        have hab_ne : a ≠ b := by
          intro heq
          apply hx2
          refine mem_image.mpr ⟨a, haB, ?_⟩
          linear_combination hab_sum + heq
        have hfilt : (B₀ ×ˢ B₀).filter (fun xy => xy.1 + xy.2 = x) = {(a, b), (b, a)} := by
          ext ⟨u, w⟩
          simp only [mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hu, hw⟩, hsum⟩
            by_cases hua : u = a
            · left; exact ⟨hua, by linear_combination hsum - hab_sum - hua⟩
            · by_cases hub : u = b
              · right; exact ⟨hub, by linear_combination hsum - hab_sum - hub⟩
              · exfalso
                have hdiff : u - a = b - w := by linear_combination hsum - hab_sum
                exact isZModPDS_no_collision hB₀ hu haB hbB hw hdiff (sub_ne_zero.mpr hua) hub
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨haB, hbB⟩, hab_sum⟩
            · exact ⟨⟨hbB, haB⟩, by linear_combination hab_sum⟩
        change ((B₀ ×ˢ B₀).filter _).card = 2
        rw [hfilt, Finset.card_pair (fun h => hab_ne (congrArg Prod.fst h))]
      · left
        exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hemp)
  -- Partition `U := univ.erase 0` into `S₀, S₁, S₂` by `r x = 0, 1, 2`.
  let U : Finset (ZMod v) := Finset.univ.erase 0
  let S₀ : Finset (ZMod v) := U.filter (fun x => r x = 0)
  let S₁ : Finset (ZMod v) := U.filter (fun x => r x = 1)
  let S₂ : Finset (ZMod v) := U.filter (fun x => r x = 2)
  have hU_card : U.card = q ^ 2 + q := by
    have h1 : U.card = v - 1 := by
      rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, ZMod.card]
    omega
  have hS₁_card : S₁.card = q := by
    have h0_img : (0 : ZMod v) ∈ B₀.image (fun b => (2 : ZMod v) * b) :=
      mem_image.mpr ⟨0, h0_mem, mul_zero _⟩
    have hS1_eq : S₁ = (B₀.image (fun b => (2 : ZMod v) * b)).erase 0 := by
      ext x
      simp only [S₁, U, mem_filter, mem_erase, mem_univ, and_true]
      constructor
      · rintro ⟨hx0, hr1⟩
        refine ⟨hx0, ?_⟩
        by_contra hnot
        rcases (hr_dichotomy x).2 hnot with h0 | h2 <;> omega
      · rintro ⟨hx0, hximg⟩
        exact ⟨hx0, (hr_dichotomy x).1 hximg⟩
    rw [hS1_eq, Finset.card_erase_of_mem h0_img, Finset.card_image_of_injective _ h2inj, hB₀card]
    omega
  have hS₀_le : S₀.card ≤ S₁.card := by
    refine Finset.card_le_card_of_injOn (fun x => -x) ?_ ?_
    · intro x hx
      have hxU := (mem_filter.mp hx).1
      have hx0 : x ≠ 0 := (mem_erase.mp hxU).1
      have hrx0 : r x = 0 := (mem_filter.mp hx).2
      have hdiv := hwilbrink_coeff x hx0
      rw [hrx0] at hdiv
      have hrnx_le2 : r (-x) ≤ 2 := by
        by_cases h2 : -x ∈ B₀.image (fun b => (2 : ZMod v) * b)
        · have := (hr_dichotomy (-x)).1 h2; omega
        · rcases (hr_dichotomy (-x)).2 h2 with h | h <;> omega
      have hrnx1 : r (-x) = 1 := by omega
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨neg_ne_zero.mpr hx0, mem_univ _⟩, hrnx1⟩
    · intro x _ y _ h; exact neg_inj.mp h
  have h2S₂ : 2 * S₂.card = q * (q + 1) := by
    have hsum_r : ∑ x : ZMod v, r x = (q + 1) ^ 2 := by
      have := Finset.card_eq_sum_card_fiberwise
        (f := fun xy : ZMod v × ZMod v => xy.1 + xy.2) (s := B₀ ×ˢ B₀) (t := Finset.univ)
        (fun _ _ => mem_univ _)
      rw [Finset.card_product, hB₀card, ← sq] at this
      exact this.symm
    have hr0 : r 0 = 1 := (hr_dichotomy 0).1 (mem_image.mpr ⟨0, h0_mem, mul_zero _⟩)
    have hsplit_all : ∑ x : ZMod v, r x = r 0 + ∑ x ∈ U, r x := by
      rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod v))]
    have hU_sum : ∑ x ∈ U, r x = S₁.card + 2 * S₂.card := by
      have hpart : U = S₀ ∪ (S₁ ∪ S₂) := by
        ext x
        simp only [S₀, S₁, S₂, mem_union, mem_filter]
        constructor
        · intro hxU
          by_cases h2 : x ∈ B₀.image (fun b => (2 : ZMod v) * b)
          · right; left; exact ⟨hxU, (hr_dichotomy x).1 h2⟩
          · rcases (hr_dichotomy x).2 h2 with h0 | h2'
            · left; exact ⟨hxU, h0⟩
            · right; right; exact ⟨hxU, h2'⟩
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      have hd0 : Disjoint S₀ (S₁ ∪ S₂) := by
        rw [Finset.disjoint_left]
        intro x h0 h12
        have := (mem_filter.mp h0).2
        rcases mem_union.mp h12 with h1 | h2 <;>
          have := (mem_filter.mp (by assumption)).2 <;> omega
      have hd12 : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        have := (mem_filter.mp h1).2
        have := (mem_filter.mp h2).2
        omega
      rw [hpart, Finset.sum_union hd0, Finset.sum_union hd12]
      have hs0 : ∑ x ∈ S₀, r x = 0 := Finset.sum_eq_zero (fun x hx => (mem_filter.mp hx).2)
      have hs1 : ∑ x ∈ S₁, r x = S₁.card := by
        calc ∑ x ∈ S₁, r x = ∑ _x ∈ S₁, 1 := Finset.sum_congr rfl (fun x hx => (mem_filter.mp hx).2)
          _ = S₁.card := by simp
      have hs2 : ∑ x ∈ S₂, r x = 2 * S₂.card := by
        calc ∑ x ∈ S₂, r x = ∑ _x ∈ S₂, 2 := Finset.sum_congr rfl (fun x hx => (mem_filter.mp hx).2)
          _ = 2 * S₂.card := by simp [mul_comm]
      rw [hs0, hs1, hs2, zero_add]
    have hq_sq : (q + 1) ^ 2 = 1 + q + q * (q + 1) := by ring
    omega
  have hU_part_card : U.card = S₀.card + S₁.card + S₂.card := by
    have hpart : U = S₀ ∪ (S₁ ∪ S₂) := by
      ext x
      simp only [S₀, S₁, S₂, mem_union, mem_filter]
      constructor
      · intro hxU
        by_cases h2 : x ∈ B₀.image (fun b => (2 : ZMod v) * b)
        · right; left; exact ⟨hxU, (hr_dichotomy x).1 h2⟩
        · rcases (hr_dichotomy x).2 h2 with h0 | h2'
          · left; exact ⟨hxU, h0⟩
          · right; right; exact ⟨hxU, h2'⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hd0 : Disjoint S₀ (S₁ ∪ S₂) := by
      rw [Finset.disjoint_left]
      intro x h0 h12
      have := (mem_filter.mp h0).2
      rcases mem_union.mp h12 with h1 | h2 <;>
        have := (mem_filter.mp (by assumption)).2 <;> omega
    have hd12 : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      have := (mem_filter.mp h1).2
      have := (mem_filter.mp h2).2
      omega
    rw [hpart, Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hd12, add_assoc]
  have hq_le3 : q ≤ 3 := by
    have h2U : 2 * (q ^ 2 + q) ≤ 2 * (q + q) + q * (q + 1) := by omega
    have h1 : 2 * (q ^ 2 + q) = 2 * q ^ 2 + 2 * q := by ring
    have h2 : q * (q + 1) = q ^ 2 + q := by ring
    have hq2 : q ^ 2 ≤ 3 * q := by omega
    have hmul : q * q ≤ 3 * q := by simpa [sq] using hq2
    exact Nat.le_of_mul_le_mul_right hmul hq
  obtain ⟨k, hk⟩ := hq3
  omega

/-- Unconditional `3 ∥ q` exclusion for `{0, 1, 4, 11}`: for every `q > 0` with `3 ∣ q` and
`¬ 9 ∣ q`, no planar cyclic PDS of order `q` contains `{0, 1, 4, 11}` (via Wilbrink's theorem for
`p = 3` reducing to `q = 3`, where `{0, 1, 4, 11}` already has a Sidon collision mod `13`). -/
@[category research solved, AMS 5 11]
theorem not_embeds_0_1_4_11_of_three_exactly_dvd (q : ℕ) (hq : 0 < q)
    (hq3 : 3 ∣ q) (hq9 : ¬ 9 ∣ q) (D : Set ℕ)
    (hsub : (({0, 1, 4, 11} : Finset ℕ) : Set ℕ) ⊆ D) :
    ¬ IsPerfectDifferenceSet D (q ^ 2 + q + 1) := by
  intro hD
  obtain ⟨B, hBD, hB⟩ := Scratch329.pds_to_zmodPDS hD
  have hcard : B.card = q + 1 :=
    zmodPDS_card_eq_succ hB (Finset.card_pos.mpr ⟨_, hBD 0 (hsub (by decide))⟩)
  have hq_eq3 : q = 3 := zmodPDS_wilbrink_three hq hq3 hq9 hB hcard
  subst hq_eq3
  have h1 : (1 : ZMod 13) ∈ B := hBD 1 (hsub (by decide))
  have h4 : (4 : ZMod 13) ∈ B := hBD 4 (hsub (by decide))
  have h11 : (11 : ZMod 13) ∈ B := hBD 11 (hsub (by decide))
  exact isZModPDS_no_collision hB h4 h1 h1 h11 (by decide) (by decide) (by decide)

/-- Structural rigidity of Baer's odd-order oval for size-4 Sidon sets:
if a 4-element Sidon set `A ⊆ ℤ` contains three distinct elements `u₁, u₂, u₃` whose polarity
images `2 * uᵢ - t` also lie in `A` for some `t : ℤ` (three collinear absolute points, the
exact obstruction used by Alexeev–Mixon for `{1, 2, 4, 8}`), then `A` must be an affine image
of `{1, 2, 4, 8}`: `∃ x : ℤ, x ≠ 0 ∧ A = {t + x, t + 2 * x, t + 4 * x, t + 8 * x}`. -/
@[category research solved, AMS 5 11]
theorem baer_oval_size4_rigidity (A : Finset ℤ) (hcard : A.card = 4)
    (hsidon : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a - b = c - d → a = b ∨ (a = c ∧ b = d))
    (t u₁ u₂ u₃ : ℤ) (hu₁ : u₁ ∈ A) (hu₂ : u₂ ∈ A) (hu₃ : u₃ ∈ A)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (hw₁ : 2 * u₁ - t ∈ A) (hw₂ : 2 * u₂ - t ∈ A) (hw₃ : 2 * u₃ - t ∈ A) :
    ∃ x : ℤ, x ≠ 0 ∧ A = {t + x, t + 2 * x, t + 4 * x, t + 8 * x} := by
  -- First, none of `u₁, u₂, u₃` can equal `t` (otherwise `t, uⱼ, 2*uⱼ - t` form a 3-AP in `A`).
  have hne_t : ∀ u v : ℤ, u ∈ A → v ∈ A → u ≠ v → 2 * v - t ∈ A → u ≠ t := by
    intro u v hu hv huv hwv hut
    subst hut
    have hdiff : (2 * v - u) - v = v - u := by ring
    rcases hsidon (2 * v - u) hwv v hv v hv u hu hdiff with h | ⟨_, h⟩
    · exact huv (by omega)
    · exact huv h.symm
  have ht1 : u₁ ≠ t := hne_t u₁ u₂ hu₁ hu₂ h12 hw₂
  have ht2 : u₂ ≠ t := hne_t u₂ u₁ hu₂ hu₁ h12.symm hw₁
  have ht3 : u₃ ≠ t := hne_t u₃ u₁ hu₃ hu₁ h13.symm hw₁
  -- Express `A = {u₁, u₂, u₃, z}` for the unique fourth element `z ∈ A \ {u₁, u₂, u₃}`.
  let U : Finset ℤ := {u₁, u₂, u₃}
  have hU_sub : U ⊆ A := by
    intro y hy
    simp only [U, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  have hU_card : U.card = 3 := by
    dsimp [U]
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have hsdiff_card : (A \ U).card = 1 := by
    rw [Finset.card_sdiff_of_subset hU_sub, hcard, hU_card]
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hsdiff_card
  have hA_eq : A = {u₁, u₂, u₃, z} := by
    have hunion : (A \ U) ∪ U = A := Finset.sdiff_union_of_subset hU_sub
    rw [hz_eq] at hunion
    ext y
    rw [← hunion]
    simp only [U, mem_union, mem_insert, mem_singleton]
    tauto
  have hmem_iff : ∀ y : ℤ, y ∈ A ↔ y = u₁ ∨ y = u₂ ∨ y = u₃ ∨ y = z := by
    intro y; rw [hA_eq]; simp
  have hw1_cases := (hmem_iff _).mp hw₁
  have hw2_cases := (hmem_iff _).mp hw₂
  have hw3_cases := (hmem_iff _).mp hw₃
  have hchain : ∀ a b c : ℤ, a ≠ t → 2 * a - t = b → 2 * b - t = c → 2 * c - t = z →
      (∀ y : ℤ, y ∈ A ↔ y = a ∨ y = b ∨ y = c ∨ y = z) →
      ∃ x : ℤ, x ≠ 0 ∧ A = {t + x, t + 2 * x, t + 4 * x, t + 8 * x} := by
    intro a b c hat hab hbc hcz hmem
    refine ⟨a - t, sub_ne_zero.mpr hat, ?_⟩
    ext y
    rw [hmem]
    simp only [mem_insert, mem_singleton]
    omega
  clear hcard hsidon hu₁ hu₂ hu₃ hw₁ hw₂ hw₃ hne_t U hU_sub hU_card hsdiff_card hz_eq hA_eq
  -- Every cycle/collision among `wᵢ = 2 * uᵢ - t` is impossible by linear arithmetic,
  -- leaving only the 6 permutations of a length-3 doubling chain `uₐ → u_b → u_c → z`.
  rcases hw1_cases with h1 | h1 | h1 | h1 <;>
  rcases hw2_cases with h2 | h2 | h2 | h2 <;>
  rcases hw3_cases with h3 | h3 | h3 | h3
  all_goals try omega
  -- Exact order of the 6 surviving chains:
  -- 1. (u₂, u₃, z): u₁ → u₂ → u₃ → z
  · exact hchain u₁ u₂ u₃ ht1 h1 h2 h3 hmem_iff
  -- 2. (u₂, z, u₁): u₃ → u₁ → u₂ → z
  · exact hchain u₃ u₁ u₂ ht3 h3 h1 h2 (fun y => by rw [hmem_iff]; tauto)
  -- 3. (u₃, u₁, z): u₂ → u₁ → u₃ → z
  · exact hchain u₂ u₁ u₃ ht2 h2 h1 h3 (fun y => by rw [hmem_iff]; tauto)
  -- 4. (u₃, z, u₂): u₁ → u₃ → u₂ → z
  · exact hchain u₁ u₃ u₂ ht1 h1 h3 h2 (fun y => by rw [hmem_iff]; tauto)
  -- 5. (z, u₁, u₂): u₃ → u₂ → u₁ → z
  · exact hchain u₃ u₂ u₁ ht3 h3 h2 h1 (fun y => by rw [hmem_iff]; tauto)
  -- 6. (z, u₃, u₁): u₂ → u₃ → u₁ → z
  · exact hchain u₂ u₃ u₁ ht2 h2 h3 h1 (fun y => by rw [hmem_iff]; tauto)

end Round4UnconditionalTheorems

end SidonSize4
