/-
Copyright 2025 The Formal Conjectures Authors.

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

public import FormalConjectures.ErdosProblems.«329»
public import FormalConjecturesUtil

/-!
# Scratchpad for Erdős Problem 329 (`converse_implication`)

We formally establish the exact reduction of
`Erdos329.erdos_329.variants.converse_implication` by proving (following
Alexeev & Mixon 2025, Theorem 9) that the finite Sidon set `{1, 2, 4, 8, 13}`
does not embed into any finite perfect difference set modulo `n > 0`.
-/

@[expose] public section

namespace Scratch329

open Erdos329 Finset

/-- The finite set `{1, 2, 4, 8, 13}` (first five terms of the Mian–Chowla sequence) is Sidon. -/
@[category API, AMS 5 11]
lemma isSidon_1_2_4_8_13 : IsSidon (({1, 2, 4, 8, 13} : Finset ℕ) : Set ℕ) := by
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hi₁ hj₁ hi₂ hj₂
  omega

/-- A finite set admitting a fixed-point-free involution has even cardinality. -/
@[category API, AMS 5 11]
lemma even_card_of_fpf_involutive {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → α) (hmem : ∀ x ∈ S, f x ∈ S) (hinv : ∀ x ∈ S, f (f x) = x)
    (hfpf : ∀ x ∈ S, f x ≠ x) : Even S.card := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ m ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨0, by simp [← hn]⟩
    · have hfx : f x ∈ S := hmem x hx
      have hne : f x ≠ x := hfpf x hx
      set S' := (S.erase x).erase (f x)
      have hfx' : f x ∈ S.erase x := mem_erase.mpr ⟨hne, hfx⟩
      have hcard : S'.card + 2 = S.card := by
        have h1 : S'.card + 1 = (S.erase x).card := card_erase_add_one hfx'
        have h2 : (S.erase x).card + 1 = S.card := card_erase_add_one hx
        omega
      have hmem' : ∀ y ∈ S', f y ∈ S' := by
        intro y hy
        have hy1 : y ≠ f x := (mem_erase.mp hy).1
        have hy2 : y ≠ x := (mem_erase.mp (mem_erase.mp hy).2).1
        have hyS : y ∈ S := (mem_erase.mp (mem_erase.mp hy).2).2
        refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hmem y hyS⟩⟩
        · intro h; exact hy2 (by rw [← hinv y hyS, h, hinv x hx])
        · intro h; exact hy1 (by rw [← hinv y hyS, h])
      have hsub : S' ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
      have heven' : Even S'.card :=
        ih S'.card (by omega) S' hmem' (fun y hy => hinv y (hsub hy))
          (fun y hy => hfpf y (hsub hy)) rfl
      rcases heven' with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩

/-- Pigeonhole helper: if `f a ≥ 1` on `S` and `∑ a ∈ S, f a ≤ S.card`, then `f a = 1` on `S`. -/
@[category API, AMS 5 11]
lemma eq_one_of_sum_le_card {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℕ)
    (hge : ∀ a ∈ S, 1 ≤ f a) (hle : ∑ a ∈ S, f a ≤ S.card) :
    ∀ a ∈ S, f a = 1 := by
  intro a ha
  have hsplit : ∑ x ∈ S, f x = f a + ∑ x ∈ S.erase a, f x :=
    (Finset.add_sum_erase S f ha).symm
  have hrest : (S.erase a).card ≤ ∑ x ∈ S.erase a, f x := by
    calc (S.erase a).card = ∑ _x ∈ S.erase a, 1 := by simp
      _ ≤ ∑ x ∈ S.erase a, f x := Finset.sum_le_sum (fun x hx => hge x (mem_of_mem_erase hx))
  have hcard : (S.erase a).card + 1 = S.card := card_erase_add_one ha
  have hfa : 1 ≤ f a := hge a ha
  omega

/-- A finite subset `B` of `ZMod n` is a perfect difference set if every nonzero residue
is uniquely represented as `x - y` with distinct `x, y ∈ B`. -/
def IsZModPDS {n : ℕ} (B : Finset (ZMod n)) : Prop :=
  ∀ d : ZMod n, d ≠ 0 → ∃! p : ZMod n × ZMod n,
    p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 ≠ p.2 ∧ p.1 - p.2 = d

/-- Projecting a `Set ℕ` perfect difference set modulo `n > 0` yields a `Finset (ZMod n)`
perfect difference set containing the residues of all elements of `D`. -/
@[category API, AMS 5 11]
lemma pds_to_zmodPDS {D : Set ℕ} {n : ℕ} [NeZero n] (hD : IsPerfectDifferenceSet D n) :
    ∃ B : Finset (ZMod n), (∀ a ∈ D, (a : ZMod n) ∈ B) ∧ IsZModPDS B := by
  have hinj : Set.InjOn (fun a : ℕ => (a : ZMod n)) D := by
    intro a ha b hb hab
    by_contra hne
    have hmem : (a, b) ∈ D.offDiag := ⟨ha, hb, hne⟩
    have hnz : ((a : ZMod n) - (b : ZMod n)) ≠ 0 := hD.mapsTo hmem
    exact hnz (sub_eq_zero.mpr hab)
  have hfin_img : ((fun a : ℕ => (a : ZMod n)) '' D).Finite := Set.toFinite _
  have hfin : D.Finite := hfin_img.of_finite_image hinj
  refine ⟨hfin_img.toFinset, ?_, ?_⟩
  · intro a ha
    exact hfin_img.mem_toFinset.mpr ⟨a, ha, rfl⟩
  · intro d hd
    obtain ⟨⟨a, b⟩, ⟨ha, hb, hne⟩, hab⟩ := hD.surjOn hd
    refine ⟨((a : ZMod n), (b : ZMod n)), ?_, ?_⟩
    · refine ⟨hfin_img.mem_toFinset.mpr ⟨a, ha, rfl⟩,
              hfin_img.mem_toFinset.mpr ⟨b, hb, rfl⟩, ?_, hab⟩
      intro heq
      exact hne (hinj ha hb heq)
    · rintro ⟨x, y⟩ ⟨hx, hy, hxy, hd'⟩
      obtain ⟨a', ha', rfl⟩ := hfin_img.mem_toFinset.mp hx
      obtain ⟨b', hb', rfl⟩ := hfin_img.mem_toFinset.mp hy
      have hne' : a' ≠ b' := fun h => hxy (by rw [h])
      have heq_pair : (a', b') = (a, b) :=
        hD.injOn ⟨ha', hb', hne'⟩ ⟨ha, hb, hne⟩ (hd'.trans hab.symm)
      rcases Prod.mk.inj heq_pair with ⟨rfl, rfl⟩
      rfl

/-- Cardinality identity for a perfect difference set in `ZMod n`: `|B| * (|B| - 1) = n - 1`. -/
@[category API, AMS 5 11]
lemma zmodPDS_card {n : ℕ} [NeZero n] {B : Finset (ZMod n)} (hB : IsZModPDS B) :
    B.card * (B.card - 1) = n - 1 := by
  have hbij : B.offDiag.card = (Finset.univ.erase (0 : ZMod n)).card := by
    refine Finset.card_bij (fun p _ => p.1 - p.2) ?_ ?_ ?_
    · intro p hp
      rw [mem_offDiag] at hp
      exact mem_erase.mpr ⟨sub_ne_zero.mpr hp.2.2, mem_univ _⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [mem_offDiag] at hp₁ hp₂
      have hd : p₁.1 - p₁.2 ≠ 0 := sub_ne_zero.mpr hp₁.2.2
      obtain ⟨_, _, huniq⟩ := hB (p₁.1 - p₁.2) hd
      exact (huniq p₁ ⟨hp₁.1, hp₁.2.1, hp₁.2.2, rfl⟩).trans
        (huniq p₂ ⟨hp₂.1, hp₂.2.1, hp₂.2.2, heq.symm⟩).symm
    · intro d hd
      obtain ⟨p, hp, _⟩ := hB d (mem_erase.mp hd).1
      exact ⟨p, mem_offDiag.mpr ⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.2⟩
  have h1 : B.offDiag.card = B.card * (B.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_one]
  have h2 : (Finset.univ.erase (0 : ZMod n)).card = n - 1 := by
    rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, ZMod.card]
  omega

/-- Every two distinct points in `ZMod n` lie on a unique translate line `B + t`. -/
@[category API, AMS 5 11]
lemma zmodPDS_unique_line {n : ℕ} {B : Finset (ZMod n)} (hB : IsZModPDS B)
    {x y : ZMod n} (hxy : x ≠ y) :
    ∃! t : ZMod n, x - t ∈ B ∧ y - t ∈ B := by
  obtain ⟨⟨a, b⟩, ⟨ha, hb, hab, hdiff⟩, huniq⟩ := hB (x - y) (sub_ne_zero.mpr hxy)
  refine ⟨x - a, ⟨by simpa using ha, ?_⟩, ?_⟩
  · have : y - (x - a) = b := by
      calc y - (x - a) = a - (x - y) := by ring
        _ = a - (a - b) := by rw [hdiff]
        _ = b := by ring
    rw [this]; exact hb
  · intro t ⟨hxt, hyt⟩
    have hne : x - t ≠ y - t := fun h => hxy (by linear_combination h)
    have hpair : (x - t, y - t) = (a, b) :=
      huniq (x - t, y - t) ⟨hxt, hyt, hne, by ring⟩
    have hxta : x - t = a := (Prod.mk.inj hpair).1
    linear_combination -hxta

/-- Every two distinct translate lines `B + s` and `B + t` intersect in a unique point. -/
@[category API, AMS 5 11]
lemma zmodPDS_unique_inter {n : ℕ} {B : Finset (ZMod n)} (hB : IsZModPDS B)
    {s t : ZMod n} (hst : s ≠ t) :
    ∃! x : ZMod n, x - s ∈ B ∧ x - t ∈ B := by
  obtain ⟨⟨a, b⟩, ⟨ha, hb, hab, hdiff⟩, huniq⟩ := hB (t - s) (sub_ne_zero.mpr hst.symm)
  refine ⟨a + s, ⟨by simpa using ha, ?_⟩, ?_⟩
  · have : a + s - t = b := by
      calc a + s - t = a - (t - s) := by ring
        _ = a - (a - b) := by rw [hdiff]
        _ = b := by ring
    rw [this]; exact hb
  · intro x ⟨hxs, hxt⟩
    have hne : x - s ≠ x - t := fun h => hst (by linear_combination -h)
    have hpair : (x - s, x - t) = (a, b) :=
      huniq (x - s, x - t) ⟨hxs, hxt, hne, by ring⟩
    have hxsa : x - s = a := (Prod.mk.inj hpair).1
    linear_combination hxsa

/-- The set of absolute points (`2 * x ∈ B`) of the canonical polarity of a PDS `B`. -/
def absPts {n : ℕ} [NeZero n] (B : Finset (ZMod n)) : Finset (ZMod n) :=
  Finset.univ.filter (fun x : ZMod n => 2 * x ∈ B)

/-- The set of points on line `t` (`x - t ∈ B`). -/
def linePts {n : ℕ} [NeZero n] (B : Finset (ZMod n)) (t : ZMod n) : Finset (ZMod n) :=
  Finset.univ.filter (fun x : ZMod n => x - t ∈ B)

/-- The set of absolute points on line `t`. -/
def lineAbsPts {n : ℕ} [NeZero n] (B : Finset (ZMod n)) (t : ZMod n) : Finset (ZMod n) :=
  Finset.univ.filter (fun x : ZMod n => x - t ∈ B ∧ 2 * x ∈ B)

/-- The set of non-absolute points on line `t`. -/
def lineNonAbsPts {n : ℕ} [NeZero n] (B : Finset (ZMod n)) (t : ZMod n) : Finset (ZMod n) :=
  Finset.univ.filter (fun x : ZMod n => x - t ∈ B ∧ 2 * x ∉ B)

/-- The set of lines passing through point `p`. -/
def linesThrough {n : ℕ} [NeZero n] (B : Finset (ZMod n)) (p : ZMod n) : Finset (ZMod n) :=
  Finset.univ.filter (fun s : ZMod n => p - s ∈ B)

/-- Every translate line `B + t` has cardinality `B.card`. -/
@[category API, AMS 5 11]
lemma card_linePts {n : ℕ} [NeZero n] (B : Finset (ZMod n)) (t : ZMod n) :
    (linePts B t).card = B.card := by
  refine Finset.card_bij (fun x _ => x - t) ?_ ?_ ?_
  · intro x hx; exact (mem_filter.mp hx).2
  · intro x₁ _ x₂ _ h; linear_combination h
  · intro b hb
    exact ⟨b + t, mem_filter.mpr ⟨mem_univ _, by simpa using hb⟩, by ring⟩

/-- Every point `p` lies on exactly `B.card` translate lines. -/
@[category API, AMS 5 11]
lemma card_linesThrough {n : ℕ} [NeZero n] (B : Finset (ZMod n)) (p : ZMod n) :
    (linesThrough B p).card = B.card := by
  refine Finset.card_bij (fun s _ => p - s) ?_ ?_ ?_
  · intro s hs; exact (mem_filter.mp hs).2
  · intro s₁ _ s₂ _ h; linear_combination -h
  · intro b hb
    exact ⟨p - b, mem_filter.mpr ⟨mem_univ _, by simpa using hb⟩, by ring⟩

/-- Points on line `t` partition into absolute and non-absolute points. -/
@[category API, AMS 5 11]
lemma card_lineAbs_add_nonAbs {n : ℕ} [NeZero n] (B : Finset (ZMod n)) (t : ZMod n) :
    (lineAbsPts B t).card + (lineNonAbsPts B t).card = B.card := by
  have hunion : lineAbsPts B t ∪ lineNonAbsPts B t = linePts B t := by
    ext x
    simp only [mem_union, lineAbsPts, lineNonAbsPts, linePts, mem_filter, mem_univ, true_and]
    tauto
  have hdisj : Disjoint (lineAbsPts B t) (lineNonAbsPts B t) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (mem_filter.mp hx2).2.2 (mem_filter.mp hx1).2.2
  rw [← Finset.card_union_of_disjoint hdisj, hunion, card_linePts]

/-- The canonical polarity of a perfect difference set has exactly `B.card` absolute points. -/
@[category API, AMS 5 11]
lemma zmodPDS_abs_card {n : ℕ} [NeZero n] {B : Finset (ZMod n)} (hB : IsZModPDS B) :
    (absPts B).card = B.card := by
  have hcard := zmodPDS_card hB
  have hodd : Odd n := by
    have hpos : 0 < n := NeZero.pos n
    have hev : Even (B.card * (B.card - 1)) := by
      rcases Nat.even_or_odd B.card with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (B.card - 1), by rw [hk]; ring⟩
      · exact ⟨B.card * k, by rw [hk, Nat.add_sub_cancel]; ring⟩
    rcases hev with ⟨m, hm⟩
    exact ⟨m, by omega⟩
  have hcop : Nat.Coprime 2 n := Nat.coprime_two_left.mpr hodd
  have hunit : IsUnit (2 : ZMod n) := (ZMod.isUnit_iff_coprime 2 n).mpr hcop
  obtain ⟨u, hu⟩ := hunit
  refine Finset.card_bij (fun x _ => 2 * x) ?_ ?_ ?_
  · intro x hx; exact (mem_filter.mp hx).2
  · intro x₁ _ x₂ _ h
    have h' : (u : ZMod n) * x₁ = (u : ZMod n) * x₂ := by simpa [hu] using h
    have := congrArg (fun z : ZMod n => ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * z) h'
    simpa [← mul_assoc] using this
  · intro b hb
    refine ⟨((u⁻¹ : (ZMod n)ˣ) : ZMod n) * b, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · have h2u : (2 : ZMod n) * (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * b) = b := by
        rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]
      rw [h2u]; exact hb
    · rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]

/-- An absolute line `t` (meaning `-2 * t ∈ B`) contains no absolute point other than `-t`. -/
@[category API, AMS 5 11]
lemma zmodPDS_absLine_unique_abs {n : ℕ} {B : Finset (ZMod n)} (hB : IsZModPDS B)
    {t x : ZMod n} (ht : -2 * t ∈ B) (hx : x - t ∈ B) (habs : 2 * x ∈ B) :
    x = -t := by
  by_contra hne
  have huniq := zmodPDS_unique_line hB hne
  have ht_mem : x - t ∈ B ∧ (-t) - t ∈ B := ⟨hx, by convert ht using 1; ring⟩
  have hx_mem : x - (-x) ∈ B ∧ (-t) - (-x) ∈ B :=
    ⟨by convert habs using 1; ring, by convert hx using 1; ring⟩
  have hteq : t = -x := huniq.unique ht_mem hx_mem
  exact hne (by linear_combination hteq)

/-- Baer's parity lemma: on any non-absolute line `t` (`-2 * t ∉ B`), the number of
non-absolute points is even. -/
@[category API, AMS 5 11]
lemma zmodPDS_nonAbsLine_even_nonAbs {n : ℕ} [NeZero n] {B : Finset (ZMod n)}
    (hB : IsZModPDS B) {t : ZMod n} (ht : -2 * t ∉ B) :
    Even (lineNonAbsPts B t).card := by
  open scoped Classical in
  let f : ZMod n → ZMod n := fun x =>
    if h : t ≠ -x then (zmodPDS_unique_inter hB h).choose else x
  have hne_neg : ∀ x : ZMod n, x - t ∈ B → t ≠ -x := by
    intro x hxt heq
    apply ht
    have hxeq : x = -t := by linear_combination heq
    rw [hxeq] at hxt
    convert hxt using 1; ring
  have hf_spec : ∀ x : ZMod n, x - t ∈ B → f x - t ∈ B ∧ f x + x ∈ B := by
    intro x hxt
    have htx : t ≠ -x := hne_neg x hxt
    have hspec := (zmodPDS_unique_inter hB htx).choose_spec.1
    have hfx : f x = (zmodPDS_unique_inter hB htx).choose := dif_pos htx
    rw [hfx]
    exact ⟨hspec.1, by convert hspec.2 using 1; ring⟩
  have hfpf : ∀ x ∈ lineNonAbsPts B t, f x ≠ x := by
    intro x hx heq
    have hx' := (mem_filter.mp hx).2
    have hsum : f x + x ∈ B := (hf_spec x hx'.1).2
    rw [heq] at hsum
    exact hx'.2 (by convert hsum using 1; ring)
  have hinv : ∀ x ∈ lineNonAbsPts B t, f (f x) = x := by
    intro x hx
    have hx' := (mem_filter.mp hx).2
    have hspec := hf_spec x hx'.1
    have htfx : t ≠ -(f x) := hne_neg (f x) hspec.1
    have huniq := (zmodPDS_unique_inter hB htfx).choose_spec.2
    have hff : f (f x) = (zmodPDS_unique_inter hB htfx).choose := dif_pos htfx
    rw [hff]
    exact (huniq x ⟨hx'.1, by convert hspec.2 using 1; ring⟩).symm
  have hmem : ∀ x ∈ lineNonAbsPts B t, f x ∈ lineNonAbsPts B t := by
    intro x hx
    have hx' := (mem_filter.mp hx).2
    have hspec := hf_spec x hx'.1
    refine mem_filter.mpr ⟨mem_univ _, hspec.1, ?_⟩
    intro habs
    have htfx : t ≠ -(f x) := hne_neg (f x) hspec.1
    have huniq := zmodPDS_unique_inter hB htfx
    have h1 : f x - t ∈ B ∧ f x - (-(f x)) ∈ B :=
      ⟨hspec.1, by convert habs using 1; ring⟩
    have h2 : x - t ∈ B ∧ x - (-(f x)) ∈ B :=
      ⟨hx'.1, by convert hspec.2 using 1; ring⟩
    exact hfpf x hx (huniq.unique h1 h2)
  exact even_card_of_fpf_involutive (lineNonAbsPts B t) f hmem hinv hfpf

/-- If `q = |B| - 1` is odd, any non-absolute line through an absolute point `p` contains
at most 2 (in fact, exactly 2) absolute points. -/
@[category API, AMS 5 11]
lemma zmodPDS_odd_order_line_abs_card {n : ℕ} [NeZero n] {B : Finset (ZMod n)}
    (hB : IsZModPDS B) (hodd : Odd (B.card - 1)) {p t : ZMod n}
    (hp : 2 * p ∈ B) (hpt : p - t ∈ B) (htp : t ≠ -p) :
    (lineAbsPts B t).card = 2 := by
  set S := (linesThrough B p).erase (-p)
  have hnegp_mem : -p ∈ linesThrough B p :=
    mem_filter.mpr ⟨mem_univ _, by convert hp using 1; ring⟩
  have hScard : S.card = B.card - 1 := by
    rw [card_erase_of_mem hnegp_mem, card_linesThrough]
  have hp_abs : p ∈ absPts B := mem_filter.mpr ⟨mem_univ _, hp⟩
  have hAbs_erase : ((absPts B).erase p).card = B.card - 1 := by
    rw [card_erase_of_mem hp_abs, zmodPDS_abs_card hB]
  have hge : ∀ s ∈ S, 1 ≤ ((lineAbsPts B s).erase p).card := by
    intro s hs
    have hsne : s ≠ -p := (mem_erase.mp hs).1
    have hps : p - s ∈ B := (mem_filter.mp (mem_erase.mp hs).2).2
    have hnonabs : -2 * s ∉ B := by
      intro habs
      have hpeq := zmodPDS_absLine_unique_abs hB habs hps hp
      exact hsne (by linear_combination hpeq)
    have hev_nonabs : Even (lineNonAbsPts B s).card :=
      zmodPDS_nonAbsLine_even_nonAbs hB hnonabs
    have hsum := card_lineAbs_add_nonAbs B s
    have hBpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨2 * p, hp⟩
    have hev_B : Even B.card := by
      rcases hodd with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩
    have hev_abs : Even (lineAbsPts B s).card := by
      rcases hev_nonabs with ⟨a, ha⟩
      rcases hev_B with ⟨b, hb⟩
      exact ⟨b - a, by omega⟩
    have hp_on_s : p ∈ lineAbsPts B s := mem_filter.mpr ⟨mem_univ _, hps, hp⟩
    have hpos_s : 1 ≤ (lineAbsPts B s).card := Finset.card_pos.mpr ⟨p, hp_on_s⟩
    have hge2 : 2 ≤ (lineAbsPts B s).card := by
      rcases hev_abs with ⟨k, hk⟩
      omega
    rw [card_erase_of_mem hp_on_s]
    omega
  have hdisj : Set.PairwiseDisjoint (S : Set (ZMod n)) (fun s => (lineAbsPts B s).erase p) := by
    intro s₁ hs₁ s₂ hs₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hxne : x ≠ p := (mem_erase.mp hx1).1
    have hx1' := (mem_filter.mp (mem_erase.mp hx1).2).2
    have hx2' := (mem_filter.mp (mem_erase.mp hx2).2).2
    have hp1 : p - s₁ ∈ B := (mem_filter.mp (mem_erase.mp hs₁).2).2
    have hp2 : p - s₂ ∈ B := (mem_filter.mp (mem_erase.mp hs₂).2).2
    have huniq := zmodPDS_unique_inter hB hne
    exact hxne (huniq.unique ⟨hx1'.1, hx2'.1⟩ ⟨hp1, hp2⟩)
  have hsub : S.biUnion (fun s => (lineAbsPts B s).erase p) ⊆ (absPts B).erase p := by
    intro x hx
    rw [mem_biUnion] at hx
    rcases hx with ⟨s, _, hxs⟩
    exact mem_erase.mpr ⟨(mem_erase.mp hxs).1,
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_erase.mp hxs).2).2.2⟩⟩
  have hle : ∑ s ∈ S, ((lineAbsPts B s).erase p).card ≤ S.card := by
    calc ∑ s ∈ S, ((lineAbsPts B s).erase p).card
        = (S.biUnion (fun s => (lineAbsPts B s).erase p)).card :=
            (Finset.card_biUnion hdisj).symm
      _ ≤ ((absPts B).erase p).card := Finset.card_le_card hsub
      _ = S.card := by rw [hAbs_erase, hScard]
  have htS : t ∈ S := mem_erase.mpr ⟨htp, mem_filter.mpr ⟨mem_univ _, hpt⟩⟩
  have heq1 : ((lineAbsPts B t).erase p).card = 1 :=
    eq_one_of_sum_le_card S (fun s => ((lineAbsPts B s).erase p).card) hge hle t htS
  have hp_on_t : p ∈ lineAbsPts B t := mem_filter.mpr ⟨mem_univ _, hpt, hp⟩
  have hcard_t := card_erase_add_one hp_on_t
  omega

/-- If `q = |B| - 1` is even, every line through a non-absolute point `p` contains
exactly 1 absolute point. -/
@[category API, AMS 5 11]
lemma zmodPDS_even_order_nonAbs_line_abs_card {n : ℕ} [NeZero n] {B : Finset (ZMod n)}
    (hB : IsZModPDS B) (heven : Even (B.card - 1)) {p t : ZMod n}
    (hp : 2 * p ∉ B) (hpt : p - t ∈ B) :
    (lineAbsPts B t).card = 1 := by
  set S := linesThrough B p
  have hScard : S.card = B.card := card_linesThrough B p
  have hBpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨p - t, hpt⟩
  have hodd_B : Odd B.card := by
    rcases heven with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  have hge : ∀ s ∈ S, 1 ≤ (lineAbsPts B s).card := by
    intro s _
    by_cases habs : -2 * s ∈ B
    · refine Finset.card_pos.mpr ⟨-s, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
      · convert habs using 1; ring
      · convert habs using 1; ring
    · have hev_nonabs := zmodPDS_nonAbsLine_even_nonAbs hB habs
      have hsum := card_lineAbs_add_nonAbs B s
      rcases hev_nonabs with ⟨a, ha⟩
      rcases hodd_B with ⟨b, hb⟩
      omega
  have hdisj : Set.PairwiseDisjoint (S : Set (ZMod n)) (fun s => lineAbsPts B s) := by
    intro s₁ hs₁ s₂ hs₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hx1' := (mem_filter.mp hx1).2
    have hx2' := (mem_filter.mp hx2).2
    have hp1 : p - s₁ ∈ B := (mem_filter.mp hs₁).2
    have hp2 : p - s₂ ∈ B := (mem_filter.mp hs₂).2
    have huniq := zmodPDS_unique_inter hB hne
    have hxp : x = p := huniq.unique ⟨hx1'.1, hx2'.1⟩ ⟨hp1, hp2⟩
    exact hp (hxp ▸ hx1'.2)
  have hsub : S.biUnion (fun s => lineAbsPts B s) ⊆ absPts B := by
    intro x hx
    rw [mem_biUnion] at hx
    rcases hx with ⟨s, _, hxs⟩
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hxs).2.2⟩
  have hle : ∑ s ∈ S, (lineAbsPts B s).card ≤ S.card := by
    calc ∑ s ∈ S, (lineAbsPts B s).card
        = (S.biUnion (fun s => lineAbsPts B s)).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (absPts B).card := Finset.card_le_card hsub
      _ = S.card := by rw [zmodPDS_abs_card hB, hScard]
  have htS : t ∈ S := mem_filter.mpr ⟨mem_univ _, hpt⟩
  exact eq_one_of_sum_le_card S (fun s => (lineAbsPts B s).card) hge hle t htS

/-- Alexeev–Mixon (2025, Theorem 9): the finite Sidon set `{1, 2, 4, 8, 13}` does not embed
into any finite perfect difference set modulo `n > 0`. -/
@[category research solved, AMS 5 11]
theorem not_embeds_in_pds_1_2_4_8_13 :
    ¬ ∃ (D : Set ℕ) (n : ℕ) (_ : n > 0),
      (({1, 2, 4, 8, 13} : Finset ℕ) : Set ℕ) ⊆ D ∧ IsPerfectDifferenceSet D n := by
  rintro ⟨D, n, hn, hsub, hD⟩
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  obtain ⟨B, hDB, hB⟩ := pds_to_zmodPDS hD
  have hmem : ∀ a ∈ ({1, 2, 4, 8, 13} : Finset ℕ), (a : ZMod n) ∈ B :=
    fun a ha => hDB a (hsub ha)
  have h1 : (1 : ZMod n) ∈ B := by simpa using hmem 1 (by decide)
  have h2 : (2 : ZMod n) ∈ B := by simpa using hmem 2 (by decide)
  have h4 : (4 : ZMod n) ∈ B := by simpa using hmem 4 (by decide)
  have h8 : (8 : ZMod n) ∈ B := by simpa using hmem 8 (by decide)
  have h13 : (13 : ZMod n) ∈ B := by simpa using hmem 13 (by decide)
  -- Since `Nat.cast` is injective on `D` (from `IsPerfectDifferenceSet D n`), `|B| ≥ 5`.
  have hinj : Set.InjOn (fun a : ℕ => (a : ZMod n)) D := by
    intro a ha b hb hab
    by_contra hne
    have hmem_off : (a, b) ∈ D.offDiag := ⟨ha, hb, hne⟩
    have hnz : ((a : ZMod n) - (b : ZMod n)) ≠ 0 := hD.mapsTo hmem_off
    exact hnz (sub_eq_zero.mpr hab)
  have hcard5 : 5 ≤ B.card := by
    have himg_sub : ({1, 2, 4, 8, 13} : Finset ℕ).image (fun a : ℕ => (a : ZMod n)) ⊆ B := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      exact hmem a ha
    have hcard_eq : (({1, 2, 4, 8, 13} : Finset ℕ).image (fun a : ℕ => (a : ZMod n))).card =
        ({1, 2, 4, 8, 13} : Finset ℕ).card :=
      Finset.card_image_of_injOn (hinj.mono hsub)
    calc 5 = ({1, 2, 4, 8, 13} : Finset ℕ).card := by decide
      _ = (({1, 2, 4, 8, 13} : Finset ℕ).image (fun a : ℕ => (a : ZMod n))).card := hcard_eq.symm
      _ ≤ B.card := Finset.card_le_card himg_sub
  -- Hence `n ≥ 21`.
  have hcard_n := zmodPDS_card hB
  have hn21 : 21 ≤ n := by
    have h20 : 20 ≤ B.card * (B.card - 1) := by
      calc 20 = 5 * 4 := by norm_num
        _ ≤ B.card * (B.card - 1) := Nat.mul_le_mul hcard5 (by omega)
    omega
  -- Helper: small distinct naturals are distinct in `ZMod n` since `n ≥ 21`.
  have hnat_ne : ∀ a b : ℕ, a < 21 → b < 21 → a ≠ b → (a : ZMod n) ≠ (b : ZMod n) := by
    intro a b ha hb hne heq
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    exact hne hval
  -- The three distinct points `1, 2, 4` are all absolute points on line `0`.
  have h1_abs : (1 : ZMod n) ∈ lineAbsPts B 0 :=
    mem_filter.mpr ⟨mem_univ _, by simpa using h1, by norm_num; exact h2⟩
  have h2_abs : (2 : ZMod n) ∈ lineAbsPts B 0 :=
    mem_filter.mpr ⟨mem_univ _, by simpa using h2, by norm_num; exact h4⟩
  have h4_abs : (4 : ZMod n) ∈ lineAbsPts B 0 :=
    mem_filter.mpr ⟨mem_univ _, by simpa using h4, by norm_num; exact h8⟩
  have hline0_ge3 : 3 ≤ (lineAbsPts B 0).card := by
    have hsub3 : ({1, 2, 4} : Finset (ZMod n)) ⊆ lineAbsPts B 0 := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard3 : ({1, 2, 4} : Finset (ZMod n)).card = 3 := by
      have h12 : (1 : ZMod n) ≠ 2 := by simpa using hnat_ne 1 2 (by omega) (by omega) (by omega)
      have h14 : (1 : ZMod n) ≠ 4 := by simpa using hnat_ne 1 4 (by omega) (by omega) (by omega)
      have h24 : (2 : ZMod n) ≠ 4 := by simpa using hnat_ne 2 4 (by omega) (by omega) (by omega)
      simp [h12, h14, h24]
    exact hcard3 ▸ Finset.card_le_card hsub3
  -- Case split on the parity of `q = B.card - 1`.
  rcases Nat.even_or_odd (B.card - 1) with heven | hodd
  · -- `q` is even: `8` must be absolute on line `0`, so `16 ∈ B`.
    have h16 : (16 : ZMod n) ∈ B := by
      by_contra h16_nmem
      have h8_nabs : 2 * (8 : ZMod n) ∉ B := by
        simpa [show (2 : ZMod n) * 8 = 16 by norm_num] using h16_nmem
      have h8_on0 : (8 : ZMod n) - 0 ∈ B := by simpa using h8
      have hcard1 := zmodPDS_even_order_nonAbs_line_abs_card hB heven h8_nabs h8_on0
      omega
    -- Now `16 - 13 = 3 = 4 - 1` violates the PDS property since `n ≥ 21 > 12`.
    have h3_nz : (3 : ZMod n) ≠ 0 := by
      simpa using hnat_ne 3 0 (by omega) (by omega) (by omega)
    have huniq := hB 3 h3_nz
    have h16_ne_13 : (16 : ZMod n) ≠ 13 := by
      simpa using hnat_ne 16 13 (by omega) (by omega) (by omega)
    have h4_ne_1 : (4 : ZMod n) ≠ 1 := by
      simpa using hnat_ne 4 1 (by omega) (by omega) (by omega)
    have hp1 : (16 : ZMod n) ∈ B ∧ (13 : ZMod n) ∈ B ∧ (16 : ZMod n) ≠ 13 ∧
        (16 : ZMod n) - 13 = 3 :=
      ⟨h16, h13, h16_ne_13, by norm_num⟩
    have hp2 : (4 : ZMod n) ∈ B ∧ (1 : ZMod n) ∈ B ∧ (4 : ZMod n) ≠ 1 ∧
        (4 : ZMod n) - 1 = 3 :=
      ⟨h4, h1, h4_ne_1, by norm_num⟩
    have heq_pair : ((16 : ZMod n), (13 : ZMod n)) = (4, 1) := huniq.unique hp1 hp2
    have h13_eq_1 : (13 : ZMod n) = 1 := (Prod.mk.inj heq_pair).2
    have h13_ne_1 : (13 : ZMod n) ≠ 1 := by
      simpa using hnat_ne 13 1 (by omega) (by omega) (by omega)
    exact h13_ne_1 h13_eq_1
  · -- `q` is odd: line `0` through absolute point `1` has at most 2 absolute points.
    have h0_ne_neg1 : (0 : ZMod n) ≠ -(1 : ZMod n) := by
      intro h
      have h10 : (1 : ZMod n) = 0 := by linear_combination h
      have h1_ne_0 : (1 : ZMod n) ≠ 0 := by
        simpa using hnat_ne 1 0 (by omega) (by omega) (by omega)
      exact h1_ne_0 h10
    have hcard2 := zmodPDS_odd_order_line_abs_card hB hodd
      (by norm_num; exact h2) (by simpa using h1) h0_ne_neg1
    omega

/-- The consequent of `erdos_329.variants.converse_implication` is unconditionally false. -/
@[category research solved, AMS 5 11]
theorem not_every_sidon_embeds_in_pds :
    ¬ (∀ (A : Finset ℕ), IsSidon (A : Set ℕ) → ∃ (D : Set ℕ) (n : ℕ) (_ : n > 0),
      ↑A ⊆ D ∧ IsPerfectDifferenceSet D n) := by
  intro hall
  exact not_embeds_in_pds_1_2_4_8_13 (hall {1, 2, 4, 8, 13} isSidon_1_2_4_8_13)

/-- Exact logical reduction: `converse_implication` holds if and only if the supremum of
normalized upper densities of Sidon sets is not equal to `1`. -/
@[category research solved, AMS 5 11]
theorem converse_implication_iff_sSup_ne_one :
    ((sSup {sidonUpperDensity A | (A : Set ℕ) (_ : IsSidon A)} = 1) →
      (∀ (A : Finset ℕ), IsSidon (A : Set ℕ) → ∃ (D : Set ℕ) (n : ℕ) (_ : n > 0),
        ↑A ⊆ D ∧ IsPerfectDifferenceSet D n)) ↔
    (sSup {sidonUpperDensity A | (A : Set ℕ) (_ : IsSidon A)} ≠ 1) := by
  constructor
  · intro h hs
    exact not_every_sidon_embeds_in_pds (h hs)
  · intro hne hs
    exact absurd hs hne

/-! ### Erdős–Turán (1941) upper bound and reduction to `sSup < 1` -/

/-- Sliding-window inequality (Erdős–Turán 1941) in `ℕ`: for any Sidon set `S ⊆ [1, N]` and
window length `m ≥ 1`, `m * |S|^2 ≤ (N + m) * (m + |S|)`. -/
@[category API, AMS 5 11]
lemma sidon_sliding_window_bound {S : Finset ℕ} {N m : ℕ}
    (hSid : IsSidon (S : Set ℕ)) (hsub : S ⊆ Finset.Icc 1 N) (hm : 1 ≤ m) :
    m * S.card ^ 2 ≤ (N + m) * (m + S.card) := by
  let U := Finset.Icc 1 (N + m)
  let W : ℕ → Finset ℕ := fun u => S.filter (fun a => a ≤ u ∧ u < a + m)
  -- First moment: ∑ u ∈ U, |W u| = m * |S|.
  have hsum1 : ∑ u ∈ U, (W u).card = m * S.card := by
    have hswap : ∑ u ∈ U, (W u).card =
        ∑ a ∈ S, (U.filter (fun u => a ≤ u ∧ u < a + m)).card := by
      simp only [W, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hswap]
    have hinner : ∀ a ∈ S, (U.filter (fun u => a ≤ u ∧ u < a + m)).card = m := by
      intro a ha
      have haIcc := Finset.mem_Icc.mp (hsub ha)
      have heq : U.filter (fun u => a ≤ u ∧ u < a + m) = Finset.Ico a (a + m) := by
        ext u
        simp only [U, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
        omega
      rw [heq, Nat.card_Ico]
      omega
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
  -- Distinct positive differences in `S`.
  have hdiff_inj : ∀ {a₁ b₁ a₂ b₂ : ℕ}, a₁ ∈ S → b₁ ∈ S → a₂ ∈ S → b₂ ∈ S →
      a₁ < b₁ → a₂ < b₂ → b₁ - a₁ = b₂ - a₂ → a₁ = a₂ ∧ b₁ = b₂ := by
    intro a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ hlt₁ hlt₂ hdiff
    have hsum : b₁ + a₂ = b₂ + a₁ := by omega
    rcases hSid b₁ hb₁ b₂ hb₂ a₂ ha₂ a₁ ha₁ hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · omega
  -- Second moment: ∑ u ∈ U, |W u| * (|W u| - 1) ≤ m * (m - 1).
  let P := (S ×ˢ S).filter (fun p => p.1 < p.2)
  have hsum_off : ∑ u ∈ U, (W u).card * ((W u).card - 1) =
      2 * ∑ p ∈ P, (U.filter (fun u => p.2 ≤ u ∧ u < p.1 + m)).card := by
    have hoff_eq : ∀ u ∈ U, (W u).card * ((W u).card - 1) =
        2 * (P.filter (fun p => p.2 ≤ u ∧ u < p.1 + m)).card := by
      intro u _
      have hcard_off : (W u).offDiag.card = (W u).card * ((W u).card - 1) := by
        rw [Finset.offDiag_card, Nat.mul_sub_one]
      rw [← hcard_off]
      let P1 := (W u).offDiag.filter (fun p => p.1 < p.2)
      let P2 := (W u).offDiag.filter (fun p => p.2 < p.1)
      have hunion : P1 ∪ P2 = (W u).offDiag := by
        ext ⟨a, b⟩
        simp only [P1, P2, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag]
        constructor
        · rintro (h | h) <;> exact h.1
        · intro h
          rcases lt_or_gt_of_ne h.2.2 with hlt | hgt
          · exact Or.inl ⟨h, hlt⟩
          · exact Or.inr ⟨h, hgt⟩
      have hdisj : Disjoint P1 P2 := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have h1 := (Finset.mem_filter.mp hp1).2
        have h2 := (Finset.mem_filter.mp hp2).2
        omega
      have hswap_card : P1.card = P2.card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro p hp
          simp only [P1, P2, Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
          exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
        · intro p₁ _ p₂ _ h
          rcases Prod.mk.inj h with ⟨h1, h2⟩
          exact Prod.ext h2 h1
        · intro p hp
          refine ⟨(p.2, p.1), ?_, rfl⟩
          simp only [P1, P2, Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
          exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
      have hP1_eq : P1 = P.filter (fun p => p.2 ≤ u ∧ u < p.1 + m) := by
        ext ⟨a, b⟩
        simp only [P1, P, W, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_product]
        constructor
        · rintro ⟨⟨⟨ha, hau, huam⟩, ⟨hb, hbu, _⟩, _⟩, hab⟩
          exact ⟨⟨⟨ha, hb⟩, hab⟩, hbu, huam⟩
        · rintro ⟨⟨⟨ha, hb⟩, hab⟩, hbu, huam⟩
          exact ⟨⟨⟨ha, by omega, huam⟩, ⟨hb, hbu, by omega⟩, by omega⟩, hab⟩
      rw [← hunion, Finset.card_union_of_disjoint hdisj, ← hswap_card, ← two_mul, hP1_eq]
    rw [Finset.sum_congr rfl hoff_eq, ← Finset.mul_sum]
    congr 1
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have hsum_P_le : ∑ p ∈ P, (U.filter (fun u => p.2 ≤ u ∧ u < p.1 + m)).card ≤
      ∑ d ∈ Finset.Ioo 0 m, (m - d) := by
    let Pshort := P.filter (fun p => p.2 - p.1 < m)
    have hsplit : ∑ p ∈ P, (U.filter (fun u => p.2 ≤ u ∧ u < p.1 + m)).card =
        ∑ p ∈ Pshort, (m - (p.2 - p.1)) := by
      have hzero : ∀ p ∈ P, p ∉ Pshort →
          (U.filter (fun u => p.2 ≤ u ∧ u < p.1 + m)).card = 0 := by
        intro p hp hnot
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u _ hcond
        apply hnot
        rw [Finset.mem_filter]
        exact ⟨hp, by omega⟩
      rw [← Finset.sum_subset (Finset.filter_subset _ P) hzero]
      refine Finset.sum_congr rfl (fun p hp => ?_)
      have hpP := (Finset.mem_filter.mp hp).1
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hpP).2
      have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hpP).1
      have haIcc := Finset.mem_Icc.mp (hsub hmem.1)
      have hbIcc := Finset.mem_Icc.mp (hsub hmem.2)
      have hdiff_lt : p.2 - p.1 < m := (Finset.mem_filter.mp hp).2
      have heq : U.filter (fun u => p.2 ≤ u ∧ u < p.1 + m) = Finset.Ico p.2 (p.1 + m) := by
        ext u
        simp only [U, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
        omega
      rw [heq, Nat.card_Ico]
      omega
    rw [hsplit]
    have himg : (Pshort.image (fun p => p.2 - p.1)) ⊆ Finset.Ioo 0 m := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨p, hp, rfl⟩
      have hpP := (Finset.mem_filter.mp hp).1
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hpP).2
      have hdiff_lt : p.2 - p.1 < m := (Finset.mem_filter.mp hp).2
      exact Finset.mem_Ioo.mpr ⟨by omega, hdiff_lt⟩
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1) (Pshort : Set (ℕ × ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hp₁P := (Finset.mem_filter.mp hp₁).1
      have hp₂P := (Finset.mem_filter.mp hp₂).1
      have hm₁ := Finset.mem_product.mp (Finset.mem_filter.mp hp₁P).1
      have hm₂ := Finset.mem_product.mp (Finset.mem_filter.mp hp₂P).1
      have hlt₁ : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁P).2
      have hlt₂ : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂P).2
      rcases hdiff_inj hm₁.1 hm₁.2 hm₂.1 hm₂.2 hlt₁ hlt₂ heq with ⟨h1, h2⟩
      exact Prod.ext h1 h2
    calc ∑ p ∈ Pshort, (m - (p.2 - p.1))
        = ∑ d ∈ Pshort.image (fun p => p.2 - p.1), (m - d) :=
            (Finset.sum_image (fun p₁ hp₁ p₂ hp₂ h => hinj hp₁ hp₂ h)).symm
      _ ≤ ∑ d ∈ Finset.Ioo 0 m, (m - d) :=
            Finset.sum_le_sum_of_subset himg
  have htri : 2 * ∑ d ∈ Finset.Ioo 0 m, (m - d) = m * (m - 1) := by
    have hsum_Ioo : ∑ d ∈ Finset.Ioo 0 m, (m - d) = ∑ k ∈ Finset.Ico 1 m, k := by
      refine Finset.sum_nbij' (fun d => m - d) (fun k => m - k) ?_ ?_ ?_ ?_ ?_
      · intro d hd; simp only [Finset.mem_Ioo, Finset.mem_Ico] at hd ⊢; omega
      · intro k hk; simp only [Finset.mem_Ioo, Finset.mem_Ico] at hk ⊢; omega
      · intro d hd; simp only [Finset.mem_Ioo] at hd; omega
      · intro k hk; simp only [Finset.mem_Ico] at hk; omega
      · intro _ _; rfl
    rw [hsum_Ioo]
    have hrange : ∑ k ∈ Finset.range m, k = ∑ k ∈ Finset.Ico 1 m, k := by
      have h0 : (0 : ℕ) ∈ Finset.range m := Finset.mem_range.mpr (by omega)
      have heq : (Finset.range m).erase 0 = Finset.Ico 1 m := by
        ext k
        simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [← Finset.add_sum_erase (Finset.range m) (fun k => k) h0, zero_add, heq]
    rw [← hrange]
    have h := Finset.sum_range_id_mul_two m
    omega
  have hsum2 : ∑ u ∈ U, (W u).card ^ 2 ≤ m * (m - 1) + m * S.card := by
    have hsq : ∀ u ∈ U, (W u).card ^ 2 = (W u).card * ((W u).card - 1) + (W u).card := by
      intro u _
      cases h : (W u).card with
      | zero => simp
      | succ k => simp [Nat.pow_two]; ring
    rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, hsum1, hsum_off]
    have hle2 : 2 * ∑ p ∈ P, (U.filter (fun u => p.2 ≤ u ∧ u < p.1 + m)).card ≤ m * (m - 1) := by
      calc 2 * ∑ p ∈ P, (U.filter (fun u => p.2 ≤ u ∧ u < p.1 + m)).card
          ≤ 2 * ∑ d ∈ Finset.Ioo 0 m, (m - d) := Nat.mul_le_mul_left 2 hsum_P_le
        _ = m * (m - 1) := htri
    omega
  -- Cauchy–Schwarz on `U`: `(∑ W u)^2 ≤ |U| * ∑ (W u)^2`.
  have hcs : (∑ u ∈ U, (W u).card) ^ 2 ≤ U.card * ∑ u ∈ U, (W u).card ^ 2 := by
    have hcs_real : (∑ u ∈ U, ((W u).card : ℝ)) ^ 2 ≤
        (U.card : ℝ) * ∑ u ∈ U, ((W u).card : ℝ) ^ 2 := by
      have hnn : (0 : ℝ) ≤ ∑ u ∈ U, ∑ v ∈ U, (((W u).card : ℝ) - ((W v).card : ℝ)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ u ∈ U, ∑ v ∈ U, (((W u).card : ℝ) - ((W v).card : ℝ)) ^ 2 =
          2 * (U.card : ℝ) * (∑ u ∈ U, ((W u).card : ℝ) ^ 2) -
          2 * (∑ u ∈ U, ((W u).card : ℝ)) ^ 2 := by
        have h1 : ∀ u ∈ U, ∑ v ∈ U, (((W u).card : ℝ) - ((W v).card : ℝ)) ^ 2 =
            (U.card : ℝ) * ((W u).card : ℝ) ^ 2 -
            2 * ((W u).card : ℝ) * (∑ v ∈ U, ((W v).card : ℝ)) +
            ∑ v ∈ U, ((W v).card : ℝ) ^ 2 := by
          intro u _
          have hsub : ∀ v ∈ U, (((W u).card : ℝ) - ((W v).card : ℝ)) ^ 2 =
              ((W u).card : ℝ) ^ 2 - 2 * ((W u).card : ℝ) * ((W v).card : ℝ) +
              ((W v).card : ℝ) ^ 2 := fun v _ => by ring
          rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        have hmid : ∑ u ∈ U, 2 * ((W u).card : ℝ) * (∑ v ∈ U, ((W v).card : ℝ)) =
            2 * (∑ u ∈ U, ((W u).card : ℝ)) ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
          ring
        rw [hmid]
        ring
      linarith
    exact_mod_cast hcs_real
  have hUcard : U.card = N + m := by
    simp [U, Nat.card_Icc]
  rw [hsum1, hUcard] at hcs
  have hchain : (m * S.card) ^ 2 ≤ (N + m) * (m * (m - 1) + m * S.card) :=
    hcs.trans (Nat.mul_le_mul_left (N + m) hsum2)
  have hchain2 : m * (m * S.card ^ 2) ≤ m * ((N + m) * (m + S.card)) := by
    have hle_rhs : m * (m - 1) + m * S.card ≤ m * (m + S.card) := by
      have : m - 1 ≤ m := Nat.sub_le m 1
      calc m * (m - 1) + m * S.card ≤ m * m + m * S.card :=
            Nat.add_le_add_right (Nat.mul_le_mul_left m this) _
        _ = m * (m + S.card) := by ring
    calc m * (m * S.card ^ 2) = (m * S.card) ^ 2 := by ring
      _ ≤ (N + m) * (m * (m - 1) + m * S.card) := hchain
      _ ≤ (N + m) * (m * (m + S.card)) := Nat.mul_le_mul_left (N + m) hle_rhs
      _ = m * ((N + m) * (m + S.card)) := by ring
  exact Nat.le_of_mul_le_mul_left hchain2 (by omega)

/-- Real-valued consequence of the Erdős–Turán sliding-window bound:
`|S| ≤ √(N + m) + (N + m) / m`. -/
@[category API, AMS 5 11]
lemma sidon_card_le_real {S : Finset ℕ} {N m : ℕ}
    (hSid : IsSidon (S : Set ℕ)) (hsub : S ⊆ Finset.Icc 1 N) (hm : 1 ≤ m) :
    (S.card : ℝ) ≤ Real.sqrt (N + m : ℝ) + (N + m : ℝ) / (m : ℝ) := by
  have hnat := sidon_sliding_window_bound hSid hsub hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNm_nonneg : (0 : ℝ) ≤ (N + m : ℝ) := by positivity
  have hreal : (m : ℝ) * (S.card : ℝ) ^ 2 ≤ (N + m : ℝ) * ((m : ℝ) + (S.card : ℝ)) := by
    exact_mod_cast hnat
  set x : ℝ := (S.card : ℝ)
  set A : ℝ := (N + m : ℝ)
  set B : ℝ := (N + m : ℝ) / (m : ℝ)
  have hquad : x ^ 2 ≤ A + B * x := by
    have hdiv : x ^ 2 ≤ (A * ((m : ℝ) + x)) / (m : ℝ) :=
      (le_div_iff₀' hm_pos).mpr hreal
    have hsimp : (A * ((m : ℝ) + x)) / (m : ℝ) = A + B * x := by
      dsimp only [A, B]
      field_simp
    linarith
  by_contra hgt
  push Not at hgt
  have hsqrt_nonneg : 0 ≤ Real.sqrt A := Real.sqrt_nonneg A
  have hB_nonneg : 0 ≤ B := div_nonneg hNm_nonneg (le_of_lt hm_pos)
  have hsqA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hNm_nonneg
  have hlt : A + B * x < x ^ 2 := by
    nlinarith
  linarith

/-- Erdős–Turán (1941): every Sidon set `A ⊆ ℕ` satisfies `sidonUpperDensity A ≤ 1`. -/
@[category research solved, AMS 5 11]
theorem sidonUpperDensity_le_one (A : Set ℕ) (hA : IsSidon A) :
    sidonUpperDensity A ≤ 1 := by
  -- First show `sqrtPartialDensity A N ≤ 1 + ε` eventually for every `ε > 0`.
  have hevent : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in Filter.atTop, sqrtPartialDensity A N ≤ 1 + ε := by
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
    have hk_pos : 1 ≤ k := by
      have : (0 : ℝ) < (k : ℝ) := lt_trans (by positivity) hk
      exact Nat.succ_le_of_lt (Nat.cast_pos.mp this)
    have hk_inv : (1 : ℝ) / (k : ℝ) < ε / 2 := by
      have hk_rpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_lt_div_iff₀ hk_rpos (by norm_num : (0 : ℝ) < 2)]
      have h2 : 2 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
      linarith
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 * (2 * (k : ℝ) + 1) / ε) ^ 2)
    rw [Filter.eventually_atTop]
    refine ⟨max k (max N₀ 1), fun N hN => ?_⟩
    have hNk : k ≤ N := le_trans (le_max_left _ _) hN
    have hNN₀ : N₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    have hN1 : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
    set m : ℕ := N / k
    have hm_pos : 1 ≤ m := Nat.div_pos hNk (by omega)
    have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_rpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    -- Finite Sidon set `S = A ∩ [1, N]`.
    have hfin : (A ∩ Set.Icc 1 N).Finite := (Set.finite_Icc 1 N).subset Set.inter_subset_right
    set S : Finset ℕ := hfin.toFinset
    have hS_sub : S ⊆ Finset.Icc 1 N := by
      intro a ha
      exact Finset.mem_Icc.mpr (hfin.mem_toFinset.mp ha).2
    have hS_sid : IsSidon (S : Set ℕ) := by
      intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
      have hi₁' : i₁ ∈ A := (hfin.mem_toFinset.mp hi₁).1
      have hj₁' : j₁ ∈ A := (hfin.mem_toFinset.mp hj₁).1
      have hi₂' : i₂ ∈ A := (hfin.mem_toFinset.mp hi₂).1
      have hj₂' : j₂ ∈ A := (hfin.mem_toFinset.mp hj₂).1
      exact hA i₁ hi₁' j₁ hj₁' i₂ hi₂' j₂ hj₂' hsum
    have hcard_eq : (A ∩ Set.Icc 1 N).ncard = S.card := by
      rw [← Set.ncard_coe_finset S]
      congr 1
      ext a
      exact (hfin.mem_toFinset).symm
    have hbound := sidon_card_le_real hS_sid hS_sub hm_pos
    -- Bound `√(N + m) / √N ≤ 1 + 1/k`.
    have hm_le_Nk : (m : ℝ) ≤ (N : ℝ) / (k : ℝ) := by
      have hkm : k * m ≤ N := Nat.mul_div_le N k
      have hkm_r : (k : ℝ) * (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkm
      exact (le_div_iff₀' hk_rpos).mpr hkm_r
    have hsqrt_bound : Real.sqrt ((N : ℝ) + (m : ℝ)) / Real.sqrt (N : ℝ) ≤ 1 + 1 / (k : ℝ) := by
      rw [div_le_iff₀ hsqrtN_pos]
      have h1 : (N : ℝ) + (m : ℝ) ≤ (1 + 1 / (k : ℝ)) ^ 2 * (N : ℝ) := by
        have hpos_k : 0 ≤ (1 : ℝ) / (k : ℝ) := by positivity
        have hsq : 1 + 1 / (k : ℝ) ≤ (1 + 1 / (k : ℝ)) ^ 2 := by nlinarith
        calc (N : ℝ) + (m : ℝ) ≤ (N : ℝ) + (N : ℝ) / (k : ℝ) := by linarith
          _ = (1 + 1 / (k : ℝ)) * (N : ℝ) := by ring
          _ ≤ (1 + 1 / (k : ℝ)) ^ 2 * (N : ℝ) :=
              mul_le_mul_of_nonneg_right hsq (le_of_lt hN_pos)
      calc Real.sqrt ((N : ℝ) + (m : ℝ))
          ≤ Real.sqrt ((1 + 1 / (k : ℝ)) ^ 2 * (N : ℝ)) := Real.sqrt_le_sqrt h1
        _ = (1 + 1 / (k : ℝ)) * Real.sqrt (N : ℝ) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    -- Bound `(N + m) / m ≤ 2k + 1`.
    have hdiv_bound : ((N : ℝ) + (m : ℝ)) / (m : ℝ) ≤ 2 * (k : ℝ) + 1 := by
      have hNlt : N < k * (m + 1) := by
        have h1 : N < m * k + k := Nat.lt_div_mul_add (a := N) (b := k) (by omega)
        have hmul : k * (m + 1) = m * k + k := by ring
        omega
      have hNle2km : N ≤ 2 * k * m := by
        have : m + 1 ≤ 2 * m := by omega
        calc N ≤ k * (m + 1) := le_of_lt hNlt
          _ ≤ k * (2 * m) := Nat.mul_le_mul_left k this
          _ = 2 * k * m := by ring
      have hNle_r : (N : ℝ) ≤ 2 * (k : ℝ) * (m : ℝ) := by exact_mod_cast hNle2km
      rw [div_le_iff₀ hm_rpos]
      linarith
    -- Bound `(2k + 1) / √N ≤ ε / 2`.
    have htail_bound : (2 * (k : ℝ) + 1) / Real.sqrt (N : ℝ) ≤ ε / 2 := by
      rw [div_le_iff₀ hsqrtN_pos]
      have hNgt : (2 * (2 * (k : ℝ) + 1) / ε) ^ 2 < (N : ℝ) :=
        lt_of_lt_of_le hN₀ (by exact_mod_cast hNN₀)
      have hsqrt_gt : 2 * (2 * (k : ℝ) + 1) / ε < Real.sqrt (N : ℝ) := by
        have := Real.sqrt_lt_sqrt (by positivity) hNgt
        rwa [Real.sqrt_sq (by positivity)] at this
      have hmul := (div_lt_iff₀ hε).mp hsqrt_gt
      linarith
    -- Combine bounds.
    unfold sqrtPartialDensity
    rw [hcard_eq]
    calc (S.card : ℝ) / Real.sqrt (N : ℝ)
        ≤ (Real.sqrt ((N : ℝ) + (m : ℝ)) + ((N : ℝ) + (m : ℝ)) / (m : ℝ)) / Real.sqrt (N : ℝ) :=
          div_le_div_of_nonneg_right hbound (le_of_lt hsqrtN_pos)
      _ = Real.sqrt ((N : ℝ) + (m : ℝ)) / Real.sqrt (N : ℝ) +
            (((N : ℝ) + (m : ℝ)) / (m : ℝ)) / Real.sqrt (N : ℝ) := by ring
      _ ≤ (1 + 1 / (k : ℝ)) + (2 * (k : ℝ) + 1) / Real.sqrt (N : ℝ) := by
          gcongr
      _ ≤ 1 + ε / 2 + ε / 2 := by linarith
      _ = 1 + ε := by ring
  -- Deduce `limsup ≤ 1 + ε` for all `ε > 0`, hence `limsup ≤ 1`.
  have hle_eps : ∀ ε : ℝ, 0 < ε → sidonUpperDensity A ≤ 1 + ε := by
    intro ε hε
    unfold sidonUpperDensity
    refine Filter.limsup_le_of_le ?_ (hevent ε hε)
    refine Filter.isCoboundedUnder_le_of_le Filter.atTop (x := (0 : ℝ)) (fun N => ?_)
    unfold sqrtPartialDensity
    positivity
  by_contra hgt
  push Not at hgt
  have hhalf := hle_eps ((sidonUpperDensity A - 1) / 2) (by linarith)
  linarith

/-- The set of normalized upper densities of Sidon sets is nonempty (containing `0` via `∅`). -/
@[category API, AMS 5 11]
lemma sidonUpperDensity_set_nonempty :
    {sidonUpperDensity A | (A : Set ℕ) (_ : IsSidon A)}.Nonempty := by
  refine ⟨sidonUpperDensity ∅, ∅, ?_, rfl⟩
  intro i₁ hi₁
  exact False.elim hi₁

/-- The supremum of normalized upper densities over all Sidon sets is at most `1`. -/
@[category research solved, AMS 5 11]
theorem sSup_sidonUpperDensity_le_one :
    sSup {sidonUpperDensity A | (A : Set ℕ) (_ : IsSidon A)} ≤ 1 := by
  refine csSup_le sidonUpperDensity_set_nonempty ?_
  rintro x ⟨A, hA, rfl⟩
  exact sidonUpperDensity_le_one A hA

/-- Exact sharp reduction: `converse_implication` holds if and only if the supremum of
normalized upper densities of Sidon sets is strictly less than `1`. -/
@[category research solved, AMS 5 11]
theorem converse_implication_iff_sSup_lt_one :
    ((sSup {sidonUpperDensity A | (A : Set ℕ) (_ : IsSidon A)} = 1) →
      (∀ (A : Finset ℕ), IsSidon (A : Set ℕ) → ∃ (D : Set ℕ) (n : ℕ) (_ : n > 0),
        ↑A ⊆ D ∧ IsPerfectDifferenceSet D n)) ↔
    (sSup {sidonUpperDensity A | (A : Set ℕ) (_ : IsSidon A)} < 1) := by
  rw [converse_implication_iff_sSup_ne_one]
  exact ⟨fun hne => lt_of_le_of_ne sSup_sidonUpperDensity_le_one hne, ne_of_lt⟩

/-- Extraction helper: if the supremum equals `1`, then for every `ε > 0` there is a Sidon set
with normalized upper density strictly greater than `1 - ε`. -/
@[category API, AMS 5 11]
lemma exists_sidon_gt_of_sSup_eq_one
    (hsup : sSup {sidonUpperDensity A | (A : Set ℕ) (_ : IsSidon A)} = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Set ℕ, IsSidon B ∧ 1 - ε < sidonUpperDensity B := by
  have hlt : 1 - ε < sSup {sidonUpperDensity A | (A : Set ℕ) (_ : IsSidon A)} := by linarith
  obtain ⟨x, ⟨B, hB, rfl⟩, hx⟩ := exists_lt_of_lt_csSup sidonUpperDensity_set_nonempty hlt
  exact ⟨B, hB, hx⟩

/-- Extraction helper: if a Sidon set `B` has `c < sidonUpperDensity B`, then arbitrarily large `N`
satisfy `c < sqrtPartialDensity B N`. -/
@[category API, AMS 5 11]
lemma frequently_dense_of_sidonUpperDensity_gt {B : Set ℕ} {c : ℝ}
    (hc : c < sidonUpperDensity B) :
    ∀ N₀ : ℕ, ∃ N ≥ N₀, c < sqrtPartialDensity B N := by
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun N => sqrtPartialDensity B N) := by
    refine Filter.isCoboundedUnder_le_of_le Filter.atTop (x := (0 : ℝ)) (fun N => ?_)
    unfold sqrtPartialDensity
    positivity
  have hfreq : ∃ᶠ N in Filter.atTop, c < sqrtPartialDensity B N :=
    Filter.frequently_lt_of_lt_limsup hcobdd hc
  exact Filter.frequently_atTop.mp hfreq

end Scratch329
