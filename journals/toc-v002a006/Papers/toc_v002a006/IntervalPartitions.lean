module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Raz, "Separation of Multilinear Circuit
   and Formula Size", toc-v002a006, DOI: https://doi.org/10.4086/toc.2006.v002a006. Original
   paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intervals, Disjoint Interval Pairs, and Balanced 3-Partitions

This module formalizes Section 5 (interval notation) and Section 5.5 (Lemmas 5.5, 5.6, 5.1 and
Claim 5.7) of Ran Raz, *Separation of Multilinear Circuit and Formula Size* (Theory of Computing
2(6):121–135, 2006, `doi:10.4086/toc.2006.v002a006`).

## Main definitions

* `Papers.toc_v002a006.Interval`: intervals of `Fin n`, including the unique empty interval
  (`𝒮`).
* `Papers.toc_v002a006.IntervalPair`: ordered pairs of disjoint intervals (`𝒯`).
* `Papers.toc_v002a006.IntervalPair.scaledL`, `Papers.toc_v002a006.IntervalPair.sizeL`:
  the size measure `L(t)` (`l(t)` when both intervals are nonempty, `3/4 * l(t)` otherwise).
* `Papers.toc_v002a006.IntervalPair.IsPartition2`,
  `Papers.toc_v002a006.IntervalPair.IsProperPartition2`,
  `Papers.toc_v002a006.IntervalPair.IsPartition3`,
  `Papers.toc_v002a006.IntervalPair.IsBalanced`: partitions and `A`-balanced pairs (`ℬ_A`).
* `Papers.toc_v002a006.IntervalPair.validTriples`: the set `𝒫(t)` of valid 3-partitions.

## Main results

* `Papers.toc_v002a006.lemma_5_5`: every balanced pair of nonempty intervals of length `> 2`
  admits a proper balanced 2-partition.
* `Papers.toc_v002a006.claim_5_7`: single shrinking step for balanced 3-concatenations.
* `Papers.toc_v002a006.lemma_5_6`: balanced 3-partition for pairs of two nonempty intervals.
* `Papers.toc_v002a006.lemma_5_1`: every balanced pair `t ∈ ℬ_A` with `l(t) > 2` admits a
  balanced 3-partition `t₁, t₂, t₃ ∈ ℬ_A` with `L(tᵢ) ≤ (3/4) L(t)`.
-/

public section

namespace Papers.toc_v002a006

/-! ### Intervals `𝒮` -/

/-- An interval in `Fin n`: either the empty interval or a closed interval `[lo, hi]` with
`lo ≤ hi` (Section 5, `𝒮`). -/
inductive Interval (n : ℕ) : Type
  /-- The empty interval `∅`. -/
  | empty
  /-- The nonempty interval `[lo, hi] = {lo, lo + 1, ..., hi}`. -/
  | range (lo hi : Fin n) (hle : lo ≤ hi)
  deriving DecidableEq

namespace Interval

variable {n : ℕ}

/-- Linear ordering key on `Interval n` (`empty` gets `0`, `range lo hi` gets
`1 + lo * n + hi`). -/
def toKey : Interval n → ℕ
  | .empty => 0
  | .range lo hi _ => 1 + lo.1 * n + hi.1

/-- `toKey` is injective. -/
theorem toKey_injective : Function.Injective (toKey (n := n)) := by
  intro a b h
  cases a with
  | empty =>
    cases b with
    | empty => rfl
    | range lo hi _ => simp only [toKey] at h; omega
  | range lo₁ hi₁ _ =>
    cases b with
    | empty => simp only [toKey] at h; omega
    | range lo₂ hi₂ _ =>
      simp only [toKey] at h
      have hlo : lo₁.1 = lo₂.1 := by nlinarith [hi₁.2, hi₂.2]
      have hhi : hi₁.1 = hi₂.1 := by nlinarith
      congr 1 <;> exact Fin.ext (by assumption)

/-- Linear order on `Interval n` induced by `toKey`. -/
instance instLinearOrder : LinearOrder (Interval n) :=
  LinearOrder.lift' toKey toKey_injective

/-- Finite enumeration of `Interval n`: `empty` plus all `(lo, hi)` with `lo ≤ hi`. -/
def equivOption : Interval n ≃ Option {p : Fin n × Fin n // p.1 ≤ p.2} where
  toFun
    | .empty => none
    | .range lo hi hle => some ⟨(lo, hi), hle⟩
  invFun
    | none => .empty
    | some ⟨(lo, hi), hle⟩ => .range lo hi hle
  left_inv s := by cases s <;> rfl
  right_inv x := by rcases x with _ | ⟨⟨lo, hi⟩, hle⟩ <;> rfl

/-- `Interval n` is finite. -/
instance instFintype : Fintype (Interval n) :=
  Fintype.ofEquiv _ equivOption.symm

/-- Cardinality bound `|Interval n| ≤ (n + 1) ^ 2`. -/
theorem card_le (n : ℕ) : Fintype.card (Interval n) ≤ (n + 1) ^ 2 := by
  rw [Fintype.card_congr equivOption, Fintype.card_option]
  have hsub : Fintype.card {p : Fin n × Fin n // p.1 ≤ p.2} ≤ Fintype.card (Fin n × Fin n) :=
    Fintype.card_subtype_le _
  simp only [Fintype.card_prod, Fintype.card_fin] at hsub
  nlinarith

/-- Underlying finite subset of `Fin n`. -/
@[expose] def toFinset : Interval n → Finset (Fin n)
  | .empty => ∅
  | .range lo hi _ => Finset.Icc lo hi

/-- The empty interval has empty underlying set. -/
@[simp] theorem toFinset_empty : (Interval.empty : Interval n).toFinset = ∅ := by rfl

/-- A nonempty interval `[lo, hi]` has underlying set `Finset.Icc lo hi`. -/
@[simp] theorem toFinset_range (lo hi : Fin n) (hle : lo ≤ hi) :
    (Interval.range lo hi hle).toFinset = Finset.Icc lo hi := by rfl

/-- Membership in `toFinset` of `range lo hi hle`. -/
theorem mem_toFinset_range {lo hi x : Fin n} (hle : lo ≤ hi) :
    x ∈ (Interval.range lo hi hle).toFinset ↔ lo ≤ x ∧ x ≤ hi := by
  simp [toFinset]

/-- The length `l(s) = |s|` of an interval. -/
@[expose] def length (s : Interval n) : ℕ := s.toFinset.card

/-- Length of the empty interval is `0`. -/
@[simp] theorem length_empty : (Interval.empty : Interval n).length = 0 := by rfl

/-- Length of `[lo, hi]` is `hi - lo + 1`. -/
@[simp] theorem length_range (lo hi : Fin n) (hle : lo ≤ hi) :
    (Interval.range lo hi hle).length = hi.1 - lo.1 + 1 := by
  have h1 : lo.1 ≤ hi.1 := hle
  simp only [length, toFinset, Fin.card_Icc]
  omega

/-- An interval has length `0` iff it is `empty`. -/
theorem length_eq_zero_iff (s : Interval n) : s.length = 0 ↔ s = .empty := by
  cases s with
  | empty => simp
  | range lo hi hle => simp [length_range]

/-- An interval has positive length iff it is not `empty`. -/
theorem length_pos_iff (s : Interval n) : 0 < s.length ↔ s ≠ .empty := by
  rw [Nat.pos_iff_ne_zero, ne_eq, length_eq_zero_iff]

/-- `toFinset` is injective on `Interval n`. -/
theorem toFinset_injective : Function.Injective (toFinset (n := n)) := by
  intro a b h
  cases a with
  | empty =>
    cases b with
    | empty => rfl
    | range lo hi hle =>
      have : lo ∈ (Finset.Icc lo hi) := Finset.left_mem_Icc.mpr hle
      rw [toFinset_empty, toFinset_range] at h
      rw [← h] at this
      exact absurd this (Finset.notMem_empty lo)
  | range lo₁ hi₁ hle₁ =>
    cases b with
    | empty =>
      have : lo₁ ∈ Finset.Icc lo₁ hi₁ := Finset.left_mem_Icc.mpr hle₁
      rw [toFinset_range, toFinset_empty] at h
      rw [h] at this
      exact absurd this (Finset.notMem_empty lo₁)
    | range lo₂ hi₂ hle₂ =>
      simp only [toFinset_range] at h
      have hlo : lo₁ = lo₂ := le_antisymm
        (Finset.mem_Icc.mp (h ▸ Finset.left_mem_Icc.mpr hle₂)).1
        (Finset.mem_Icc.mp (h.symm ▸ Finset.left_mem_Icc.mpr hle₁)).1
      have hhi : hi₁ = hi₂ := le_antisymm
        (Finset.mem_Icc.mp (h.symm ▸ Finset.right_mem_Icc.mpr hle₁)).2
        (Finset.mem_Icc.mp (h ▸ Finset.right_mem_Icc.mpr hle₂)).2
      subst hlo hhi
      rfl

/-- Two intervals `s₁, s₂` are **consecutive** (`s₂` immediately follows `s₁`, with the empty
interval consecutive to every interval on either side, Footnote 5). -/
def Consecutive : Interval n → Interval n → Prop
  | .empty, _ => True
  | _, .empty => True
  | .range _ hi₁ _, .range lo₂ _ _ => hi₁.1 + 1 = lo₂.1

/-- Consecutive intervals are disjoint. -/
theorem Consecutive.disjoint {s₁ s₂ : Interval n} (h : Consecutive s₁ s₂) :
    Disjoint s₁.toFinset s₂.toFinset := by
  cases s₁ with
  | empty => simp
  | range lo₁ hi₁ hle₁ =>
    cases s₂ with
    | empty => simp
    | range lo₂ hi₂ hle₂ =>
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [toFinset_range, Finset.mem_Icc] at hx1 hx2
      simp only [Consecutive] at h
      have h1 : x.1 ≤ hi₁.1 := hx1.2
      have h2 : lo₂.1 ≤ x.1 := hx2.1
      omega

/-- Concatenation `s₁ ∘ s₂` of consecutive intervals (defined totalized; equals `s₁ ∪ s₂` when
`Consecutive s₁ s₂`). -/
def concat : Interval n → Interval n → Interval n
  | .empty, s₂ => s₂
  | s₁, .empty => s₁
  | .range lo₁ _ _, .range _ hi₂ _ =>
      if h : lo₁ ≤ hi₂ then .range lo₁ hi₂ h else .empty

/-- Left identity for `concat`. -/
@[simp] theorem concat_empty_left (s : Interval n) : concat .empty s = s := by rfl

/-- Right identity for `concat`. -/
@[simp] theorem concat_empty_right (s : Interval n) : concat s .empty = s := by
  cases s <;> rfl

/-- For consecutive intervals, `(concat s₁ s₂).toFinset = s₁.toFinset ∪ s₂.toFinset`. -/
theorem toFinset_concat {s₁ s₂ : Interval n} (h : Consecutive s₁ s₂) :
    (concat s₁ s₂).toFinset = s₁.toFinset ∪ s₂.toFinset := by
  cases s₁ with
  | empty => simp
  | range lo₁ hi₁ hle₁ =>
    cases s₂ with
    | empty => simp
    | range lo₂ hi₂ hle₂ =>
      simp only [Consecutive] at h
      have hle : lo₁ ≤ hi₂ := Fin.le_def.mpr (by
        have h1 : lo₁.1 ≤ hi₁.1 := hle₁
        have h2 : lo₂.1 ≤ hi₂.1 := hle₂
        omega)
      simp only [concat, hle, ↓reduceDIte, toFinset_range]
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union]
      constructor
      · intro ⟨hx1, hx2⟩
        by_cases hx : x.1 ≤ hi₁.1
        · exact Or.inl ⟨hx1, hx⟩
        · exact Or.inr ⟨Fin.le_def.mpr (by omega), hx2⟩
      · rintro (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩)
        · exact ⟨hx1, le_trans hx2 (Fin.le_def.mpr (by
            have : lo₂.1 ≤ hi₂.1 := hle₂; omega))⟩
        · exact ⟨le_trans (Fin.le_def.mpr (by
            have : lo₁.1 ≤ hi₁.1 := hle₁; omega)) hx1, hx2⟩

/-- Ordered 3-split of an interval `s` into `a₁, a₂, a₃`: their union is `s` and every element of
an earlier part is strictly less than every element of a later part. -/
def IsSplit3 (s a₁ a₂ a₃ : Interval n) : Prop :=
  a₁.toFinset ∪ a₂.toFinset ∪ a₃.toFinset = s.toFinset ∧
  (∀ x ∈ a₁.toFinset, ∀ y ∈ a₂.toFinset, x < y) ∧
  (∀ x ∈ a₂.toFinset, ∀ y ∈ a₃.toFinset, x < y) ∧
  (∀ x ∈ a₁.toFinset, ∀ y ∈ a₃.toFinset, x < y)

/-- In an ordered 3-split, the three parts are pairwise disjoint. -/
theorem IsSplit3.pairwise_disjoint {s a₁ a₂ a₃ : Interval n} (h : IsSplit3 s a₁ a₂ a₃) :
    Disjoint a₁.toFinset a₂.toFinset ∧
    Disjoint a₂.toFinset a₃.toFinset ∧
    Disjoint a₁.toFinset a₃.toFinset := by
  refine ⟨Finset.disjoint_left.mpr fun x h1 h2 => lt_irrefl x (h.2.1 x h1 x h2),
    Finset.disjoint_left.mpr fun x h1 h2 => lt_irrefl x (h.2.2.1 x h1 x h2),
    Finset.disjoint_left.mpr fun x h1 h2 => lt_irrefl x (h.2.2.2 x h1 x h2)⟩

/-- Intervals are order-convex: any index between two members of `s` belongs to `s`. -/
private theorem mem_toFinset_of_between {s : Interval n} {a b x : Fin n}
    (ha : a ∈ s.toFinset) (hb : b ∈ s.toFinset) (hax : a ≤ x) (hxb : x ≤ b) :
    x ∈ s.toFinset := by
  cases s with
  | empty => exact absurd ha (Finset.notMem_empty _)
  | range lo hi hle =>
    simp only [toFinset_range, Finset.mem_Icc] at ha hb ⊢
    exact ⟨le_trans ha.1 hax, le_trans hxb hb.2⟩

/-- If `a₁, a₂` are intervals with `a₁ < a₂` whose union is an interval `u`, then `a₁` and `a₂` are
consecutive and `concat a₁ a₂ = u`. -/
theorem consecutive_of_union_eq {a₁ a₂ s : Interval n}
    (hun : a₁.toFinset ∪ a₂.toFinset = s.toFinset)
    (hlt : ∀ x ∈ a₁.toFinset, ∀ y ∈ a₂.toFinset, x < y) :
    Consecutive a₁ a₂ ∧ concat a₁ a₂ = s := by
  cases a₁ with
  | empty =>
    simp only [toFinset_empty, Finset.empty_union] at hun
    exact ⟨trivial, toFinset_injective hun⟩
  | range lo₁ hi₁ hle₁ =>
    cases a₂ with
    | empty =>
      simp only [toFinset_empty, Finset.union_empty] at hun
      exact ⟨trivial, by rw [concat_empty_right]; exact toFinset_injective hun⟩
    | range lo₂ hi₂ hle₂ =>
      have h12 : hi₁ < lo₂ :=
        hlt hi₁ (Finset.right_mem_Icc.mpr hle₁) lo₂ (Finset.left_mem_Icc.mpr hle₂)
      have hcons : Consecutive (range lo₁ hi₁ hle₁) (range lo₂ hi₂ hle₂) := by
        simp only [Consecutive]
        by_contra hne
        have hlt_mid : hi₁.1 + 1 < lo₂.1 := by
          have : hi₁.1 < lo₂.1 := h12
          omega
        let mid : Fin n := ⟨hi₁.1 + 1, by omega⟩
        have hhi_in : hi₁ ∈ s.toFinset := by
          rw [← hun]; exact Finset.mem_union_left _ (Finset.right_mem_Icc.mpr hle₁)
        have hlo_in : lo₂ ∈ s.toFinset := by
          rw [← hun]; exact Finset.mem_union_right _ (Finset.left_mem_Icc.mpr hle₂)
        have hmid_in : mid ∈ s.toFinset :=
          mem_toFinset_of_between hhi_in hlo_in (Fin.le_def.mpr (by dsimp [mid]; omega))
            (Fin.le_def.mpr (by dsimp [mid]; omega))
        rw [← hun, Finset.mem_union] at hmid_in
        rcases hmid_in with hm | hm
        · have : mid.1 ≤ hi₁.1 := (Finset.mem_Icc.mp hm).2
          dsimp [mid] at this; omega
        · have : lo₂.1 ≤ mid.1 := (Finset.mem_Icc.mp hm).1
          dsimp [mid] at this; omega
      exact ⟨hcons, toFinset_injective ((toFinset_concat hcons).trans hun)⟩

/-- In an ordered 3-split `s = a₁ ∪ a₂ ∪ a₃`, `a₁` and `a₂` are consecutive (so `a₁ ∘ a₂` is a
valid interval), and `a₂` and `a₃` are consecutive. -/
theorem IsSplit3.consecutive_left {s a₁ a₂ a₃ : Interval n} (h : IsSplit3 s a₁ a₂ a₃) :
    Consecutive a₁ a₂ := by
  cases a₁ with
  | empty => trivial
  | range lo₁ hi₁ hle₁ =>
    cases a₂ with
    | empty => trivial
    | range lo₂ hi₂ hle₂ =>
      simp only [Consecutive]
      have h12 : hi₁ < lo₂ :=
        h.2.1 hi₁ (Finset.right_mem_Icc.mpr hle₁) lo₂ (Finset.left_mem_Icc.mpr hle₂)
      by_contra hne
      have hlt_mid : hi₁.1 + 1 < lo₂.1 := by have : hi₁.1 < lo₂.1 := h12; omega
      let mid : Fin n := ⟨hi₁.1 + 1, by omega⟩
      have hhi_in : hi₁ ∈ s.toFinset := by
        rw [← h.1]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.right_mem_Icc.mpr hle₁))
      have hlo_in : lo₂ ∈ s.toFinset := by
        rw [← h.1]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.left_mem_Icc.mpr hle₂))
      have hmid_in : mid ∈ s.toFinset :=
        mem_toFinset_of_between hhi_in hlo_in (Fin.le_def.mpr (by dsimp [mid]; omega))
          (Fin.le_def.mpr (by dsimp [mid]; omega))
      rw [← h.1, Finset.mem_union, Finset.mem_union] at hmid_in
      rcases hmid_in with (hm | hm) | hm
      · have : mid.1 ≤ hi₁.1 := (Finset.mem_Icc.mp hm).2; dsimp [mid] at this; omega
      · have : lo₂.1 ≤ mid.1 := (Finset.mem_Icc.mp hm).1; dsimp [mid] at this; omega
      · have : lo₂ < mid := h.2.2.1 lo₂ (Finset.left_mem_Icc.mpr hle₂) mid hm
        have : lo₂.1 < mid.1 := this
        dsimp [mid] at this; omega

/-- In an ordered 3-split `s = a₁ ∪ a₂ ∪ a₃`, `a₂` and `a₃` are consecutive. -/
theorem IsSplit3.consecutive_right {s a₁ a₂ a₃ : Interval n} (h : IsSplit3 s a₁ a₂ a₃) :
    Consecutive a₂ a₃ := by
  cases a₂ with
  | empty => trivial
  | range lo₂ hi₂ hle₂ =>
    cases a₃ with
    | empty => trivial
    | range lo₃ hi₃ hle₃ =>
      simp only [Consecutive]
      have h23 : hi₂ < lo₃ :=
        h.2.2.1 hi₂ (Finset.right_mem_Icc.mpr hle₂) lo₃ (Finset.left_mem_Icc.mpr hle₃)
      by_contra hne
      have hlt_mid : hi₂.1 + 1 < lo₃.1 := by have : hi₂.1 < lo₃.1 := h23; omega
      let mid : Fin n := ⟨hi₂.1 + 1, by omega⟩
      have hhi_in : hi₂ ∈ s.toFinset := by
        rw [← h.1]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.right_mem_Icc.mpr hle₂))
      have hlo_in : lo₃ ∈ s.toFinset := by
        rw [← h.1]; exact Finset.mem_union_right _ (Finset.left_mem_Icc.mpr hle₃)
      have hmid_in : mid ∈ s.toFinset :=
        mem_toFinset_of_between hhi_in hlo_in (Fin.le_def.mpr (by dsimp [mid]; omega))
          (Fin.le_def.mpr (by dsimp [mid]; omega))
      rw [← h.1, Finset.mem_union, Finset.mem_union] at hmid_in
      rcases hmid_in with (hm | hm) | hm
      · have hml : mid < lo₂ := h.2.1 mid hm lo₂ (Finset.left_mem_Icc.mpr hle₂)
        have hml' : mid.1 < lo₂.1 := hml
        have hlo_le : lo₂.1 ≤ hi₂.1 := hle₂
        dsimp [mid] at hml'; omega
      · have : mid.1 ≤ hi₂.1 := (Finset.mem_Icc.mp hm).2; dsimp [mid] at this; omega
      · have : lo₃.1 ≤ mid.1 := (Finset.mem_Icc.mp hm).1; dsimp [mid] at this; omega

/-- Splitting the middle part `a₂ = b₁ ∘ b₂` in an ordered 3-split allows merging left into
`(a₁ ∘ b₁, b₂, a₃)` as a valid ordered 3-split of `s`. -/
theorem IsSplit3.merge_left {s a₁ a₂ a₃ b₁ b₂ : Interval n} (h : IsSplit3 s a₁ a₂ a₃)
    (hcons : Consecutive b₁ b₂) (hcat : concat b₁ b₂ = a₂) :
    Consecutive a₁ b₁ ∧ IsSplit3 s (concat a₁ b₁) b₂ a₃ := by
  have hb_union : b₁.toFinset ∪ b₂.toFinset = a₂.toFinset := by
    rw [← hcat, toFinset_concat hcons]
  have hb_lt : ∀ x ∈ b₁.toFinset, ∀ y ∈ b₂.toFinset, x < y := by
    cases b₁ with
    | empty => simp
    | range lo₁ hi₁ hle₁ =>
      cases b₂ with
      | empty => simp
      | range lo₂ hi₂ hle₂ =>
        intro x hx y hy
        simp only [toFinset_range, Finset.mem_Icc] at hx hy
        simp only [Consecutive] at hcons
        have h1 : x.1 ≤ hi₁.1 := hx.2
        have h2 : lo₂.1 ≤ y.1 := hy.1
        exact Fin.lt_def.mpr (by omega)
  have h1b1 : ∀ x ∈ a₁.toFinset, ∀ y ∈ b₁.toFinset, x < y := fun x hx y hy =>
    h.2.1 x hx y (hb_union ▸ Finset.mem_union_left _ hy)
  have h1b2 : ∀ x ∈ a₁.toFinset, ∀ y ∈ b₂.toFinset, x < y := fun x hx y hy =>
    h.2.1 x hx y (hb_union ▸ Finset.mem_union_right _ hy)
  have hb13 : ∀ x ∈ b₁.toFinset, ∀ y ∈ a₃.toFinset, x < y := fun x hx y hy =>
    h.2.2.1 x (hb_union ▸ Finset.mem_union_left _ hx) y hy
  have hb23 : ∀ x ∈ b₂.toFinset, ∀ y ∈ a₃.toFinset, x < y := fun x hx y hy =>
    h.2.2.1 x (hb_union ▸ Finset.mem_union_right _ hx) y hy
  have hcons1 : Consecutive a₁ b₁ := by
    cases a₁ with
    | empty => trivial
    | range lo₁ hi₁ hle₁ =>
      cases b₁ with
      | empty => trivial
      | range lob hib hleb =>
        have hcons_a : Consecutive (range lo₁ hi₁ hle₁) a₂ := h.consecutive_left
        cases b₂ with
        | empty =>
          rw [concat_empty_right] at hcat
          rwa [hcat]
        | range lo₂ hi₂ hle₂ =>
          have hle : lob ≤ hi₂ := Fin.le_def.mpr (by
            have : lob.1 ≤ hib.1 := hleb
            have : lo₂.1 ≤ hi₂.1 := hle₂
            simp only [Consecutive] at hcons
            omega)
          have ha₂_eq : a₂ = range lob hi₂ hle := by
            rw [← hcat]; simp [concat, hle]
          rw [ha₂_eq] at hcons_a
          exact hcons_a
  refine ⟨hcons1, ?_, ?_, hb23, ?_⟩
  · rw [toFinset_concat hcons1, Finset.union_assoc a₁.toFinset, hb_union, h.1]
  · intro x hx y hy
    rw [toFinset_concat hcons1, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact h1b2 x hx y hy
    · exact hb_lt x hx y hy
  · intro x hx y hy
    rw [toFinset_concat hcons1, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact h.2.2.2 x hx y hy
    · exact hb13 x hx y hy

/-- Splitting the middle part `a₂ = b₁ ∘ b₂` in an ordered 3-split allows merging right into
`(a₁, b₁, b₂ ∘ a₃)` as a valid ordered 3-split of `s`. -/
theorem IsSplit3.merge_right {s a₁ a₂ a₃ b₁ b₂ : Interval n} (h : IsSplit3 s a₁ a₂ a₃)
    (hcons : Consecutive b₁ b₂) (hcat : concat b₁ b₂ = a₂) :
    Consecutive b₂ a₃ ∧ IsSplit3 s a₁ b₁ (concat b₂ a₃) := by
  have hb_union : b₁.toFinset ∪ b₂.toFinset = a₂.toFinset := by
    rw [← hcat, toFinset_concat hcons]
  have hb_lt : ∀ x ∈ b₁.toFinset, ∀ y ∈ b₂.toFinset, x < y := by
    cases b₁ with
    | empty => simp
    | range lo₁ hi₁ hle₁ =>
      cases b₂ with
      | empty => simp
      | range lo₂ hi₂ hle₂ =>
        intro x hx y hy
        simp only [toFinset_range, Finset.mem_Icc] at hx hy
        simp only [Consecutive] at hcons
        have h1 : x.1 ≤ hi₁.1 := hx.2
        have h2 : lo₂.1 ≤ y.1 := hy.1
        exact Fin.lt_def.mpr (by omega)
  have h1b1 : ∀ x ∈ a₁.toFinset, ∀ y ∈ b₁.toFinset, x < y := fun x hx y hy =>
    h.2.1 x hx y (hb_union ▸ Finset.mem_union_left _ hy)
  have h1b2 : ∀ x ∈ a₁.toFinset, ∀ y ∈ b₂.toFinset, x < y := fun x hx y hy =>
    h.2.1 x hx y (hb_union ▸ Finset.mem_union_right _ hy)
  have hb13 : ∀ x ∈ b₁.toFinset, ∀ y ∈ a₃.toFinset, x < y := fun x hx y hy =>
    h.2.2.1 x (hb_union ▸ Finset.mem_union_left _ hx) y hy
  have hb23 : ∀ x ∈ b₂.toFinset, ∀ y ∈ a₃.toFinset, x < y := fun x hx y hy =>
    h.2.2.1 x (hb_union ▸ Finset.mem_union_right _ hx) y hy
  have hcons3 : Consecutive b₂ a₃ := by
    cases a₃ with
    | empty => cases b₂ <;> trivial
    | range lo₃ hi₃ hle₃ =>
      cases b₂ with
      | empty => trivial
      | range lob hib hleb =>
        have hcons_a : Consecutive a₂ (range lo₃ hi₃ hle₃) := h.consecutive_right
        cases b₁ with
        | empty =>
          rw [concat_empty_left] at hcat
          rwa [hcat]
        | range lo₁ hi₁ hle₁ =>
          have hle : lo₁ ≤ hib := Fin.le_def.mpr (by
            have : lo₁.1 ≤ hi₁.1 := hle₁
            have : lob.1 ≤ hib.1 := hleb
            simp only [Consecutive] at hcons
            omega)
          have ha₂_eq : a₂ = range lo₁ hib hle := by
            rw [← hcat]; simp [concat, hle]
          rw [ha₂_eq] at hcons_a
          exact hcons_a
  refine ⟨hcons3, ?_, h1b1, ?_, ?_⟩
  · rw [toFinset_concat hcons3, ← Finset.union_assoc, Finset.union_assoc a₁.toFinset,
      hb_union, h.1]
  · intro x hx y hy
    rw [toFinset_concat hcons3, Finset.mem_union] at hy
    rcases hy with hy | hy
    · exact hb_lt x hx y hy
    · exact hb13 x hx y hy
  · intro x hx y hy
    rw [toFinset_concat hcons3, Finset.mem_union] at hy
    rcases hy with hy | hy
    · exact h1b2 x hx y hy
    · exact h.2.2.2 x hx y hy

end Interval

/-! ### Disjoint Interval Pairs `𝒯` -/

/-- An ordered pair of disjoint intervals in `Fin n` (Section 5, `𝒯`). -/
@[ext]
structure IntervalPair (n : ℕ) where
  /-- First interval. -/
  fst : Interval n
  /-- Second interval. -/
  snd : Interval n
  /-- The two intervals are disjoint. -/
  disjoint : Disjoint fst.toFinset snd.toFinset
  deriving DecidableEq

namespace IntervalPair

variable {n : ℕ}

/-- Linear order key on `IntervalPair n`. -/
def toKey (t : IntervalPair n) : ℕ :=
  t.fst.toKey * (n * n + n + 2) + t.snd.toKey

/-- `toKey` is injective. -/
theorem toKey_injective : Function.Injective (toKey (n := n)) := by
  intro a b h
  have hlt (s : Interval n) : s.toKey < n * n + n + 2 := by
    cases s with
    | empty => simp only [Interval.toKey]; omega
    | range lo hi _ =>
      simp only [Interval.toKey]
      have h1 : lo.1 < n := lo.2
      have h2 : hi.1 < n := hi.2
      nlinarith
  simp only [toKey] at h
  have h1 : a.fst.toKey = b.fst.toKey := by nlinarith [hlt a.snd, hlt b.snd]
  have h2 : a.snd.toKey = b.snd.toKey := by nlinarith
  exact IntervalPair.ext (Interval.toKey_injective h1) (Interval.toKey_injective h2)

/-- Linear order on `IntervalPair n`. -/
instance instLinearOrder : LinearOrder (IntervalPair n) :=
  LinearOrder.lift' toKey toKey_injective

/-- Equivalence with a subtype of `Interval n × Interval n`. -/
def equivSubtype : IntervalPair n ≃
    {p : Interval n × Interval n // Disjoint p.1.toFinset p.2.toFinset} where
  toFun t := ⟨(t.fst, t.snd), t.disjoint⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `IntervalPair n` is finite. -/
instance instFintype : Fintype (IntervalPair n) :=
  Fintype.ofEquiv _ equivSubtype.symm

/-- Cardinality bound `|IntervalPair n| ≤ (n + 1) ^ 4`. -/
theorem card_le (n : ℕ) : Fintype.card (IntervalPair n) ≤ (n + 1) ^ 4 := by
  rw [Fintype.card_congr equivSubtype]
  have h1 : Fintype.card {p : Interval n × Interval n // Disjoint p.1.toFinset p.2.toFinset} ≤
      Fintype.card (Interval n × Interval n) := Fintype.card_subtype_le _
  rw [Fintype.card_prod] at h1
  have h2 := Interval.card_le n
  calc Fintype.card {p : Interval n × Interval n // Disjoint p.1.toFinset p.2.toFinset}
      ≤ Fintype.card (Interval n) * Fintype.card (Interval n) := h1
    _ ≤ (n + 1) ^ 2 * (n + 1) ^ 2 := Nat.mul_le_mul h2 h2
    _ = (n + 1) ^ 4 := by ring

/-- The empty pair `(∅, ∅)`. -/
def empty : IntervalPair n := ⟨.empty, .empty, by simp⟩

/-- The full interval pair `([n], ∅)` (for `0 < n`; empty when `n = 0`). -/
def full (n : ℕ) : IntervalPair n :=
  if h : 0 < n then
    ⟨.range ⟨0, h⟩ ⟨n - 1, by omega⟩ (Fin.le_def.mpr (Nat.zero_le _)), .empty, by simp⟩
  else
    empty

/-- Underlying set `s₁ ∪ s₂ ⊆ Fin n`. -/
@[expose] def toFinset (t : IntervalPair n) : Finset (Fin n) :=
  t.fst.toFinset ∪ t.snd.toFinset

/-- `toFinset` of `empty` is `∅`. -/
@[simp] theorem toFinset_empty : (empty : IntervalPair n).toFinset = ∅ := by
  simp [empty, toFinset]

/-- `toFinset` of `full n` is `Finset.univ`. -/
@[simp] theorem toFinset_full (n : ℕ) : (full n).toFinset = Finset.univ := by
  by_cases h : 0 < n
  · ext x
    simp only [full, h, ↓reduceDIte, toFinset, Interval.toFinset_range, Interval.toFinset_empty,
      Finset.union_empty, Finset.mem_Icc, Finset.mem_univ, iff_true]
    exact ⟨Fin.le_def.mpr (Nat.zero_le _), Fin.le_def.mpr (by have := x.2; dsimp; omega)⟩
  · have hn : n = 0 := by omega
    subst hn
    ext x; exact x.elim0

/-- Length `l(t) = l(s₁) + l(s₂)`. -/
@[expose] def length (t : IntervalPair n) : ℕ := t.fst.length + t.snd.length

/-- `t.length = t.toFinset.card`. -/
theorem length_eq_card (t : IntervalPair n) : t.length = t.toFinset.card := by
  rw [length, toFinset, Finset.card_union_of_disjoint t.disjoint, Interval.length, Interval.length]

/-- Length of `empty` is `0`. -/
@[simp] theorem length_empty : (empty : IntervalPair n).length = 0 := by rfl

/-- Length of `full n` is `n`. -/
@[simp] theorem length_full (n : ℕ) : (full n).length = n := by
  rw [length_eq_card, toFinset_full, Finset.card_univ, Fintype.card_fin]

/-- Integer-scaled size measure `4 * L(t)`: `4 * l(t)` when both intervals are nonempty, and
`3 * l(t)` when at least one interval is empty. -/
@[expose] def scaledL (t : IntervalPair n) : ℕ :=
  if t.fst ≠ .empty ∧ t.snd ≠ .empty then 4 * t.length else 3 * t.length

/-- The real size measure `L(t)` (Section 5). -/
@[expose] noncomputable def sizeL (t : IntervalPair n) : ℝ := (t.scaledL : ℝ) / 4

/-- `scaledL t ≤ 4 * t.length`. -/
theorem scaledL_le (t : IntervalPair n) : t.scaledL ≤ 4 * t.length := by
  unfold scaledL
  split_ifs <;> omega

/-- `3 * t.length ≤ scaledL t`. -/
theorem three_mul_length_le_scaledL (t : IntervalPair n) : 3 * t.length ≤ t.scaledL := by
  unfold scaledL
  split_ifs <;> omega

/-- `L(t) = l(t)` when both intervals are nonempty. -/
theorem sizeL_of_both_nonempty {t : IntervalPair n} (h1 : t.fst ≠ .empty) (h2 : t.snd ≠ .empty) :
    t.sizeL = (t.length : ℝ) := by
  rw [sizeL, scaledL, ite_eq_left ⟨h1, h2⟩]
  push_cast
  ring

/-- `L(t) = 0.75 * l(t)` when either interval is empty. -/
theorem sizeL_of_one_empty {t : IntervalPair n} (h : t.fst = .empty ∨ t.snd = .empty) :
    t.sizeL = (3 / 4 : ℝ) * (t.length : ℝ) := by
  have hnot : ¬ (t.fst ≠ .empty ∧ t.snd ≠ .empty) := by tauto
  simp only [sizeL, scaledL, hnot, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- `L(t₁) ≤ (3 / 4) * L(t)` iff `4 * scaledL t₁ ≤ 3 * scaledL t`. -/
theorem sizeL_le_three_quarters_iff (t₁ t : IntervalPair n) :
    t₁.sizeL ≤ (3 / 4 : ℝ) * t.sizeL ↔ 4 * t₁.scaledL ≤ 3 * t.scaledL := by
  simp only [sizeL]
  constructor
  · intro h
    have : (4 * t₁.scaledL : ℝ) ≤ (3 * t.scaledL : ℝ) := by linarith
    exact_mod_cast this
  · intro h
    have : (4 * t₁.scaledL : ℝ) ≤ (3 * t.scaledL : ℝ) := by exact_mod_cast h
    linarith

/-- Pairwise consecutiveness for `t₁, t₂ ∈ 𝒯`: all four intervals are disjoint and `t₂` is
componentwise consecutive to `t₁`. -/
def Consecutive (t₁ t₂ : IntervalPair n) : Prop :=
  Disjoint t₁.toFinset t₂.toFinset ∧
  Interval.Consecutive t₁.fst t₂.fst ∧
  Interval.Consecutive t₁.snd t₂.snd

/-- Pairwise concatenation `t₁ ∘ t₂` of consecutive interval pairs. -/
def concat (t₁ t₂ : IntervalPair n) (h : Consecutive t₁ t₂) : IntervalPair n where
  fst := Interval.concat t₁.fst t₂.fst
  snd := Interval.concat t₁.snd t₂.snd
  disjoint := by
    rw [Interval.toFinset_concat h.2.1, Interval.toFinset_concat h.2.2]
    have hd := h.1
    rw [toFinset, toFinset, Finset.disjoint_union_left, Finset.disjoint_union_right,
      Finset.disjoint_union_right] at hd
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨t₁.disjoint, hd.1.2⟩, ⟨hd.2.1.symm, t₂.disjoint⟩⟩

/-- `toFinset` of `concat t₁ t₂ h` is `t₁.toFinset ∪ t₂.toFinset`. -/
theorem toFinset_concat {t₁ t₂ : IntervalPair n} (h : Consecutive t₁ t₂) :
    (concat t₁ t₂ h).toFinset = t₁.toFinset ∪ t₂.toFinset := by
  simp only [concat, toFinset, Interval.toFinset_concat h.2.1, Interval.toFinset_concat h.2.2]
  ext x; simp only [Finset.mem_union]; tauto

/-- `length` of `concat t₁ t₂ h` is `t₁.length + t₂.length`. -/
theorem length_concat {t₁ t₂ : IntervalPair n} (h : Consecutive t₁ t₂) :
    (concat t₁ t₂ h).length = t₁.length + t₂.length := by
  rw [length_eq_card, toFinset_concat, Finset.card_union_of_disjoint h.1,
    ← length_eq_card, ← length_eq_card]

/-- `{t₁, t₂}` is a **partition** of `t` if `t₁.toFinset, t₂.toFinset` are disjoint and have union
`t.toFinset`. -/
def IsPartition2 (t t₁ t₂ : IntervalPair n) : Prop :=
  Disjoint t₁.toFinset t₂.toFinset ∧ t₁.toFinset ∪ t₂.toFinset = t.toFinset

/-- `{t₁, t₂}` is a **proper partition** of `t` if `t = t₁ ∘ t₂` and `l(t₁), l(t₂) > 0`
(Section 5). -/
def IsProperPartition2 (t t₁ t₂ : IntervalPair n) : Prop :=
  ∃ h : Consecutive t₁ t₂, concat t₁ t₂ h = t ∧ 0 < t₁.length ∧ 0 < t₂.length

/-- `{t₁, t₂, t₃}` is a **partition** of `t` if `t₁.toFinset, t₂.toFinset, t₃.toFinset` are
pairwise disjoint and have union `t.toFinset` (Section 5). -/
@[expose] def IsPartition3 (t t₁ t₂ t₃ : IntervalPair n) : Prop :=
  Disjoint t₁.toFinset t₂.toFinset ∧
  Disjoint t₂.toFinset t₃.toFinset ∧
  Disjoint t₁.toFinset t₃.toFinset ∧
  t₁.toFinset ∪ t₂.toFinset ∪ t₃.toFinset = t.toFinset

/-- Ordered 3-concatenation `t = t₁ ∘ t₂ ∘ t₃` (componentwise ordered 3-splits). -/
def IsConcat3 (t t₁ t₂ t₃ : IntervalPair n) : Prop :=
  Interval.IsSplit3 t.fst t₁.fst t₂.fst t₃.fst ∧
  Interval.IsSplit3 t.snd t₁.snd t₂.snd t₃.snd

/-- An ordered 3-concatenation `t = t₁ ∘ t₂ ∘ t₃` is a 3-partition of `t`. -/
theorem IsConcat3.isPartition3 {t t₁ t₂ t₃ : IntervalPair n} (h : IsConcat3 t t₁ t₂ t₃) :
    IsPartition3 t t₁ t₂ t₃ := by
  have hd1 := h.1.pairwise_disjoint
  have hd2 := h.2.pairwise_disjoint
  have hsub1 : ∀ a ∈ ({t₁.fst, t₂.fst, t₃.fst} : Finset (Interval n)),
      a.toFinset ⊆ t.fst.toFinset := by
    intro a ha
    rw [← h.1.1]
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact Finset.subset_union_left.trans Finset.subset_union_left
    · exact Finset.subset_union_right.trans Finset.subset_union_left
    · exact Finset.subset_union_right
  have hsub2 : ∀ b ∈ ({t₁.snd, t₂.snd, t₃.snd} : Finset (Interval n)),
      b.toFinset ⊆ t.snd.toFinset := by
    intro b hb
    rw [← h.2.1]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
    · exact Finset.subset_union_left.trans Finset.subset_union_left
    · exact Finset.subset_union_right.trans Finset.subset_union_left
    · exact Finset.subset_union_right
  have hcross : ∀ a ∈ ({t₁.fst, t₂.fst, t₃.fst} : Finset (Interval n)),
      ∀ b ∈ ({t₁.snd, t₂.snd, t₃.snd} : Finset (Interval n)),
        Disjoint a.toFinset b.toFinset :=
    fun a ha b hb => t.disjoint.mono (hsub1 a ha) (hsub2 b hb)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [toFinset, toFinset, Finset.disjoint_union_left, Finset.disjoint_union_right,
      Finset.disjoint_union_right]
    exact ⟨⟨hd1.1, hcross t₁.fst (by simp) t₂.snd (by simp)⟩,
      ⟨(hcross t₂.fst (by simp) t₁.snd (by simp)).symm, hd2.1⟩⟩
  · rw [toFinset, toFinset, Finset.disjoint_union_left, Finset.disjoint_union_right,
      Finset.disjoint_union_right]
    exact ⟨⟨hd1.2.1, hcross t₂.fst (by simp) t₃.snd (by simp)⟩,
      ⟨(hcross t₃.fst (by simp) t₂.snd (by simp)).symm, hd2.2.1⟩⟩
  · rw [toFinset, toFinset, Finset.disjoint_union_left, Finset.disjoint_union_right,
      Finset.disjoint_union_right]
    exact ⟨⟨hd1.2.2, hcross t₁.fst (by simp) t₃.snd (by simp)⟩,
      ⟨(hcross t₃.fst (by simp) t₁.snd (by simp)).symm, hd2.2.2⟩⟩
  · simp only [toFinset]
    rw [← h.1.1, ← h.2.1]
    ext x; simp only [Finset.mem_union]; tauto

/-- Length additivity for a 3-partition. -/
theorem IsPartition3.length_eq {t t₁ t₂ t₃ : IntervalPair n} (h : IsPartition3 t t₁ t₂ t₃) :
    t₁.length + t₂.length + t₃.length = t.length := by
  rw [length_eq_card, length_eq_card, length_eq_card, length_eq_card, ← h.2.2.2]
  have hd12_3 : Disjoint (t₁.toFinset ∪ t₂.toFinset) t₃.toFinset :=
    Finset.disjoint_union_left.mpr ⟨h.2.2.1, h.2.1⟩
  rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint h.1]

/-- Sum of `A : Fin n → ℤ` over an interval `s`. -/
def intervalSum (A : Fin n → ℤ) (s : Interval n) : ℤ :=
  ∑ i ∈ s.toFinset, A i

/-- Sum of `A : Fin n → ℤ` over an interval pair `t = (s₁, s₂)`. -/
def pairSum (A : Fin n → ℤ) (t : IntervalPair n) : ℤ :=
  ∑ i ∈ t.toFinset, A i

/-- Explicit finset-sum formula for `pairSum`. -/
theorem pairSum_eq_sum (A : Fin n → ℤ) (t : IntervalPair n) :
    pairSum A t = ∑ i ∈ t.toFinset, A i := by rfl

/-- `pairSum A t = intervalSum A t.fst + intervalSum A t.snd`. -/
theorem pairSum_eq_add (A : Fin n → ℤ) (t : IntervalPair n) :
    pairSum A t = intervalSum A t.fst + intervalSum A t.snd := by
  rw [pairSum, toFinset, Finset.sum_union t.disjoint, intervalSum, intervalSum]

/-- `pairSum` is additive over pairwise concatenation. -/
theorem pairSum_concat (A : Fin n → ℤ) {t₁ t₂ : IntervalPair n} (h : Consecutive t₁ t₂) :
    pairSum A (concat t₁ t₂ h) = pairSum A t₁ + pairSum A t₂ := by
  rw [pairSum, toFinset_concat, Finset.sum_union h.1, pairSum, pairSum]

/-- `t ∈ ℬ_A`: `A` is balanced on `t` (`A(t) = 0`, Section 5). -/
@[expose] def IsBalanced (A : Fin n → ℤ) (t : IntervalPair n) : Prop :=
  pairSum A t = 0

/-- Sum characterization of `IsBalanced`. -/
theorem isBalanced_iff_sum_eq_zero (A : Fin n → ℤ) (t : IntervalPair n) :
    IsBalanced A t ↔ ∑ i ∈ t.toFinset, A i = 0 := by
  rw [IsBalanced, pairSum_eq_sum]

/-- The empty pair is always balanced. -/
@[simp] theorem isBalanced_empty (A : Fin n → ℤ) : IsBalanced A (empty : IntervalPair n) := by
  simp [IsBalanced, pairSum]

/-- If `A` takes values in `{1, -1}` and `t ∈ ℬ_A`, then `t.length` is even. -/
theorem even_length_of_isBalanced {A : Fin n → ℤ} (hA : ∀ i, A i = 1 ∨ A i = -1)
    {t : IntervalPair n} (hb : IsBalanced A t) : Even t.length := by
  rw [length_eq_card]
  have hmod : ∑ i ∈ t.toFinset, (A i + 1) = (t.toFinset.card : ℤ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : ∑ i ∈ t.toFinset, A i = 0 := hb
    linarith
  have heven : 2 ∣ ∑ i ∈ t.toFinset, (A i + 1) := by
    induction t.toFinset using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine dvd_add ?_ ih
      rcases hA a with h | h <;> simp [h]
  rw [hmod] at heven
  obtain ⟨k, hk⟩ := heven
  have hk_nn : 0 ≤ k := by linarith
  refine ⟨k.toNat, ?_⟩
  omega

/-- Valid 3-partitions `𝒫(t)` (Section 5): ordered triples `(t₁, t₂, t₃)` with `t₁ ≤ t₂ ≤ t₃`
forming a partition of `t` into even-length pairs with `L(tᵢ) ≤ 0.75 * L(t)`. -/
@[expose] noncomputable def validTriples (t : IntervalPair n) :
    Finset (IntervalPair n × IntervalPair n × IntervalPair n) := by
  classical
  exact Finset.univ.filter fun q =>
    q.1 ≤ q.2.1 ∧ q.2.1 ≤ q.2.2 ∧
    IsPartition3 t q.1 q.2.1 q.2.2 ∧
    Even q.1.length ∧ Even q.2.1.length ∧ Even q.2.2.length ∧
    4 * q.1.scaledL ≤ 3 * t.scaledL ∧
    4 * q.2.1.scaledL ≤ 3 * t.scaledL ∧
    4 * q.2.2.scaledL ≤ 3 * t.scaledL

/-- Every triple in `t.validTriples` forms a 3-partition of `t`. -/
theorem validTriples_isPartition3 {t : IntervalPair n}
    {q : IntervalPair n × IntervalPair n × IntervalPair n} (hq : q ∈ t.validTriples) :
    IsPartition3 t q.1 q.2.1 q.2.2 := by
  classical
  simp only [validTriples, Finset.mem_filter, Finset.mem_univ, true_and] at hq
  exact hq.2.2.1

/-- Every triple in `t.validTriples` satisfies the `3/4`-measure bound on all three parts. -/
theorem validTriples_scaledL_le_three_quarters {t : IntervalPair n}
    {q : IntervalPair n × IntervalPair n × IntervalPair n} (hq : q ∈ t.validTriples) :
    4 * q.1.scaledL ≤ 3 * t.scaledL ∧
    4 * q.2.1.scaledL ≤ 3 * t.scaledL ∧
    4 * q.2.2.scaledL ≤ 3 * t.scaledL := by
  classical
  simp only [validTriples, Finset.mem_filter, Finset.mem_univ, true_and] at hq
  exact ⟨hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2⟩

end IntervalPair

/-! ### Section 5.5: Balanced Interval-Pair Partition Lemmas -/

section BalancedPartitionProofs

variable {n : ℕ}

/-- Discrete intermediate value theorem for `{1, -1}`-valued prefix sums on an interval `[lo, hi]`:
if `A(lo) = 1` and `A([lo, hi]) < 0`, there is `j' ∈ [lo, hi)` with `A([lo, j']) = 0`. -/
private theorem exists_balanced_prefix_of_pos_neg {A : Fin n → ℤ}
    (hA : ∀ i, A i = 1 ∨ A i = -1) {lo hi : Fin n} (hle : lo ≤ hi)
    (hfirst : A lo = 1) (hsum : IntervalPair.intervalSum A (.range lo hi hle) < 0) :
    ∃ (j' : Fin n) (h1 : lo ≤ j') (_ : j' < hi),
      IntervalPair.intervalSum A (.range lo j' h1) = 0 := by
  have hprefix : ∀ k : ℕ, (hk : lo.1 + k ≤ hi.1) →
      IntervalPair.intervalSum A (.range lo ⟨lo.1 +
        k, by omega⟩ (Fin.le_def.mpr (by dsimp; omega))) ≤ 0 →
      ∃ m ≤ k, ∃ (hm : lo.1 + m ≤ hi.1),
        IntervalPair.intervalSum A
          (.range lo ⟨lo.1 + m, by omega⟩ (Fin.le_def.mpr (by dsimp; omega))) = 0 := by
    intro k
    induction k with
    | zero =>
      intro _ hle0
      have hval : IntervalPair.intervalSum A (.range lo ⟨lo.1 + 0, by omega⟩ (by simp)) = A lo := by
        simp [IntervalPair.intervalSum, Interval.toFinset]
      omega
    | succ k ih =>
      intro hk hle0
      have hk' : lo.1 + k ≤ hi.1 := by omega
      let cur : Fin n := ⟨lo.1 + (k + 1), by omega⟩
      let prev : Fin n := ⟨lo.1 + k, by omega⟩
      have hsplit : Finset.Icc lo cur = insert cur (Finset.Icc lo prev) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert, Fin.le_def, Fin.ext_iff, cur, prev]
        omega
      have hnotmem : cur ∉ Finset.Icc lo prev := by
        simp only [Finset.mem_Icc, Fin.le_def, cur, prev]
        omega
      have hstep :
          IntervalPair.intervalSum A (.range lo cur (Fin.le_def.mpr (by dsimp [cur]; omega))) =
          IntervalPair.intervalSum A (.range lo prev (Fin.le_def.mpr (by dsimp [prev]; omega))) +
            A cur := by
        simp only [IntervalPair.intervalSum, Interval.toFinset_range, hsplit,
          Finset.sum_insert hnotmem]
        ring
      by_cases hprev : IntervalPair.intervalSum A
          (.range lo prev (Fin.le_def.mpr (by dsimp [prev]; omega))) ≤ 0
      · obtain ⟨m, hm, hm', h0⟩ := ih hk' hprev
        exact ⟨m, by omega, hm', h0⟩
      · have hprev_pos : 1 ≤ IntervalPair.intervalSum A
            (.range lo prev (Fin.le_def.mpr (by dsimp [prev]; omega))) := by omega
        have hcur : A cur = 1 ∨ A cur = -1 := hA cur
        have hle0' : IntervalPair.intervalSum A
            (.range lo cur (Fin.le_def.mpr (by dsimp [cur]; omega))) ≤ 0 := hle0
        have hzero : IntervalPair.intervalSum A
            (.range lo cur (Fin.le_def.mpr (by dsimp [cur]; omega))) = 0 := by
          rcases hcur with h | h <;> omega
        exact ⟨k + 1, le_rfl, hk, hzero⟩
  have hdiff : lo.1 + (hi.1 - lo.1) = hi.1 := by
    have : lo.1 ≤ hi.1 := hle; omega
  have hsum' : IntervalPair.intervalSum A
      (.range lo ⟨lo.1 + (hi.1 - lo.1), by omega⟩ (Fin.le_def.mpr (by dsimp; omega))) ≤ 0 := by
    have hEq : (⟨lo.1 + (hi.1 - lo.1), by omega⟩ : Fin n) = hi := Fin.ext hdiff
    convert le_of_lt hsum using 2
    simp [hEq]
  obtain ⟨m, hm, hm', h0⟩ := hprefix (hi.1 - lo.1) (by omega) hsum'
  let j' : Fin n := ⟨lo.1 + m, by omega⟩
  have hj'_lt : j' < hi := by
    by_contra hge
    have hEq : j' = hi := Fin.ext (by
      have : hi.1 ≤ j'.1 := not_lt.mp hge
      dsimp [j'] at this ⊢; omega)
    have : IntervalPair.intervalSum A (.range lo hi hle) = 0 := by
      convert h0 using 2; simp [j', hEq]
    omega
  exact ⟨j', Fin.le_def.mpr (by dsimp [j']; omega), hj'_lt, h0⟩

/-- Helper for Lemma 5.5 when `A(s₁) < 0` and `A(s₂) > 0`. -/
private theorem lemma_5_5_neg_pos {A : Fin n → ℤ} (hA : ∀ i, A i = 1 ∨ A i = -1)
    {t : IntervalPair n} (hb : IntervalPair.IsBalanced A t)
    {lo₁ hi₁ lo₂ hi₂ : Fin n} (hle₁ : lo₁ ≤ hi₁) (hle₂ : lo₂ ≤ hi₂)
    (hfst : t.fst = .range lo₁ hi₁ hle₁) (hsnd : t.snd = .range lo₂ hi₂ hle₂)
    (hlen : 2 < t.length)
    (h1neg : IntervalPair.intervalSum A t.fst < 0)
    (h2pos : 0 < IntervalPair.intervalSum A t.snd) :
    ∃ t₁ t₂ : IntervalPair n,
      IntervalPair.IsBalanced A t₁ ∧ IntervalPair.IsBalanced A t₂ ∧
      IntervalPair.IsProperPartition2 t t₁ t₂ := by
  by_cases hne : A lo₁ ≠ A lo₂
  · -- Subcase A(i₁) ≠ A(i₂): peel off ([i₁, i₁], [i₂, i₂])
    have hsum12 : A lo₁ + A lo₂ = 0 := by
      rcases hA lo₁ with h1 | h1 <;> rcases hA lo₂ with h2 | h2 <;> omega
    let s1a : Interval n := .range lo₁ lo₁ le_rfl
    let s2a : Interval n := .range lo₂ lo₂ le_rfl
    let s1b : Interval n :=
      if h : lo₁ < hi₁ then .range ⟨lo₁.1 + 1, by omega⟩ hi₁ (Fin.le_def.mpr (by
        have : lo₁.1 < hi₁.1 := h; dsimp; omega)) else .empty
    let s2b : Interval n :=
      if h : lo₂ < hi₂ then .range ⟨lo₂.1 + 1, by omega⟩ hi₂ (Fin.le_def.mpr (by
        have : lo₂.1 < hi₂.1 := h; dsimp; omega)) else .empty
    have hc1 : Interval.Consecutive s1a s1b := by
      dsimp [s1a, s1b]; split_ifs <;> simp [Interval.Consecutive]
    have hc2 : Interval.Consecutive s2a s2b := by
      dsimp [s2a, s2b]; split_ifs <;> simp [Interval.Consecutive]
    have hcat1 : Interval.concat s1a s1b = t.fst := by
      rw [hfst]; dsimp [s1a, s1b]
      split_ifs with h
      · simp [Interval.concat, hle₁]
      · have hEq : lo₁ = hi₁ := le_antisymm hle₁ (not_lt.mp h)
        subst hEq; simp
    have hcat2 : Interval.concat s2a s2b = t.snd := by
      rw [hsnd]; dsimp [s2a, s2b]
      split_ifs with h
      · simp [Interval.concat, hle₂]
      · have hEq : lo₂ = hi₂ := le_antisymm hle₂ (not_lt.mp h)
        subst hEq; simp
    have hs1a_sub : s1a.toFinset ⊆ t.fst.toFinset := by
      rw [← hcat1, Interval.toFinset_concat hc1]; exact Finset.subset_union_left
    have hs1b_sub : s1b.toFinset ⊆ t.fst.toFinset := by
      rw [← hcat1, Interval.toFinset_concat hc1]; exact Finset.subset_union_right
    have hs2a_sub : s2a.toFinset ⊆ t.snd.toFinset := by
      rw [← hcat2, Interval.toFinset_concat hc2]; exact Finset.subset_union_left
    have hs2b_sub : s2b.toFinset ⊆ t.snd.toFinset := by
      rw [← hcat2, Interval.toFinset_concat hc2]; exact Finset.subset_union_right
    let t₁ : IntervalPair n := ⟨s1a, s2a, t.disjoint.mono hs1a_sub hs2a_sub⟩
    let t₂ : IntervalPair n := ⟨s1b, s2b, t.disjoint.mono hs1b_sub hs2b_sub⟩
    have hcons : IntervalPair.Consecutive t₁ t₂ := by
      refine ⟨?_, hc1, hc2⟩
      rw [IntervalPair.toFinset, IntervalPair.toFinset]
      dsimp only [t₁, t₂]
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨hc1.disjoint, t.disjoint.mono hs1a_sub hs2b_sub⟩,
        ⟨(t.disjoint.mono hs1b_sub hs2a_sub).symm, hc2.disjoint⟩⟩
    have hcat : IntervalPair.concat t₁ t₂ hcons = t :=
      IntervalPair.ext hcat1 hcat2
    have hbal1 : IntervalPair.IsBalanced A t₁ := by
      rw [IntervalPair.IsBalanced, IntervalPair.pairSum_eq_add]
      simp [t₁, s1a, s2a, IntervalPair.intervalSum, hsum12]
    have hbal2 : IntervalPair.IsBalanced A t₂ := by
      have := IntervalPair.pairSum_concat A hcons
      rw [hcat] at this
      have hb' : IntervalPair.pairSum A t = 0 := hb
      have hb1' : IntervalPair.pairSum A t₁ = 0 := hbal1
      rw [IntervalPair.IsBalanced]; linarith
    have hlen1 : t₁.length = 2 := by simp [IntervalPair.length, t₁, s1a, s2a]
    have hlen2 : 0 < t₂.length := by
      have := IntervalPair.length_concat hcons
      rw [hcat, hlen1] at this; omega
    exact ⟨t₁, t₂, hbal1, hbal2, hcons, hcat, by omega, hlen2⟩
  · -- Subcase A(i₁) = A(i₂)
    push Not at hne
    rcases hA lo₁ with hpos1 | hneg1
    · -- Both +1: find balanced prefix in s₁
      rw [hfst] at h1neg
      obtain ⟨j', hj1, hj2, hj0⟩ := exists_balanced_prefix_of_pos_neg hA hle₁ hpos1 h1neg
      let s1a : Interval n := .range lo₁ j' hj1
      let s1b : Interval n := .range ⟨j'.1 + 1, by omega⟩ hi₁ (Fin.le_def.mpr (by
        have : j'.1 < hi₁.1 := hj2; dsimp; omega))
      have hc1 : Interval.Consecutive s1a s1b := rfl
      have hcat1 : Interval.concat s1a s1b = t.fst := by
        rw [hfst]; simp [s1a, s1b, Interval.concat, hle₁]
      have hs1a_sub : s1a.toFinset ⊆ t.fst.toFinset := by
        rw [← hcat1, Interval.toFinset_concat hc1]; exact Finset.subset_union_left
      have hs1b_sub : s1b.toFinset ⊆ t.fst.toFinset := by
        rw [← hcat1, Interval.toFinset_concat hc1]; exact Finset.subset_union_right
      let t₁ : IntervalPair n := ⟨s1a, .empty, by simp⟩
      let t₂ : IntervalPair n := ⟨s1b, t.snd, t.disjoint.mono hs1b_sub Finset.Subset.rfl⟩
      have hcons : IntervalPair.Consecutive t₁ t₂ := by
        refine ⟨?_, hc1, trivial⟩
        simp only [IntervalPair.toFinset, t₁, t₂, Interval.toFinset_empty, Finset.union_empty,
          Finset.disjoint_union_right]
        exact ⟨hc1.disjoint, t.disjoint.mono hs1a_sub Finset.Subset.rfl⟩
      have hcat : IntervalPair.concat t₁ t₂ hcons = t :=
        IntervalPair.ext hcat1 (Interval.concat_empty_left _)
      have hbal1 : IntervalPair.IsBalanced A t₁ := by
        rw [IntervalPair.IsBalanced, IntervalPair.pairSum_eq_add]
        simp only [t₁, IntervalPair.intervalSum, Interval.toFinset_empty, Finset.sum_empty,
          add_zero]
        exact hj0
      have hbal2 : IntervalPair.IsBalanced A t₂ := by
        have := IntervalPair.pairSum_concat A hcons
        rw [hcat] at this
        have hb' : IntervalPair.pairSum A t = 0 := hb
        have hb1' : IntervalPair.pairSum A t₁ = 0 := hbal1
        rw [IntervalPair.IsBalanced]; linarith
      refine ⟨t₁, t₂, hbal1, hbal2, hcons, hcat, ?_, ?_⟩
      · simp [IntervalPair.length, t₁, s1a]
      · simp [IntervalPair.length, t₂, s1b]
    · -- Both -1: apply discrete IVT to (-A) on s₂
      have hAneg : ∀ i, (-A i) = 1 ∨ (-A i) = -1 := fun i => by
        rcases hA i with h | h <;> [right; left] <;> omega
      have hfirst2 : (-A) lo₂ = 1 := by simp [← hne, hneg1]
      have hsum2 : IntervalPair.intervalSum (fun i => -A i) (.range lo₂ hi₂ hle₂) < 0 := by
        simp only [IntervalPair.intervalSum, Finset.sum_neg_distrib]
        rw [hsnd] at h2pos
        simp only [IntervalPair.intervalSum] at h2pos
        linarith
      obtain ⟨j', hj1, hj2, hj0⟩ := exists_balanced_prefix_of_pos_neg hAneg hle₂ hfirst2 hsum2
      have hj0' : IntervalPair.intervalSum A (.range lo₂ j' hj1) = 0 := by
        simp only [IntervalPair.intervalSum, Finset.sum_neg_distrib] at hj0
        simp only [IntervalPair.intervalSum]; linarith
      let s2a : Interval n := .range lo₂ j' hj1
      let s2b : Interval n := .range ⟨j'.1 + 1, by omega⟩ hi₂ (Fin.le_def.mpr (by
        have : j'.1 < hi₂.1 := hj2; dsimp; omega))
      have hc2 : Interval.Consecutive s2a s2b := rfl
      have hcat2 : Interval.concat s2a s2b = t.snd := by
        rw [hsnd]; simp [s2a, s2b, Interval.concat, hle₂]
      have hs2a_sub : s2a.toFinset ⊆ t.snd.toFinset := by
        rw [← hcat2, Interval.toFinset_concat hc2]; exact Finset.subset_union_left
      have hs2b_sub : s2b.toFinset ⊆ t.snd.toFinset := by
        rw [← hcat2, Interval.toFinset_concat hc2]; exact Finset.subset_union_right
      let t₁ : IntervalPair n := ⟨.empty, s2a, by simp⟩
      let t₂ : IntervalPair n := ⟨t.fst, s2b, t.disjoint.mono Finset.Subset.rfl hs2b_sub⟩
      have hcons : IntervalPair.Consecutive t₁ t₂ := by
        refine ⟨?_, trivial, hc2⟩
        simp only [IntervalPair.toFinset, t₁, t₂, Interval.toFinset_empty, Finset.empty_union,
          Finset.disjoint_union_right]
        exact ⟨(t.disjoint.mono Finset.Subset.rfl hs2a_sub).symm, hc2.disjoint⟩
      have hcat : IntervalPair.concat t₁ t₂ hcons = t :=
        IntervalPair.ext (Interval.concat_empty_left _) hcat2
      have hbal1 : IntervalPair.IsBalanced A t₁ := by
        rw [IntervalPair.IsBalanced, IntervalPair.pairSum_eq_add]
        simp only [t₁, IntervalPair.intervalSum, Interval.toFinset_empty, Finset.sum_empty,
          zero_add]
        exact hj0'
      have hbal2 : IntervalPair.IsBalanced A t₂ := by
        have := IntervalPair.pairSum_concat A hcons
        rw [hcat] at this
        have hb' : IntervalPair.pairSum A t = 0 := hb
        have hb1' : IntervalPair.pairSum A t₁ = 0 := hbal1
        rw [IntervalPair.IsBalanced]; linarith
      refine ⟨t₁, t₂, hbal1, hbal2, hcons, hcat, ?_, ?_⟩
      · simp [IntervalPair.length, t₁, s2a]
      · simp [IntervalPair.length, t₂, s2b]

/-- **Lemma 5.5**: Let `A : Fin n → {1, -1}`, and let `t = (s₁, s₂) ∈ ℬ_A` satisfy `l(t) > 2` and
`l(s₁), l(s₂) > 0`. Then there exist `t₁, t₂ ∈ ℬ_A` forming a proper partition of `t`. -/
theorem lemma_5_5 {A : Fin n → ℤ} (hA : ∀ i, A i = 1 ∨ A i = -1)
    {t : IntervalPair n} (hb : IntervalPair.IsBalanced A t)
    (hlen : 2 < t.length) (h1 : 0 < t.fst.length) (h2 : 0 < t.snd.length) :
    ∃ t₁ t₂ : IntervalPair n,
      IntervalPair.IsBalanced A t₁ ∧ IntervalPair.IsBalanced A t₂ ∧
      IntervalPair.IsProperPartition2 t t₁ t₂ := by
  have h1ne : t.fst ≠ .empty := (Interval.length_pos_iff _).mp h1
  have h2ne : t.snd ≠ .empty := (Interval.length_pos_iff _).mp h2
  cases hfst : t.fst with
  | empty => exact absurd hfst h1ne
  | range lo₁ hi₁ hle₁ =>
    cases hsnd : t.snd with
    | empty => exact absurd hsnd h2ne
    | range lo₂ hi₂ hle₂ =>
      have hsum : IntervalPair.intervalSum A t.fst + IntervalPair.intervalSum A t.snd = 0 := by
        rw [← IntervalPair.pairSum_eq_add]; exact hb
      rcases lt_trichotomy (IntervalPair.intervalSum A t.fst) 0 with hlt | heq | hgt
      · exact lemma_5_5_neg_pos hA hb hle₁ hle₂ hfst hsnd hlen hlt (by linarith)
      · -- Both intervals already have sum 0
        have h2zero : IntervalPair.intervalSum A t.snd = 0 := by linarith
        let t₁ : IntervalPair n := ⟨t.fst, .empty, by simp⟩
        let t₂ : IntervalPair n := ⟨.empty, t.snd, by simp⟩
        have hcons : IntervalPair.Consecutive t₁ t₂ := by
          refine ⟨?_, ?_, trivial⟩
          · simp [IntervalPair.toFinset, t₁, t₂, t.disjoint]
          · dsimp only [t₁, t₂]; cases t.fst <;> trivial
        have hcat : IntervalPair.concat t₁ t₂ hcons = t :=
          IntervalPair.ext (Interval.concat_empty_right _) (Interval.concat_empty_left _)
        refine ⟨t₁, t₂, ?_, ?_, hcons, hcat, ?_, ?_⟩
        · rw [IntervalPair.IsBalanced, IntervalPair.pairSum_eq_add]
          simp only [t₁, IntervalPair.intervalSum, Interval.toFinset_empty, Finset.sum_empty,
            add_zero]
          exact heq
        · rw [IntervalPair.IsBalanced, IntervalPair.pairSum_eq_add]
          simp only [t₂, IntervalPair.intervalSum, Interval.toFinset_empty, Finset.sum_empty,
            zero_add]
          exact h2zero
        · simpa [IntervalPair.length, t₁] using h1
        · simpa [IntervalPair.length, t₂] using h2
      · -- Symmetric case A(s₁) > 0, A(s₂) < 0: negate A
        have hAneg : ∀ i, (-A i) = 1 ∨ (-A i) = -1 := fun i => by
          rcases hA i with h | h <;> [right; left] <;> omega
        have hbneg : IntervalPair.IsBalanced (fun i => -A i) t := by
          rw [IntervalPair.IsBalanced, IntervalPair.pairSum, Finset.sum_neg_distrib]
          have : IntervalPair.pairSum A t = 0 := hb
          rw [IntervalPair.pairSum] at this; linarith
        have h1neg : IntervalPair.intervalSum (fun i => -A i) t.fst < 0 := by
          simp only [IntervalPair.intervalSum, Finset.sum_neg_distrib] at *
          linarith
        have h2pos : 0 < IntervalPair.intervalSum (fun i => -A i) t.snd := by
          simp only [IntervalPair.intervalSum, Finset.sum_neg_distrib] at *
          linarith
        obtain ⟨t₁, t₂, hb1, hb2, hpp⟩ :=
          lemma_5_5_neg_pos hAneg hbneg hle₁ hle₂ hfst hsnd hlen h1neg h2pos
        refine ⟨t₁, t₂, ?_, ?_, hpp⟩
        · rw [IntervalPair.IsBalanced, IntervalPair.pairSum] at hb1 ⊢
          rw [Finset.sum_neg_distrib] at hb1; linarith
        · rw [IntervalPair.IsBalanced, IntervalPair.pairSum] at hb2 ⊢
          rw [Finset.sum_neg_distrib] at hb2; linarith

/-- **Claim 5.7**: Single shrinking step for a balanced 3-concatenation `t = t₁' ∘ t₂' ∘ t₃'`. -/
theorem claim_5_7 {A : Fin n → ℤ} (hA : ∀ i, A i = 1 ∨ A i = -1)
    {t t₁' t₂' t₃' : IntervalPair n}
    (hb1 : IntervalPair.IsBalanced A t₁') (hb2 : IntervalPair.IsBalanced A t₂')
    (hb3 : IntervalPair.IsBalanced A t₃')
    (hcat : IntervalPair.IsConcat3 t t₁' t₂' t₃')
    (hl1 : 2 * t₁'.length ≤ t.length) (hl3 : 2 * t₃'.length ≤ t.length)
    (hfst : 0 < t₂'.fst.length) (hsnd : 0 < t₂'.snd.length) (hl2 : 2 < t₂'.length) :
    ∃ t₁'' t₂'' t₃'' : IntervalPair n,
      IntervalPair.IsBalanced A t₁'' ∧ IntervalPair.IsBalanced A t₂'' ∧
      IntervalPair.IsBalanced A t₃'' ∧
      IntervalPair.IsConcat3 t t₁'' t₂'' t₃'' ∧
      2 * t₁''.length ≤ t.length ∧ 2 * t₃''.length ≤ t.length ∧
      t₂''.length < t₂'.length := by
  obtain ⟨u₁, u₃, hbu1, hbu3, hcons_u, hcat_u, hu1_pos, hu3_pos⟩ :=
    lemma_5_5 hA hb2 hl2 hfst hsnd
  have hlen_u : u₁.length + u₃.length = t₂'.length := by
    rw [← IntervalPair.length_concat hcons_u, hcat_u]
  have hlen_t : t₁'.length + t₂'.length + t₃'.length = t.length :=
    hcat.isPartition3.length_eq
  by_cases hleft : 2 * (t₁'.length + u₁.length) ≤ t.length
  · -- Merge u₁ into t₁'
    have hm1 := hcat.1.merge_left hcons_u.2.1 (congrArg IntervalPair.fst hcat_u)
    have hm2 := hcat.2.merge_left hcons_u.2.2 (congrArg IntervalPair.snd hcat_u)
    have hdisj1u1 : Disjoint t₁'.toFinset u₁.toFinset := by
      have hu1_sub : u₁.toFinset ⊆ t₂'.toFinset := by
        rw [← hcat_u, IntervalPair.toFinset_concat hcons_u]; exact Finset.subset_union_left
      exact hcat.isPartition3.1.mono_right hu1_sub
    have hcons1 : IntervalPair.Consecutive t₁' u₁ := ⟨hdisj1u1, hm1.1, hm2.1⟩
    let t₁'' := IntervalPair.concat t₁' u₁ hcons1
    refine ⟨t₁'', u₃, t₃', ?_, hbu3, hb3, ⟨hm1.2, hm2.2⟩, ?_, hl3, by omega⟩
    · rw [IntervalPair.IsBalanced, IntervalPair.pairSum_concat A hcons1]
      have h1 : IntervalPair.pairSum A t₁' = 0 := hb1
      have h2 : IntervalPair.pairSum A u₁ = 0 := hbu1
      linarith
    · rw [IntervalPair.length_concat hcons1]; exact hleft
  · -- Merge u₃ into t₃'
    have hright : 2 * (u₃.length + t₃'.length) ≤ t.length := by omega
    have hm1 := hcat.1.merge_right hcons_u.2.1 (congrArg IntervalPair.fst hcat_u)
    have hm2 := hcat.2.merge_right hcons_u.2.2 (congrArg IntervalPair.snd hcat_u)
    have hdisju33 : Disjoint u₃.toFinset t₃'.toFinset := by
      have hu3_sub : u₃.toFinset ⊆ t₂'.toFinset := by
        rw [← hcat_u, IntervalPair.toFinset_concat hcons_u]; exact Finset.subset_union_right
      exact hcat.isPartition3.2.1.mono_left hu3_sub
    have hcons3 : IntervalPair.Consecutive u₃ t₃' := ⟨hdisju33, hm1.1, hm2.1⟩
    let t₃'' := IntervalPair.concat u₃ t₃' hcons3
    refine ⟨t₁', u₁, t₃'', hb1, hbu1, ?_, ⟨hm1.2, hm2.2⟩, hl1, ?_, by omega⟩
    · rw [IntervalPair.IsBalanced, IntervalPair.pairSum_concat A hcons3]
      have h1 : IntervalPair.pairSum A u₃ = 0 := hbu3
      have h2 : IntervalPair.pairSum A t₃' = 0 := hb3
      linarith
    · rw [IntervalPair.length_concat hcons3]; exact hright

/-- **Lemma 5.6**: Let `A : Fin n → {1, -1}` and `t = (s₁, s₂) ∈ ℬ_A` with `l(t) > 2` and
`l(s₁), l(s₂) > 0`. Then there exist `t₁, t₂, t₃ ∈ ℬ_A` forming a partition of `t` with
`L(t₁), L(t₃) ≤ 0.5 * L(t)`, `L(t₂) ≤ 0.75 * L(t)`, and `l(t₂) ≤ max (l(s₁)) (l(s₂))`. -/
theorem lemma_5_6 {A : Fin n → ℤ} (hA : ∀ i, A i = 1 ∨ A i = -1)
    {t : IntervalPair n} (hb : IntervalPair.IsBalanced A t)
    (hlen : 2 < t.length) (h1 : 0 < t.fst.length) (h2 : 0 < t.snd.length) :
    ∃ t₁ t₂ t₃ : IntervalPair n,
      IntervalPair.IsBalanced A t₁ ∧ IntervalPair.IsBalanced A t₂ ∧
      IntervalPair.IsBalanced A t₃ ∧
      IntervalPair.IsPartition3 t t₁ t₂ t₃ ∧
      t₁.sizeL ≤ (1 / 2 : ℝ) * t.sizeL ∧
      t₃.sizeL ≤ (1 / 2 : ℝ) * t.sizeL ∧
      t₂.sizeL ≤ (3 / 4 : ℝ) * t.sizeL ∧
      t₂.length ≤ max t.fst.length t.snd.length := by
  have h1ne : t.fst ≠ .empty := (Interval.length_pos_iff _).mp h1
  have h2ne : t.snd ≠ .empty := (Interval.length_pos_iff _).mp h2
  have hLt : t.sizeL = (t.length : ℝ) := IntervalPair.sizeL_of_both_nonempty h1ne h2ne
  have heven_t : Even t.length := IntervalPair.even_length_of_isBalanced hA hb
  have hlen4 : 4 ≤ t.length := by obtain ⟨k, hk⟩ := heven_t; omega
  have hiter : ∀ k : ℕ, ∀ t₁' t₂' t₃' : IntervalPair n,
      t₂'.length = k →
      IntervalPair.IsBalanced A t₁' → IntervalPair.IsBalanced A t₂' →
      IntervalPair.IsBalanced A t₃' →
      IntervalPair.IsConcat3 t t₁' t₂' t₃' →
      2 * t₁'.length ≤ t.length → 2 * t₃'.length ≤ t.length →
      ∃ t₁ t₂ t₃ : IntervalPair n,
        IntervalPair.IsBalanced A t₁ ∧ IntervalPair.IsBalanced A t₂ ∧
        IntervalPair.IsBalanced A t₃ ∧
        IntervalPair.IsConcat3 t t₁ t₂ t₃ ∧
        2 * t₁.length ≤ t.length ∧ 2 * t₃.length ≤ t.length ∧
        (t₂.length ≤ 2 ∨ t₂.fst = .empty ∨ t₂.snd = .empty) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro t₁' t₂' t₃' hk hb1 hb2 hb3 hcat hl1 hl3
      by_cases hstop : t₂'.length ≤ 2 ∨ t₂'.fst = .empty ∨ t₂'.snd = .empty
      · exact ⟨t₁', t₂', t₃', hb1, hb2, hb3, hcat, hl1, hl3, hstop⟩
      · push Not at hstop
        obtain ⟨hgt2, hfne, hsne⟩ := hstop
        obtain ⟨u₁, u₂, u₃, hbu1, hbu2, hbu3, hcat', hu1, hu3, hlt⟩ :=
          claim_5_7 hA hb1 hb2 hb3 hcat hl1 hl3
            ((Interval.length_pos_iff _).mpr hfne) ((Interval.length_pos_iff _).mpr hsne) hgt2
        exact ih u₂.length (hk ▸ hlt) u₁ u₂ u₃ rfl hbu1 hbu2 hbu3 hcat' hu1 hu3
  have hinit_cat : IntervalPair.IsConcat3 t IntervalPair.empty t IntervalPair.empty := by
    refine ⟨⟨by simp [IntervalPair.empty], by simp [IntervalPair.empty],
      by simp [IntervalPair.empty], by simp [IntervalPair.empty]⟩,
      ⟨by simp [IntervalPair.empty], by simp [IntervalPair.empty],
      by simp [IntervalPair.empty], by simp [IntervalPair.empty]⟩⟩
  obtain ⟨t₁, t₂, t₃, hb1, hb2, hb3, hcat, hl1, hl3, hstop⟩ :=
    hiter t.length IntervalPair.empty t IntervalPair.empty rfl
      (IntervalPair.isBalanced_empty A) hb (IntervalPair.isBalanced_empty A)
      hinit_cat (by simp) (by simp)
  have hpart := hcat.isPartition3
  have hL1 : t₁.sizeL ≤ (1 / 2 : ℝ) * t.sizeL := by
    rw [hLt, IntervalPair.sizeL]
    have hle := IntervalPair.scaledL_le t₁
    have h1R : (t₁.scaledL : ℝ) ≤ 4 * (t₁.length : ℝ) := by exact_mod_cast hle
    have hl1R : 2 * (t₁.length : ℝ) ≤ (t.length : ℝ) := by exact_mod_cast hl1
    linarith
  have hL3 : t₃.sizeL ≤ (1 / 2 : ℝ) * t.sizeL := by
    rw [hLt, IntervalPair.sizeL]
    have hle := IntervalPair.scaledL_le t₃
    have h3R : (t₃.scaledL : ℝ) ≤ 4 * (t₃.length : ℝ) := by exact_mod_cast hle
    have hl3R : 2 * (t₃.length : ℝ) ≤ (t.length : ℝ) := by exact_mod_cast hl3
    linarith
  refine ⟨t₁, t₂, t₃, hb1, hb2, hb3, hpart, hL1, hL3, ?_, ?_⟩
  · rcases hstop with hle2 | hempty
    · rw [hLt, IntervalPair.sizeL]
      have hsc := IntervalPair.scaledL_le t₂
      have : t₂.scaledL ≤ 2 * t.length := by omega
      have hR : (t₂.scaledL : ℝ) ≤ 2 * (t.length : ℝ) := by exact_mod_cast this
      linarith
    · rw [hLt, IntervalPair.sizeL_of_one_empty hempty]
      have hlen_le : t₂.length ≤ t.length := by
        have := hpart.length_eq; omega
      have hR : (t₂.length : ℝ) ≤ (t.length : ℝ) := by exact_mod_cast hlen_le
      linarith
  · rcases hstop with hle2 | hfst_e | hsnd_e
    · have : t.length = t.fst.length + t.snd.length := rfl
      omega
    · have hsub : t₂.snd.toFinset ⊆ t.snd.toFinset := by
        rw [← hcat.2.1]; exact Finset.subset_union_right.trans Finset.subset_union_left
      have hcard : t₂.snd.length ≤ t.snd.length := Finset.card_le_card hsub
      have hlen2 : t₂.length = t₂.snd.length := by simp [IntervalPair.length, hfst_e]
      omega
    · have hsub : t₂.fst.toFinset ⊆ t.fst.toFinset := by
        rw [← hcat.1.1]; exact Finset.subset_union_right.trans Finset.subset_union_left
      have hcard : t₂.fst.length ≤ t.fst.length := Finset.card_le_card hsub
      have hlen2 : t₂.length = t₂.fst.length := by simp [IntervalPair.length, hsnd_e]
      omega

/-- **Lemma 5.1**: Let `A : Fin n → {1, -1}` and `t ∈ ℬ_A` with `l(t) > 2`. Then there exist
`t₁, t₂, t₃ ∈ ℬ_A` forming a partition of `t` such that `L(tᵢ) ≤ 0.75 * L(t)` for `i = 1, 2, 3`. -/
theorem lemma_5_1 {A : Fin n → ℤ} (hA : ∀ i, A i = 1 ∨ A i = -1)
    {t : IntervalPair n} (hb : IntervalPair.IsBalanced A t) (hlen : 2 < t.length) :
    ∃ t₁ t₂ t₃ : IntervalPair n,
      IntervalPair.IsBalanced A t₁ ∧ IntervalPair.IsBalanced A t₂ ∧
      IntervalPair.IsBalanced A t₃ ∧
      IntervalPair.IsPartition3 t t₁ t₂ t₃ ∧
      t₁.sizeL ≤ (3 / 4 : ℝ) * t.sizeL ∧
      t₂.sizeL ≤ (3 / 4 : ℝ) * t.sizeL ∧
      t₃.sizeL ≤ (3 / 4 : ℝ) * t.sizeL := by
  by_cases hboth : 0 < t.fst.length ∧ 0 < t.snd.length
  · obtain ⟨t₁, t₂, t₃, hb1, hb2, hb3, hp, hL1, hL3, hL2, _⟩ :=
      lemma_5_6 hA hb hlen hboth.1 hboth.2
    have hLt_nn : 0 ≤ t.sizeL := by unfold IntervalPair.sizeL; positivity
    exact ⟨t₁, t₂, t₃, hb1, hb2, hb3, hp, by linarith, hL2, by linarith⟩
  · -- One interval of `t` is empty; split the nonempty interval into two equal halves
    have heven := IntervalPair.even_length_of_isBalanced hA hb
    obtain ⟨k, hk⟩ := heven
    have hk2 : 2 ≤ k := by omega
    have split_single : ∀ s : Interval n, s.toFinset = t.toFinset →
        ∃ t' : IntervalPair n, t'.toFinset = t.toFinset ∧
          t'.fst.length = k ∧ t'.snd.length = k := by
      intro s hs
      cases s with
      | empty =>
        have : t.length = 0 := by rw [IntervalPair.length_eq_card, ← hs]; simp
        omega
      | range lo hi hle =>
        have hslen : hi.1 - lo.1 + 1 = 2 * k := by
          have : (Interval.range lo hi hle).length = t.length := by
            rw [Interval.length, hs, ← IntervalPair.length_eq_card]
          rw [Interval.length_range] at this; omega
        let mid1 : Fin n := ⟨lo.1 + k - 1, by omega⟩
        let mid2 : Fin n := ⟨lo.1 + k, by omega⟩
        let s₁' : Interval n := .range lo mid1 (Fin.le_def.mpr (by dsimp [mid1]; omega))
        let s₂' : Interval n := .range mid2 hi (Fin.le_def.mpr (by dsimp [mid2]; omega))
        have hcons : Interval.Consecutive s₁' s₂' := by
          simp only [Interval.Consecutive, s₁', s₂', mid1, mid2]; omega
        have hcat : Interval.concat s₁' s₂' = .range lo hi hle := by
          simp [Interval.concat, s₁', s₂', hle]
        let t' : IntervalPair n := ⟨s₁', s₂', hcons.disjoint⟩
        refine ⟨t', ?_, ?_, ?_⟩
        · rw [IntervalPair.toFinset, ← Interval.toFinset_concat hcons, hcat, hs]
        · simp [t', s₁', mid1]; omega
        · simp [t', s₂', mid2]; omega
    have h1or2 : t.fst = .empty ∨ t.snd = .empty := by
      by_contra h
      push Not at h
      exact hboth ⟨(Interval.length_pos_iff _).mpr h.1, (Interval.length_pos_iff _).mpr h.2⟩
    obtain ⟨t', ht'_set, ht'_l1, ht'_l2⟩ :
        ∃ t' : IntervalPair n, t'.toFinset = t.toFinset ∧
          t'.fst.length = k ∧ t'.snd.length = k := by
      rcases h1or2 with hfst_e | hsnd_e
      · exact split_single t.snd (by simp [IntervalPair.toFinset, hfst_e])
      · exact split_single t.fst (by simp [IntervalPair.toFinset, hsnd_e])
    have hb' : IntervalPair.IsBalanced A t' := by
      rw [IntervalPair.IsBalanced, IntervalPair.pairSum, ht'_set]; exact hb
    have hlen' : t'.length = t.length := by
      rw [IntervalPair.length_eq_card, ht'_set, ← IntervalPair.length_eq_card]
    obtain ⟨t₁, t₂, t₃, hb1, hb2, hb3, hp', hL1', hL3', _, hl2'⟩ :=
      lemma_5_6 hA hb' (hlen'.symm ▸ hlen) (by omega) (by omega)
    have hp : IntervalPair.IsPartition3 t t₁ t₂ t₃ :=
      ⟨hp'.1, hp'.2.1, hp'.2.2.1, hp'.2.2.2.trans ht'_set⟩
    have hLt : t.sizeL = (3 / 4 : ℝ) * (t.length : ℝ) := IntervalPair.sizeL_of_one_empty h1or2
    have hLt' : t'.sizeL = (t.length : ℝ) := by
      rw [IntervalPair.sizeL_of_both_nonempty
        ((Interval.length_pos_iff _).mp (by omega))
        ((Interval.length_pos_iff _).mp (by omega)), hlen']
    have hL2 : t₂.sizeL ≤ (3 / 4 : ℝ) * t.sizeL := by
      have hsc := IntervalPair.scaledL_le t₂
      have hl2_le : t₂.length ≤ k := by rw [ht'_l1, ht'_l2, max_self] at hl2'; exact hl2'
      have hR : (t₂.sizeL) ≤ (k : ℝ) := by
        rw [IntervalPair.sizeL]
        have : (t₂.scaledL : ℝ) ≤ 4 * (t₂.length : ℝ) := by exact_mod_cast hsc
        have : (t₂.length : ℝ) ≤ (k : ℝ) := by exact_mod_cast hl2_le
        linarith
      have htR : (t.length : ℝ) = 2 * (k : ℝ) := by exact_mod_cast (by omega : t.length = 2 * k)
      rw [hLt, htR]
      linarith
    refine ⟨t₁, t₂, t₃, hb1, hb2, hb3, hp, ?_, hL2, ?_⟩
    · rw [hLt'] at hL1'; rw [hLt]; linarith
    · rw [hLt'] at hL3'; rw [hLt]; linarith

/-- Corollary of Lemma 5.1: every `t ∈ ℬ_A` with `l(t) > 2` admits a sorted triple
`(t₁, t₂, t₃) ∈ validTriples t` with `t₁, t₂, t₃ ∈ ℬ_A`. -/
theorem exists_mem_validTriples_of_isBalanced {A : Fin n → ℤ} (hA : ∀ i, A i = 1 ∨ A i = -1)
    {t : IntervalPair n} (hb : IntervalPair.IsBalanced A t) (hlen : 2 < t.length) :
    ∃ q ∈ IntervalPair.validTriples t,
      IntervalPair.IsBalanced A q.1 ∧ IntervalPair.IsBalanced A q.2.1 ∧
      IntervalPair.IsBalanced A q.2.2 := by
  classical
  obtain ⟨a, b, c, hba, hbb, hbc, hp, hLa, hLb, hLc⟩ := lemma_5_1 hA hb hlen
  have hperm : ∀ x y z : IntervalPair n,
      IntervalPair.IsBalanced A x → IntervalPair.IsBalanced A y → IntervalPair.IsBalanced A z →
      IntervalPair.IsPartition3 t x y z →
      x.sizeL ≤ (3 / 4 : ℝ) * t.sizeL → y.sizeL ≤ (3 / 4 : ℝ) * t.sizeL →
      z.sizeL ≤ (3 / 4 : ℝ) * t.sizeL →
      x ≤ y → y ≤ z →
      ∃ q ∈ IntervalPair.validTriples t,
        IntervalPair.IsBalanced A q.1 ∧ IntervalPair.IsBalanced A q.2.1 ∧
        IntervalPair.IsBalanced A q.2.2 := by
    intro x y z hbx hby hbz hpx hLx hLy hLz hxy hyz
    refine ⟨(x, y, z), ?_, hbx, hby, hbz⟩
    simp only [IntervalPair.validTriples, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hxy, hyz, hpx,
      IntervalPair.even_length_of_isBalanced hA hbx,
      IntervalPair.even_length_of_isBalanced hA hby,
      IntervalPair.even_length_of_isBalanced hA hbz,
      (IntervalPair.sizeL_le_three_quarters_iff x t).mp hLx,
      (IntervalPair.sizeL_le_three_quarters_iff y t).mp hLy,
      (IntervalPair.sizeL_le_three_quarters_iff z t).mp hLz⟩
  have hswap12 : ∀ {x y z : IntervalPair n},
      IntervalPair.IsPartition3 t x y z → IntervalPair.IsPartition3 t y x z :=
    fun {x y z} h => ⟨h.1.symm, h.2.2.1, h.2.1, by
      rw [Finset.union_comm y.toFinset]; exact h.2.2.2⟩
  have hswap23 : ∀ {x y z : IntervalPair n},
      IntervalPair.IsPartition3 t x y z → IntervalPair.IsPartition3 t x z y :=
    fun {x y z} h => ⟨h.2.2.1, h.2.1.symm, h.1, by
      rw [Finset.union_assoc, Finset.union_comm z.toFinset, ← Finset.union_assoc]; exact h.2.2.2⟩
  rcases le_total a b with hab | hba'
  · rcases le_total b c with hbc' | hcb
    · exact hperm a b c hba hbb hbc hp hLa hLb hLc hab hbc'
    · rcases le_total a c with hac | hca
      · exact hperm a c b hba hbc hbb (hswap23 hp) hLa hLc hLb hac hcb
      · exact hperm c a b hbc hba hbb (hswap12 (hswap23 hp)) hLc hLa hLb hca hab
  · rcases le_total a c with hac | hca
    · exact hperm b a c hbb hba hbc (hswap12 hp) hLb hLa hLc hba' hac
    · rcases le_total b c with hbc' | hcb
      · exact hperm b c a hbb hbc hba (hswap23 (hswap12 hp)) hLb hLc hLa hbc' hca
      · exact hperm c b a hbc hbb hba (hswap12 (hswap23 (hswap12 hp))) hLc hLb hLa hcb hba'

end BalancedPartitionProofs

end Papers.toc_v002a006
