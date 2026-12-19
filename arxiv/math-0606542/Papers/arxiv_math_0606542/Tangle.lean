module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dror Bar-Natan and Kim Morrison,
   "The Karoubi envelope and Lee's degeneration of Khovanov homology",
   arXiv:math/0606542 (v4), https://arxiv.org/abs/math/0606542. Original paper copyright (c)
   2006 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import PaperLib.KnotTheory.PDCode.LinkingNumber.Basic
public import Papers.arxiv_math_0606542.Checkerboard
public import Papers.arxiv_math_0606542.ElementaryAlgebra
public import TauCeti.KnotTheory.PDCode.Basic

import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases

/-!
# Tangle Diagrams, Alternately Coloured Smoothings, Orientations, and Heights

This module formalizes:

- **Planar tangle diagrams** (`TangleDiagram k n`) with `2 * k` outer boundary points, `n`
  crossings, `closedCircles` crossing-free circles, and genuine spherical ribbon-graph planarity
  (`IsPlanarWiring pairing`), from which the checkerboard colouring (`rightColor`) is derived
  rather than assumed.
- **Bridge from `TauCeti.OrientedPDCode`** (`toTangleDiagramOfPDCode`, `toOrientedTangleDiagram`)
  preserving planarity, crossing signs, component count, and linking numbers.
- **Definition 1.1**: Smoothings of a tangle (`SmoothingState`), confluences at crossings, and
  alternately coloured smoothings (`AltColoredSmoothing`).
- **Proposition 1.3** (`prop:main`): Explicit bijection `altColoredSmoothingEquivOrientation`
  between alternately coloured smoothings of a tangle `T` and orientations of `T`, together with
  the cardinality theorem `card_altColoredSmoothing : Nat.card T.AltColoredSmoothing = 2 ^ c`
  where `c = T.componentCount`.
- **Proposition 5.1** (`prop:heights`): For an oriented tangle diagram `T` (carrying a fixed
  original orientation), splitting `T` into `T_+` (agreed components) and `T_-` (reversed
  components), the homological height of the generator corresponding to an orientation `ω` equals
  the tangle linking number `tangleLinkingNumber T ω = lk(T_+, T_-)`
  (`homologicalHeight_eq_tangleLinkingNumber`).
-/

public section

namespace Papers.arxiv_math_0606542

open Equiv Equiv.Perm TauCeti.PDCode

/-- A smoothing choice for an `n`-crossing tangle diagram: at each crossing `i`, a Boolean
selecting `slotSmoothing (st i)` (`overPair i` for the `0`-smoothing, `!overPair i` for the
`1`-smoothing). -/
abbrev SmoothingState (n : ℕ) : Type :=
  Fin n → Bool

/-- The opposite-slot involution on half-edges: fixes outer boundary points and sends crossing
slot `(i, s)` to the opposite slot `(i, s + 2)`. -/
def stepOpposite (k n : ℕ) : Perm (HalfEdge k n) :=
  Perm.sumCongr (1 : Perm (Fin (2 * k)))
    (Equiv.prodCongr (Equiv.refl (Fin n)) oppositeCrossingSlot)

@[simp]
theorem stepOpposite_inl (k n : ℕ) (b : Fin (2 * k)) :
    stepOpposite k n (.inl b) = .inl b := by rfl

@[simp]
theorem stepOpposite_inr (k n : ℕ) (i : Fin n) (s : Fin 4) :
    stepOpposite k n (.inr (i, s)) = .inr (i, s + 2) := by
  simp only [stepOpposite, Perm.sumCongr_apply, Sum.map_inr, Equiv.prodCongr_apply,
    Equiv.refl_apply, Prod.map_apply, oppositeCrossingSlot_apply]

@[simp]
theorem stepOpposite_apply_apply (k n : ℕ) (h : HalfEdge k n) :
    stepOpposite k n (stepOpposite k n h) = h := by
  rcases h with b | ⟨i, s⟩
  · simp
  · simp [add_assoc]

@[simp]
theorem stepOpposite_inv (k n : ℕ) : (stepOpposite k n)⁻¹ = stepOpposite k n := by
  ext h
  exact Perm.inv_eq_iff_eq.mpr (stepOpposite_apply_apply k n h).symm

/-- A planar tangle diagram with `2 * k` boundary points, `n` crossings, `closedCircles`
crossing-free circles, and spherical (genus-0) planarity `isPlanar : IsPlanarWiring pairing`.
The red-green checkerboard colouring `T.rightColor` is derived from `T.isPlanar`. -/
structure TangleDiagram (k n : ℕ) where
  /-- Fixed-point-free involution pairing half-edges into arcs of the diagram. -/
  pairing : Perm (HalfEdge k n)
  /-- `pairing` is an involution. -/
  pairing_apply_apply : ∀ h, pairing (pairing h) = h
  /-- `pairing` has no fixed points. -/
  pairing_ne : ∀ h, pairing h ≠ h
  /-- Spherical ribbon-graph planarity of the diagram wiring. -/
  isPlanar : IsPlanarWiring pairing
  /-- Over-strand indicator at each crossing (`false` = `{0, 2}`, `true` = `{1, 3}`). -/
  overPair : Fin n → Bool
  /-- Number of crossing-free closed circles in the tangle diagram. -/
  closedCircles : ℕ

namespace TangleDiagram

variable {k n : ℕ} (T : TangleDiagram k n)

/-- Canonical red-green checkerboard colouring derived from spherical planarity `T.isPlanar`:
`T.rightColor h` is the colour of the region on the right when leaving half-edge `h` into its
arc. -/
noncomputable def rightColor : HalfEdge k n → Color :=
  (exists_checkerboard_of_isPlanarWiring T.isPlanar T.pairing_apply_apply T.pairing_ne).choose

/-- Walking along an arc reverses left and right, flipping the derived checkerboard colour. -/
theorem rightColor_pairing (h : HalfEdge k n) :
    T.rightColor (T.pairing h) = (T.rightColor h).flip :=
  (exists_checkerboard_of_isPlanarWiring T.isPlanar T.pairing_apply_apply
    T.pairing_ne).choose_spec.left h

/-- Stepping counterclockwise by one slot at a crossing flips the derived checkerboard colour. -/
theorem rightColor_crossing_succ (i : Fin n) (s : Fin 4) :
    T.rightColor (.inr (i, s + 1)) = (T.rightColor (.inr (i, s))).flip :=
  (exists_checkerboard_of_isPlanarWiring T.isPlanar T.pairing_apply_apply
    T.pairing_ne).choose_spec.right.left i s

/-- Around the outer boundary, derived checkerboard regions alternate starting from green. -/
theorem rightColor_boundary (b : Fin (2 * k)) :
    T.rightColor (.inl b) = if b.val % 2 = 0 then .green else .red :=
  (exists_checkerboard_of_isPlanarWiring T.isPlanar T.pairing_apply_apply
    T.pairing_ne).choose_spec.right.right b

/-- Uniqueness of the checkerboard colouring on the connected component of any boundary point. -/
theorem rightColor_unique_on_boundary_component {rc : HalfEdge k n → Color}
    (hw : ∀ h, rc (T.pairing h) = (rc h).flip)
    (hc : ∀ i s, rc (.inr (i, s + 1)) = (rc (.inr (i, s))).flip)
    (hb : ∀ b : Fin (2 * k), rc (.inl b) = if b.val % 2 = 0 then .green else .red)
    {b₀ : Fin (2 * k)} {h : HalfEdge k n}
    (horb : h ∈ MulAction.orbit (Subgroup.closure {diagramRotation k n, T.pairing}) (.inl b₀)) :
    rc h = T.rightColor h :=
  eq_checkerboard_of_mem_monodromyOrbit hw T.rightColor_pairing hc T.rightColor_crossing_succ
    hb T.rightColor_boundary (by rw [hb, T.rightColor_boundary]) horb

@[simp]
theorem pairing_pairing (h : HalfEdge k n) : T.pairing (T.pairing h) = h :=
  T.pairing_apply_apply h

@[simp]
theorem pairing_inv : T.pairing⁻¹ = T.pairing := by
  ext h
  exact Perm.inv_eq_iff_eq.mpr (T.pairing_apply_apply h).symm

theorem rightColor_crossing_add_two (i : Fin n) (s : Fin 4) :
    T.rightColor (.inr (i, s + 2)) = T.rightColor (.inr (i, s)) := by
  have h1 : s + 2 = (s + 1) + 1 := by fin_cases s <;> decide
  rw [h1, T.rightColor_crossing_succ, T.rightColor_crossing_succ, Color.flip_flip]

theorem rightColor_crossing_slotSmoothing (i : Fin n) (b : Bool) (s : Fin 4) :
    T.rightColor (.inr (i, slotSmoothing b s)) = (T.rightColor (.inr (i, s))).flip := by
  have h0 : T.rightColor (.inr (i, 1)) = (T.rightColor (.inr (i, 0))).flip :=
    T.rightColor_crossing_succ i 0
  have h1 : T.rightColor (.inr (i, 2)) = (T.rightColor (.inr (i, 1))).flip :=
    T.rightColor_crossing_succ i 1
  have h2 : T.rightColor (.inr (i, 3)) = (T.rightColor (.inr (i, 2))).flip :=
    T.rightColor_crossing_succ i 2
  cases b <;> fin_cases s <;>
    simp [Equiv.swap_apply_def, h0, h1, h2]

/-! ### Components of a tangle diagram -/

/-- One-step strand adjacency: `h` is adjacent to `T.pairing h` and to `stepOpposite k n h`. -/
abbrev StrandAdj (h₁ h₂ : HalfEdge k n) : Prop :=
  h₂ = T.pairing h₁ ∨ h₂ = stepOpposite k n h₁

/-- Equivalence relation identifying half-edges on the same strand component of `T`. -/
abbrev SameStrandComponent : HalfEdge k n → HalfEdge k n → Prop :=
  Relation.EqvGen T.StrandAdj

/-- The setoid of strand components on `HalfEdge k n`. -/
abbrev strandComponentSetoid : Setoid (HalfEdge k n) where
  r := T.SameStrandComponent
  iseqv := Relation.EqvGen.is_equivalence _

/-- Crossing-bearing (or boundary-touching) strand components of `T`. -/
abbrev StrandComponent : Type :=
  Quotient T.strandComponentSetoid

/-- All components of `T`: strand components plus crossing-free closed circles. -/
abbrev Component : Type :=
  T.StrandComponent ⊕ Fin T.closedCircles

/-- Number of components `c` of the tangle diagram `T`. -/
noncomputable def componentCount : ℕ :=
  Nat.card T.Component

theorem componentCount_def : T.componentCount = Nat.card T.Component := by rfl

/-- The strand-stepping permutation `τ = stepOpposite * pairing`. -/
def strandPerm : Perm (HalfEdge k n) :=
  stepOpposite k n * T.pairing

theorem strandPerm_apply (h : HalfEdge k n) :
    T.strandPerm h = stepOpposite k n (T.pairing h) := by rfl

theorem stepOpposite_comp_strandPerm (h : HalfEdge k n) :
    stepOpposite k n (T.strandPerm h) = T.pairing h := by
  simp [strandPerm]

theorem pairing_comp_strandPerm (h : HalfEdge k n) :
    T.pairing (T.strandPerm h) = T.strandPerm⁻¹ (T.pairing h) := by
  simp [strandPerm, mul_inv_rev]

theorem stepOpposite_zpow_strandPerm (m : ℤ) (h : HalfEdge k n) :
    stepOpposite k n ((T.strandPerm ^ m) h) = (T.strandPerm ^ (-m)) (stepOpposite k n h) := by
  have hconj :
      stepOpposite k n * T.strandPerm * (stepOpposite k n)⁻¹ = T.strandPerm⁻¹ := by
    ext x
    simp [strandPerm, mul_inv_rev]
  have hz :
      stepOpposite k n * T.strandPerm ^ m * (stepOpposite k n)⁻¹ = T.strandPerm ^ (-m) := by
    calc stepOpposite k n * T.strandPerm ^ m * (stepOpposite k n)⁻¹
        = (stepOpposite k n * T.strandPerm * (stepOpposite k n)⁻¹) ^ m := conj_zpow.symm
      _ = (T.strandPerm⁻¹) ^ m := by rw [hconj]
      _ = T.strandPerm ^ (-m) := by rw [inv_zpow, zpow_neg]
  have happly := Equiv.Perm.congr_fun hz (stepOpposite k n h)
  simpa using happly

theorem pairing_zpow_strandPerm (m : ℤ) (h : HalfEdge k n) :
    T.pairing ((T.strandPerm ^ m) h) = (T.strandPerm ^ (-m)) (T.pairing h) := by
  have hconj : T.pairing * T.strandPerm * T.pairing⁻¹ = T.strandPerm⁻¹ := by
    ext x
    simp [strandPerm, mul_inv_rev]
  have hz : T.pairing * T.strandPerm ^ m * T.pairing⁻¹ = T.strandPerm ^ (-m) := by
    calc T.pairing * T.strandPerm ^ m * T.pairing⁻¹
        = (T.pairing * T.strandPerm * T.pairing⁻¹) ^ m := conj_zpow.symm
      _ = (T.strandPerm⁻¹) ^ m := by rw [hconj]
      _ = T.strandPerm ^ (-m) := by rw [inv_zpow, zpow_neg]
  have happly := Equiv.Perm.congr_fun hz (T.pairing h)
  simpa using happly

theorem sameStrandComponent_pairing (h : HalfEdge k n) :
    T.SameStrandComponent h (T.pairing h) :=
  Relation.EqvGen.rel _ _ (Or.inl rfl)

theorem sameStrandComponent_stepOpposite (h : HalfEdge k n) :
    T.SameStrandComponent h (stepOpposite k n h) :=
  Relation.EqvGen.rel _ _ (Or.inr rfl)

theorem sameStrandComponent_strandPerm (h : HalfEdge k n) :
    T.SameStrandComponent h (T.strandPerm h) :=
  Relation.EqvGen.trans _ _ _ (T.sameStrandComponent_pairing h)
    (T.sameStrandComponent_stepOpposite (T.pairing h))

theorem sameStrandComponent_of_sameCycle {h₁ h₂ : HalfEdge k n}
    (hc : T.strandPerm.SameCycle h₁ h₂) : T.SameStrandComponent h₁ h₂ := by
  rcases hc with ⟨m, rfl⟩
  induction m using Int.induction_on with
  | zero => exact Relation.EqvGen.refl _
  | succ i ih =>
    rw [add_comm (i : ℤ) 1, zpow_one_add, Perm.mul_apply]
    exact Relation.EqvGen.trans _ _ _ ih (T.sameStrandComponent_strandPerm _)
  | pred i ih =>
    have hsplit : (-(i : ℤ) - 1) = (-1 : ℤ) + (-(i : ℤ)) := by omega
    rw [hsplit, zpow_add, Perm.mul_apply, zpow_neg_one]
    refine Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.symm _ _ ?_)
    have hstep := T.sameStrandComponent_strandPerm (T.strandPerm⁻¹ ((T.strandPerm ^ (-(i : ℤ))) h₁))
    simpa [SameStrandComponent] using hstep

/-- Every element in the same strand component as `h` lies in the `strandPerm`-orbit of either
`h` or `T.pairing h`. -/
theorem sameCycle_or_sameCycle_pairing_of_sameStrandComponent {h₁ h₂ : HalfEdge k n}
    (h : T.SameStrandComponent h₁ h₂) :
    T.strandPerm.SameCycle h₁ h₂ ∨ T.strandPerm.SameCycle (T.pairing h₁) h₂ := by
  induction h with
  | rel x y hxy =>
    rcases hxy with rfl | rfl
    · exact Or.inr (SameCycle.refl _ _)
    · right
      refine ⟨1, ?_⟩
      simp [strandPerm]
  | refl x => exact Or.inl (SameCycle.refl _ _)
  | symm x y _ ih =>
    rcases ih with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact Or.inl ⟨-m, by simp⟩
    · right
      refine ⟨m, ?_⟩
      rw [T.pairing_zpow_strandPerm, T.pairing_pairing, ← Perm.mul_apply, ← zpow_add,
        add_neg_cancel, zpow_zero, Perm.coe_one, id]
  | trans x y z _ _ ih₁ ih₂ =>
    rcases ih₁ with hxy | hxy
    · rcases ih₂ with hyz | hyz
      · exact Or.inl (hxy.trans hyz)
      · right
        rcases hxy with ⟨m, rfl⟩
        rcases hyz with ⟨r, rfl⟩
        refine ⟨r - m, ?_⟩
        rw [sub_eq_add_neg, zpow_add, Perm.mul_apply, ← T.pairing_zpow_strandPerm]
    · rcases ih₂ with hyz | hyz
      · exact Or.inr (hxy.trans hyz)
      · left
        rcases hxy with ⟨m, rfl⟩
        rcases hyz with ⟨r, rfl⟩
        refine ⟨r - m, ?_⟩
        rw [sub_eq_add_neg, zpow_add, Perm.mul_apply, T.pairing_zpow_strandPerm,
          T.pairing_pairing]

/-- If `T.pairing h` lies in the `strandPerm`-orbit of `h`, then that orbit contains a boundary
half-edge `inl b`. -/
theorem exists_inl_of_sameCycle_pairing {h : HalfEdge k n}
    (hc : T.strandPerm.SameCycle h (T.pairing h)) :
    ∃ b : Fin (2 * k), T.strandPerm.SameCycle h (.inl b) := by
  rcases hc with ⟨m, hm⟩
  rcases Int.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exfalso
    have hfix : T.pairing ((T.strandPerm ^ t) h) = (T.strandPerm ^ t) h := by
      rw [T.pairing_zpow_strandPerm, ← hm, ← Perm.mul_apply, ← zpow_add]
      congr 2
      omega
    exact T.pairing_ne _ hfix
  · let x := (T.strandPerm ^ (t + 1)) h
    have hfix : stepOpposite k n x = x := by
      have hp : T.pairing x = T.pairing (stepOpposite k n x) := by
        calc T.pairing x
            = (T.strandPerm ^ (-(t + 1))) (T.pairing h) := T.pairing_zpow_strandPerm _ h
          _ = (T.strandPerm ^ (-(t + 1))) ((T.strandPerm ^ (2 * t + 1)) h) := by rw [hm]
          _ = (T.strandPerm ^ t) h := by
              rw [← Perm.mul_apply, ← zpow_add]
              congr 2
              omega
          _ = T.pairing (T.pairing ((T.strandPerm ^ t) h)) := (T.pairing_pairing _).symm
          _ = T.pairing (stepOpposite k n (T.strandPerm ((T.strandPerm ^ t) h))) := by
              rw [T.stepOpposite_comp_strandPerm]
          _ = T.pairing (stepOpposite k n x) := by
              have : T.strandPerm ((T.strandPerm ^ t) h) = x := by
                rw [← Perm.mul_apply, ← zpow_one_add]
                congr 2
                omega
              rw [this]
      exact (T.pairing.injective hp).symm
    cases hx : x with
    | inl b => exact ⟨b, ⟨t + 1, hx⟩⟩
    | inr p =>
      exfalso
      rcases p with ⟨i, s⟩
      rw [hx] at hfix
      simp only [stepOpposite_inr, Sum.inr.injEq, Prod.mk.injEq, true_and] at hfix
      fin_cases s <;> simp at hfix

/-! ### Orientations of a tangle diagram -/

/-- An orientation of a tangle diagram `T`: a direction on every strand half-edge (`strandOut h`
means outgoing from endpoint `h` into its arc) and a direction on every crossing-free circle. -/
@[ext]
structure Orientation where
  /-- `true` if the strand is oriented away from half-edge `h`, `false` if toward `h`. -/
  strandOut : HalfEdge k n → Bool
  /-- Along every arc, one end is outgoing and the other is incoming. -/
  out_pairing : ∀ h, strandOut (T.pairing h) = !strandOut h
  /-- Passing straight through a crossing, an incoming strand exits opposite. -/
  out_opposite : ∀ i s, strandOut (.inr (i, s + 2)) = !strandOut (.inr (i, s))
  /-- Choice of orientation on each crossing-free closed circle. -/
  circleDir : Fin T.closedCircles → Bool

namespace Orientation

variable {T}

/-- Two orientations have the same agreement/disagreement bit along any strand component. -/
theorem strandOut_beq_of_sameStrandComponent (ω₁ ω₂ : T.Orientation) {h₁ h₂ : HalfEdge k n}
    (hs : T.SameStrandComponent h₁ h₂) :
    (ω₁.strandOut h₁ == ω₂.strandOut h₁) = (ω₁.strandOut h₂ == ω₂.strandOut h₂) := by
  induction hs with
  | rel x y hxy =>
    rcases hxy with rfl | rfl
    · rw [ω₁.out_pairing, ω₂.out_pairing]
      cases ω₁.strandOut x <;> cases ω₂.strandOut x <;> rfl
    · rcases x with b | ⟨i, s⟩
      · rfl
      · simp only [stepOpposite_inr, ω₁.out_opposite, ω₂.out_opposite]
        cases ω₁.strandOut (.inr (i, s)) <;> cases ω₂.strandOut (.inr (i, s)) <;> rfl
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Orientation

/-- The minimal positive period of an outer boundary point under `T.strandPerm` is even. -/
private theorem tg_open_period_even (b₀ : Fin (2 * k)) :
    ∃ m : ℕ, 0 < m ∧ (T.strandPerm ^ (2 * m)) (.inl b₀) = .inl b₀ ∧
      ∀ d, 0 < d → d < 2 * m → (T.strandPerm ^ d) (.inl b₀) ≠ .inl b₀ := by
  classical
  let x₀ : HalfEdge k n := .inl b₀
  have hfin : ∃ L : ℕ, 0 < L ∧ (T.strandPerm ^ L) x₀ = x₀ := by
    refine ⟨orderOf T.strandPerm, orderOf_pos T.strandPerm, ?_⟩
    rw [pow_orderOf_eq_one, Perm.coe_one, id]
  let L := Nat.find hfin
  have hL_pos : 0 < L := (Nat.find_spec hfin).left
  have hL_pow : (T.strandPerm ^ L) x₀ = x₀ := (Nat.find_spec hfin).right
  have hL_zpow : (T.strandPerm ^ (L : ℤ)) x₀ = x₀ := by simpa using hL_pow
  have hL_min : ∀ d, 0 < d → d < L → (T.strandPerm ^ d) x₀ ≠ x₀ := by
    intro d hd hlt
    have := Nat.find_min hfin hlt
    tauto
  have hL_even : Even L := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    rcases hodd with ⟨t, ht⟩
    have hfix : T.pairing ((T.strandPerm ^ t) x₀) = (T.strandPerm ^ t) x₀ := by
      have hp1 : T.pairing x₀ = T.strandPerm⁻¹ x₀ := by
        simp [x₀, strandPerm, mul_inv_rev]
      have h1 := T.pairing_zpow_strandPerm (t : ℤ) x₀
      rw [zpow_natCast, hp1] at h1
      rw [h1]
      have h2 : (T.strandPerm ^ (-(t : ℤ))) (T.strandPerm⁻¹ x₀) =
          (T.strandPerm ^ (-(t : ℤ) - 1)) x₀ := by
        rw [sub_eq_add_neg, zpow_add, Perm.mul_apply, zpow_neg_one]
      rw [h2]
      calc (T.strandPerm ^ (-(t : ℤ) - 1)) x₀
          = (T.strandPerm ^ (-(t : ℤ) - 1)) ((T.strandPerm ^ (L : ℤ)) x₀) := by rw [hL_zpow]
        _ = (T.strandPerm ^ (-(t : ℤ) - 1 + L)) x₀ := by
            rw [← Perm.mul_apply, ← zpow_add]
        _ = (T.strandPerm ^ (t : ℤ)) x₀ := by congr 2; omega
        _ = (T.strandPerm ^ t) x₀ := by rw [zpow_natCast]
    exact T.pairing_ne _ hfix
  rcases hL_even with ⟨m, hmL⟩
  have h2m : 2 * m = L := by omega
  exact ⟨m, by omega, h2m.symm ▸ hL_pow, fun d hd hlt => hL_min d hd (by omega)⟩

/-- Given the minimal positive period `L` of `x₀` under `T.strandPerm`, every element in the
`T.strandPerm`-orbit of `x₀` has a unique exponent `j < L`. -/
private theorem tg_cycle_index_of_period {x₀ : HalfEdge k n} {L : ℕ}
    (hL_pos : 0 < L) (hL_pow : (T.strandPerm ^ L) x₀ = x₀)
    (hL_min : ∀ d, 0 < d → d < L → (T.strandPerm ^ d) x₀ ≠ x₀) :
    (∀ h, T.strandPerm.SameCycle x₀ h → ∃ j : ℕ, j < L ∧ (T.strandPerm ^ j) x₀ = h) ∧
    (∀ {j₁ j₂ : ℕ}, j₁ < L → j₂ < L →
      (T.strandPerm ^ j₁) x₀ = (T.strandPerm ^ j₂) x₀ → j₁ = j₂) := by
  have hL_zpow : (T.strandPerm ^ (L : ℤ)) x₀ = x₀ := by simpa using hL_pow
  constructor
  · intro h ⟨r, hr⟩
    have hL0 : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hL_pos
    have hmod_nonneg : 0 ≤ r % (L : ℤ) := Int.emod_nonneg r (ne_of_gt hL0)
    have hmod_lt : r % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos r hL0
    refine ⟨(r % (L : ℤ)).toNat, by omega, ?_⟩
    have hperiod : ∀ q : ℤ, (T.strandPerm ^ ((L : ℤ) * q)) x₀ = x₀ := by
      intro q
      rw [zpow_mul]
      induction q using Int.induction_on with
      | zero => simp
      | succ i ih => rw [zpow_add_one, Perm.mul_apply, hL_zpow, ih]
      | pred i ih =>
        rw [zpow_sub_one, Perm.mul_apply]
        have hinv : (T.strandPerm ^ (L : ℤ))⁻¹ x₀ = x₀ := by
          rw [Perm.inv_eq_iff_eq, hL_zpow]
        rw [hinv, ih]
    rw [← hr]
    have hcast : (((r % (L : ℤ)).toNat : ℕ) : ℤ) = r % (L : ℤ) :=
      Int.toNat_of_nonneg hmod_nonneg
    rw [← zpow_natCast, hcast]
    calc (T.strandPerm ^ (r % (L : ℤ))) x₀
        = (T.strandPerm ^ (r % (L : ℤ)))
            ((T.strandPerm ^ ((L : ℤ) * (r / (L : ℤ)))) x₀) := by rw [hperiod]
      _ = (T.strandPerm ^ (r % (L : ℤ) + (L : ℤ) * (r / (L : ℤ)))) x₀ := by
          rw [← Perm.mul_apply, ← zpow_add]
      _ = (T.strandPerm ^ r) x₀ := by rw [Int.emod_add_mul_ediv]
  · intro j₁ j₂ hj₁ hj₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hpow : (T.strandPerm ^ (j₂ - j₁)) x₀ = x₀ := by
        apply (T.strandPerm ^ j₁).injective
        rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), heq]
      exact hL_min (j₂ - j₁) (by omega) (by omega) hpow
    · have hpow : (T.strandPerm ^ (j₁ - j₂)) x₀ = x₀ := by
        apply (T.strandPerm ^ j₂).injective
        rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), heq]
      exact hL_min (j₁ - j₂) (by omega) (by omega) hpow

/-- Local orientation on an open strand component containing a boundary point `inl b₀`. -/
private theorem tg_exists_open_component_orientation {h₀ : HalfEdge k n}
    (b₀ : Fin (2 * k)) (hb₀ : T.SameStrandComponent h₀ (.inl b₀)) :
    ∃ f : HalfEdge k n → Bool,
      (∀ h, Quotient.mk T.strandComponentSetoid h = Quotient.mk T.strandComponentSetoid h₀ →
        f (T.pairing h) = !f h) ∧
      (∀ i s, Quotient.mk T.strandComponentSetoid (.inr (i, s)) =
        Quotient.mk T.strandComponentSetoid h₀ → f (.inr (i, s + 2)) = !f (.inr (i, s))) := by
  classical
  let x₀ : HalfEdge k n := .inl b₀
  have hsame : ∀ h, T.SameStrandComponent h₀ h → T.strandPerm.SameCycle x₀ h := by
    intro h hh
    have h' : T.SameStrandComponent x₀ h :=
      Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hb₀) hh
    rcases T.sameCycle_or_sameCycle_pairing_of_sameStrandComponent h' with hc | hc
    · exact hc
    · have hp : T.strandPerm.SameCycle x₀ (T.pairing x₀) :=
        ⟨-1, by simp [x₀, strandPerm, mul_inv_rev]⟩
      exact hp.trans hc
  obtain ⟨m, hm_pos, h2m_pow, h2m_min⟩ := T.tg_open_period_even b₀
  let L := 2 * m
  have hL_zpow : (T.strandPerm ^ (L : ℤ)) x₀ = x₀ := by rw [zpow_natCast]; exact h2m_pow
  obtain ⟨hex_idx, hinj_idx⟩ := T.tg_cycle_index_of_period (by omega : 0 < L) h2m_pow h2m_min
  let f : HalfEdge k n → Bool := fun h =>
    if hc : T.strandPerm.SameCycle x₀ h then decide ((hex_idx h hc).choose < m) else false
  refine ⟨f, ?_, ?_⟩
  · intro h hq
    have hh : T.SameStrandComponent h₀ h := (Quotient.eq.mp hq).symm
    have hc1 : T.strandPerm.SameCycle x₀ h := hsame h hh
    have hc2 : T.strandPerm.SameCycle x₀ (T.pairing h) :=
      hsame (T.pairing h) (Relation.EqvGen.trans _ _ _ hh (T.sameStrandComponent_pairing h))
    let j1 := (hex_idx h hc1).choose
    have hj1_lt : j1 < L := (hex_idx h hc1).choose_spec.left
    have hj1_eq : (T.strandPerm ^ j1) x₀ = h := (hex_idx h hc1).choose_spec.right
    let j2 := (hex_idx (T.pairing h) hc2).choose
    have hj2_lt : j2 < L := (hex_idx (T.pairing h) hc2).choose_spec.left
    have hj2_eq : (T.strandPerm ^ j2) x₀ = T.pairing h :=
      (hex_idx (T.pairing h) hc2).choose_spec.right
    have hpj : (T.strandPerm ^ (L - 1 - j1)) x₀ = T.pairing h := by
      rw [← hj1_eq]
      have h1 := T.pairing_zpow_strandPerm (j1 : ℤ) x₀
      have hp1 : T.pairing x₀ = T.strandPerm⁻¹ x₀ := by simp [x₀, strandPerm, mul_inv_rev]
      rw [zpow_natCast, hp1] at h1
      rw [h1]
      calc (T.strandPerm ^ (L - 1 - j1)) x₀
          = (T.strandPerm ^ ((L - 1 - j1 : ℕ) : ℤ)) x₀ := by rw [zpow_natCast]
        _ = (T.strandPerm ^ (-(j1 : ℤ) - 1 + L)) x₀ := by congr 2; omega
        _ = (T.strandPerm ^ (-(j1 : ℤ) - 1)) ((T.strandPerm ^ (L : ℤ)) x₀) := by
            rw [zpow_add, Perm.mul_apply]
        _ = (T.strandPerm ^ (-(j1 : ℤ) - 1)) x₀ := by rw [hL_zpow]
        _ = (T.strandPerm ^ (-(j1 : ℤ))) (T.strandPerm⁻¹ x₀) := by
            rw [sub_eq_add_neg, zpow_add, Perm.mul_apply, zpow_neg_one]
    have hj2_val : j2 = L - 1 - j1 := hinj_idx hj2_lt (by omega) (hj2_eq.trans hpj.symm)
    simp only [f, dite_eq_left hc1, dite_eq_left hc2]
    dsimp only [j1, j2] at hj2_val
    rw [hj2_val]
    by_cases hlt : (hex_idx h hc1).choose < m <;> simp [hlt, L] <;> omega
  · intro i s hq
    have hh : T.SameStrandComponent h₀ (.inr (i, s)) := (Quotient.eq.mp hq).symm
    have hc1 : T.strandPerm.SameCycle x₀ (.inr (i, s)) := hsame _ hh
    have hstep_adj : T.SameStrandComponent (.inr (i, s)) (.inr (i, s + 2)) := by
      simpa [stepOpposite_inr] using T.sameStrandComponent_stepOpposite (.inr (i, s))
    have hc2 : T.strandPerm.SameCycle x₀ (.inr (i, s + 2)) :=
      hsame _ (Relation.EqvGen.trans _ _ _ hh hstep_adj)
    let j1 := (hex_idx (.inr (i, s)) hc1).choose
    have hj1_lt : j1 < L := (hex_idx (.inr (i, s)) hc1).choose_spec.left
    have hj1_eq : (T.strandPerm ^ j1) x₀ = .inr (i, s) :=
      (hex_idx (.inr (i, s)) hc1).choose_spec.right
    let j2 := (hex_idx (.inr (i, s + 2)) hc2).choose
    have hj2_lt : j2 < L := (hex_idx (.inr (i, s + 2)) hc2).choose_spec.left
    have hj2_eq : (T.strandPerm ^ j2) x₀ = .inr (i, s + 2) :=
      (hex_idx (.inr (i, s + 2)) hc2).choose_spec.right
    have hj1_ne0 : j1 ≠ 0 := by
      intro h0; rw [h0] at hj1_eq; simp [x₀] at hj1_eq
    have hoj : (T.strandPerm ^ (L - j1)) x₀ = .inr (i, s + 2) := by
      have h1 := T.stepOpposite_zpow_strandPerm (j1 : ℤ) x₀
      rw [zpow_natCast, hj1_eq, stepOpposite_inr] at h1
      have ho0 : stepOpposite k n x₀ = x₀ := rfl
      rw [ho0] at h1
      rw [h1]
      calc (T.strandPerm ^ (L - j1)) x₀
          = (T.strandPerm ^ ((L - j1 : ℕ) : ℤ)) x₀ := by rw [zpow_natCast]
        _ = (T.strandPerm ^ (-(j1 : ℤ) + L)) x₀ := by congr 2; omega
        _ = (T.strandPerm ^ (-(j1 : ℤ))) ((T.strandPerm ^ (L : ℤ)) x₀) := by
            rw [zpow_add, Perm.mul_apply]
        _ = (T.strandPerm ^ (-(j1 : ℤ))) x₀ := by rw [hL_zpow]
    have hj2_val : j2 = L - j1 := hinj_idx hj2_lt (by omega) (hj2_eq.trans hoj.symm)
    have hj1_nem : j1 ≠ m := by
      intro hjm
      have heq : (T.strandPerm ^ j1) x₀ = (T.strandPerm ^ j2) x₀ := by
        rw [hj2_val, hjm]; congr 2; omega
      rw [hj1_eq, hj2_eq] at heq
      simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at heq
      fin_cases s <;> simp at heq
    simp only [f, dite_eq_left hc1, dite_eq_left hc2]
    dsimp only [j1, j2] at hj2_val hj1_ne0 hj1_nem
    rw [hj2_val]
    by_cases hlt : (hex_idx (.inr (i, s)) hc1).choose < m <;> simp [hlt, L] <;> omega

/-- Local orientation on a closed strand component containing no outer boundary point. -/
private theorem tg_exists_closed_component_orientation {h₀ : HalfEdge k n}
    (hbd : ¬ ∃ b : Fin (2 * k), T.SameStrandComponent h₀ (.inl b)) :
    ∃ f : HalfEdge k n → Bool,
      (∀ h, Quotient.mk T.strandComponentSetoid h = Quotient.mk T.strandComponentSetoid h₀ →
        f (T.pairing h) = !f h) ∧
      (∀ i s, Quotient.mk T.strandComponentSetoid (.inr (i, s)) =
        Quotient.mk T.strandComponentSetoid h₀ → f (.inr (i, s + 2)) = !f (.inr (i, s))) := by
  classical
  have hdisj : ¬ T.strandPerm.SameCycle h₀ (T.pairing h₀) := by
    intro hc
    obtain ⟨b, hb⟩ := T.exists_inl_of_sameCycle_pairing hc
    exact hbd ⟨b, T.sameStrandComponent_of_sameCycle hb⟩
  have hswap : ∀ {h : HalfEdge k n}, T.SameStrandComponent h₀ h →
      (T.strandPerm.SameCycle h₀ (T.pairing h) ↔ ¬ T.strandPerm.SameCycle h₀ h) := by
    intro h hh
    rcases T.sameCycle_or_sameCycle_pairing_of_sameStrandComponent hh with hc | hc
    · constructor
      · intro hc' _
        rcases hc with ⟨m, hm⟩
        rcases hc' with ⟨r, hr⟩
        apply hdisj
        refine ⟨m + r, ?_⟩
        have h1 := T.pairing_zpow_strandPerm m h₀
        rw [hm, ← hr] at h1
        have h2 := congrArg (T.strandPerm ^ m) h1.symm
        rw [← Perm.mul_apply, ← zpow_add] at h2
        simpa [← Perm.mul_apply, ← zpow_add] using h2.symm
      · intro hnot
        exact absurd hc hnot
    · have hc' : T.strandPerm.SameCycle h₀ (T.pairing h) := by
        rcases hc with ⟨m, hm⟩
        refine ⟨-m, ?_⟩
        rw [← hm, T.pairing_zpow_strandPerm, T.pairing_pairing]
      have hnot : ¬ T.strandPerm.SameCycle h₀ h := by
        intro hc0
        rcases hc with ⟨m, hm⟩
        rcases hc0 with ⟨r, hr⟩
        apply hdisj
        refine ⟨r - m, ?_⟩
        have h1 : (T.strandPerm ^ (-m)) ((T.strandPerm ^ r) h₀) = T.pairing h₀ := by
          rw [hr, ← hm, ← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
            Perm.coe_one, id]
        rw [← Perm.mul_apply, ← zpow_add] at h1
        simpa [sub_eq_add_neg, add_comm] using h1
      exact ⟨fun _ => hnot, fun _ => hc'⟩
  let f : HalfEdge k n → Bool := fun h => decide (T.strandPerm.SameCycle h₀ h)
  refine ⟨f, ?_, ?_⟩
  · intro h hq
    have hh : T.SameStrandComponent h₀ h := (Quotient.eq.mp hq).symm
    dsimp [f]
    by_cases hc : T.strandPerm.SameCycle h₀ h
    · have hnot : ¬ T.strandPerm.SameCycle h₀ (T.pairing h) := by
        rw [hswap hh]; exact not_not.mpr hc
      simp [hc, hnot]
    · have hpos : T.strandPerm.SameCycle h₀ (T.pairing h) := (hswap hh).mpr hc
      simp [hc, hpos]
  · intro i s hq
    have hh : T.SameStrandComponent h₀ (.inr (i, s)) := (Quotient.eq.mp hq).symm
    have hstep : (Sum.inr (i, s + 2) : HalfEdge k n) =
        T.strandPerm (T.pairing (.inr (i, s))) := by
      simp [strandPerm]
    have hsc : T.strandPerm.SameCycle h₀ (.inr (i, s + 2)) ↔
        T.strandPerm.SameCycle h₀ (T.pairing (.inr (i, s))) := by
      rw [hstep]
      exact ⟨fun hc => hc.trans ⟨-1, by simp⟩, fun hc => hc.trans ⟨1, by simp⟩⟩
    dsimp [f]
    by_cases hc : T.strandPerm.SameCycle h₀ (.inr (i, s))
    · have hnot : ¬ T.strandPerm.SameCycle h₀ (.inr (i, s + 2)) := by
        rw [hsc, hswap hh]; exact not_not.mpr hc
      simp [hc, hnot]
    · have hpos : T.strandPerm.SameCycle h₀ (.inr (i, s + 2)) := by
        rw [hsc, hswap hh]; exact hc
      simp [hc, hpos]

/-- Existence of a canonical reference orientation on any tangle diagram `T`, constructed on each
strand component via `strandPerm`-orbits. -/
private theorem exists_reference_orientation : Nonempty T.Orientation := by
  classical
  have hcomp : ∀ C : T.StrandComponent,
      ∃ f : HalfEdge k n → Bool,
        (∀ h, Quotient.mk T.strandComponentSetoid h = C → f (T.pairing h) = !f h) ∧
        (∀ i s, Quotient.mk T.strandComponentSetoid (.inr (i, s)) = C →
          f (.inr (i, s + 2)) = !f (.inr (i, s))) := by
    intro C
    obtain ⟨h₀, rfl⟩ := Quotient.exists_rep C
    by_cases hbd : ∃ b : Fin (2 * k), T.SameStrandComponent h₀ (.inl b)
    · obtain ⟨b₀, hb₀⟩ := hbd
      exact T.tg_exists_open_component_orientation b₀ hb₀
    · exact T.tg_exists_closed_component_orientation hbd
  choose loc hloc_pair hloc_opp using hcomp
  refine ⟨{
    strandOut := fun h => loc (Quotient.mk T.strandComponentSetoid h) h
    out_pairing := fun h => by
      have hq : Quotient.mk T.strandComponentSetoid (T.pairing h) =
          Quotient.mk T.strandComponentSetoid h :=
        Quotient.sound (Relation.EqvGen.symm _ _ (T.sameStrandComponent_pairing h))
      rw [hq]
      exact hloc_pair _ h rfl
    out_opposite := fun i s => by
      have hstep : T.SameStrandComponent (.inr (i, s)) (.inr (i, s + 2)) := by
        simpa [stepOpposite_inr] using T.sameStrandComponent_stepOpposite (.inr (i, s))
      have hq : Quotient.mk T.strandComponentSetoid (.inr (i, s + 2)) =
          Quotient.mk T.strandComponentSetoid (.inr (i, s)) :=
        Quotient.sound (Relation.EqvGen.symm _ _ hstep)
      rw [hq]
      exact hloc_opp _ i s rfl
    circleDir := fun _ => true }⟩

/-- Orientations of `T` are in bijection with Boolean labellings of the components of `T`
(flipping a component relative to a fixed reference orientation). -/
noncomputable def orientationEquivComponentBool : T.Orientation ≃ (T.Component → Bool) := by
  classical
  let ω₀ : T.Orientation := T.exists_reference_orientation.some
  exact
    { toFun := fun ω c =>
        match c with
        | .inl sc =>
          Quotient.liftOn sc
            (fun h => ω.strandOut h == ω₀.strandOut h)
            (fun _ _ hs => Orientation.strandOut_beq_of_sameStrandComponent ω ω₀ hs)
        | .inr c => ω.circleDir c == ω₀.circleDir c
      invFun := fun g =>
        { strandOut := fun h =>
            if g (.inl (Quotient.mk T.strandComponentSetoid h)) then
              ω₀.strandOut h
            else !ω₀.strandOut h
          out_pairing := fun h => by
            have hq : Quotient.mk T.strandComponentSetoid (T.pairing h) =
                Quotient.mk T.strandComponentSetoid h :=
              Quotient.sound (Relation.EqvGen.symm _ _ (T.sameStrandComponent_pairing h))
            rw [hq, ω₀.out_pairing]
            cases g (.inl (Quotient.mk T.strandComponentSetoid h)) <;> simp
          out_opposite := fun i s => by
            have hstep : T.SameStrandComponent (.inr (i, s)) (.inr (i, s + 2)) := by
              simpa [stepOpposite_inr] using T.sameStrandComponent_stepOpposite (.inr (i, s))
            have hq : Quotient.mk T.strandComponentSetoid (.inr (i, s + 2)) =
                Quotient.mk T.strandComponentSetoid (.inr (i, s)) :=
              Quotient.sound (Relation.EqvGen.symm _ _ hstep)
            rw [hq, ω₀.out_opposite]
            cases g (.inl (Quotient.mk T.strandComponentSetoid (.inr (i, s)))) <;> simp
          circleDir := fun c => if g (.inr c) then ω₀.circleDir c else !ω₀.circleDir c }
      left_inv := fun ω => by
        ext h
        · dsimp only
          have aux : ∀ a b : Bool, (if (a == b) = true then b else !b) = a := by decide
          exact aux _ _
        · dsimp only
          have aux : ∀ a b : Bool, (if (a == b) = true then b else !b) = a := by decide
          exact aux _ _
      right_inv := fun g => by
        funext c
        rcases c with sc | c
        · obtain ⟨h, rfl⟩ := Quotient.exists_rep sc
          dsimp only [Quotient.liftOn_mk]
          have aux : ∀ a b : Bool, ((if a = true then b else !b) == b) = a := by decide
          exact aux _ _
        · dsimp only
          have aux : ∀ a b : Bool, ((if a = true then b else !b) == b) = a := by decide
          exact aux _ _ }

/-- A `c`-component tangle diagram `T` has exactly `2 ^ c` orientations. -/
theorem card_orientation : Nat.card T.Orientation = 2 ^ T.componentCount := by
  classical
  have : Finite T.Component := by
    dsimp [Component, StrandComponent]
    infer_instance
  rw [Nat.card_congr T.orientationEquivComponentBool, Nat.card_fun, Nat.card_eq_fintype_card,
    Fintype.card_bool, componentCount]

/-! ### Definition 1.1: Smoothings and Alternately Coloured Smoothings -/

/-- Definition 1.1: An alternately coloured smoothing of a tangle diagram `T` consists of a
smoothing `state` together with a red-green colouring of the components of that smoothing
(constant along diagram arcs and across smoothing arcs at crossings) such that the two arc
segments at every confluence (crossing) have opposite colours. -/
@[ext]
structure AltColoredSmoothing where
  /-- Smoothing choice at each crossing. -/
  state : SmoothingState n
  /-- Colour assigned to each half-edge of the smoothing. -/
  color : HalfEdge k n → Color
  /-- Colour is constant along every arc of `T`. -/
  color_pairing : ∀ h, color (T.pairing h) = color h
  /-- Colour is constant across every smoothing arc at each crossing. -/
  color_smoothing : ∀ i s, color (.inr (i, slotSmoothing (state i) s)) = color (.inr (i, s))
  /-- Alternate colouring condition at every confluence: the two arc segments at crossing `i`
  have opposite colours. -/
  color_confluence : ∀ i s, color (.inr (i, s + 2)) = (color (.inr (i, s))).flip
  /-- Colour assigned to each crossing-free closed circle. -/
  circleColor : Fin T.closedCircles → Color

/-! ### Proposition 1.3 (`prop:main`): Bijection with Orientations -/

/-- From an orientation `ω` of `T`, produce its oriented smoothing state:
`true` (pairing `0-1, 2-3`) if `0` and `1` have opposite directions, `false` (`0-3, 1-2`)
if they have the same direction. -/
def orientedSmoothingState (ω : T.Orientation) : SmoothingState n :=
  fun i => decide (ω.strandOut (.inr (i, 0)) ≠ ω.strandOut (.inr (i, 1)))

theorem orientedSmoothingState_def (ω : T.Orientation) (i : Fin n) :
    T.orientedSmoothingState ω i = decide (ω.strandOut (.inr (i, 0)) ≠ ω.strandOut (.inr (i, 1))) :=
  by rfl

theorem orientation_out_slotSmoothing (ω : T.Orientation) (i : Fin n) (s : Fin 4) :
    ω.strandOut (.inr (i, slotSmoothing (T.orientedSmoothingState ω i) s)) =
      !ω.strandOut (.inr (i, s)) := by
  have h02 := ω.out_opposite i 0
  have h13 := ω.out_opposite i 1
  dsimp [orientedSmoothingState]
  cases h0 : ω.strandOut (.inr (i, 0)) <;>
    cases h1 : ω.strandOut (.inr (i, 1)) <;>
    fin_cases s <;>
    simp_all [Equiv.swap_apply_def]

/-- Forward map of Proposition 1.3: associate to each orientation `ω` its oriented smoothing
coloured by the checkerboard colour of the region on the right of each oriented arc. -/
noncomputable def altColoredSmoothingOfOrientation (ω : T.Orientation) :
    T.AltColoredSmoothing where
  state := T.orientedSmoothingState ω
  color h := if ω.strandOut h then T.rightColor h else (T.rightColor h).flip
  color_pairing h := by
    rw [ω.out_pairing, T.rightColor_pairing]
    cases ω.strandOut h <;> simp
  color_smoothing i s := by
    rw [T.orientation_out_slotSmoothing ω i s, T.rightColor_crossing_slotSmoothing]
    cases ω.strandOut (.inr (i, s)) <;> simp
  color_confluence i s := by
    rw [ω.out_opposite i s, T.rightColor_crossing_add_two]
    cases ω.strandOut (.inr (i, s)) <;> simp
  circleColor c := Color.equivBool.symm (ω.circleDir c)

/-- Inverse map of Proposition 1.3: orient every arc of an alternately coloured smoothing so
that its own colour appears in the region on its right. -/
noncomputable def orientationOfAltColoredSmoothing (α : T.AltColoredSmoothing) : T.Orientation where
  strandOut h := decide (α.color h = T.rightColor h)
  out_pairing h := by
    rw [α.color_pairing, T.rightColor_pairing]
    cases α.color h <;> cases T.rightColor h <;> simp
  out_opposite i s := by
    rw [α.color_confluence, T.rightColor_crossing_add_two]
    cases α.color (.inr (i, s)) <;> cases T.rightColor (.inr (i, s)) <;> simp
  circleDir c := Color.equivBool (α.circleColor c)

/-- Proposition 1.3 (`prop:main`, bijection): the alternately coloured smoothings of any tangle
diagram `T` are in explicit bijective correspondence with the orientations of `T`. -/
noncomputable def altColoredSmoothingEquivOrientation : T.AltColoredSmoothing ≃ T.Orientation where
  toFun := T.orientationOfAltColoredSmoothing
  invFun := T.altColoredSmoothingOfOrientation
  left_inv α := by
    ext i
    · have hsm := α.color_smoothing i 0
      have hrc : T.rightColor (.inr (i, 1)) = (T.rightColor (.inr (i, 0))).flip :=
        T.rightColor_crossing_succ i 0
      simp only [orientationOfAltColoredSmoothing, altColoredSmoothingOfOrientation,
        orientedSmoothingState]
      cases hst : α.state i <;> rw [hst] at hsm
      · have hsm' : α.color (.inr (i, 3)) = α.color (.inr (i, 0)) := by
          simpa [Equiv.swap_apply_def] using hsm
        have h13 := α.color_confluence i 1
        have h1 : α.color (.inr (i, 1)) = (α.color (.inr (i, 0))).flip := by
          have h1' : α.color (.inr (i, 3)) = (α.color (.inr (i, 1))).flip := h13
          rw [hsm'] at h1'
          calc α.color (.inr (i, 1))
              = (α.color (.inr (i, 1))).flip.flip := (Color.flip_flip _).symm
            _ = (α.color (.inr (i, 0))).flip := congrArg Color.flip h1'.symm
        have aux : ∀ c r : Color,
            decide (decide (c = r) ≠ decide (c.flip = r.flip)) = false := by
          intro c r; cases c <;> cases r <;> simp
        simpa [h1, hrc] using aux (α.color (.inr (i, 0))) (T.rightColor (.inr (i, 0)))
      · have hsm' : α.color (.inr (i, 1)) = α.color (.inr (i, 0)) := by
          simpa [Equiv.swap_apply_def] using hsm
        have aux : ∀ c r : Color,
            decide (decide (c = r) ≠ decide (c = r.flip)) = true := by
          intro c r; cases c <;> cases r <;> simp
        simpa [hsm', hrc] using aux (α.color (.inr (i, 0))) (T.rightColor (.inr (i, 0)))
    · have aux : ∀ c r : Color, (if decide (c = r) = true then r else r.flip) = c := by
        intro c r; cases c <;> cases r <;> simp
      exact aux (α.color i) (T.rightColor i)
    · simp only [orientationOfAltColoredSmoothing, altColoredSmoothingOfOrientation]
      exact Color.equivBool.symm_apply_apply _
  right_inv ω := by
    ext h
    · have aux : ∀ (b : Bool) (r : Color),
          decide ((if b = true then r else r.flip) = r) = b := by
        intro b r; cases b <;> cases r <;> simp
      exact aux (ω.strandOut h) (T.rightColor h)
    · simp only [orientationOfAltColoredSmoothing, altColoredSmoothingOfOrientation]
      exact Color.equivBool.apply_symm_apply _

@[simp]
theorem altColoredSmoothingEquivOrientation_apply (α : T.AltColoredSmoothing) :
    T.altColoredSmoothingEquivOrientation α = T.orientationOfAltColoredSmoothing α := by rfl

@[simp]
theorem altColoredSmoothingEquivOrientation_symm_apply (ω : T.Orientation) :
    T.altColoredSmoothingEquivOrientation.symm ω = T.altColoredSmoothingOfOrientation ω := by rfl

/-- Proposition 1.3 (`prop:main`, count): any `c`-component tangle `T` has exactly `2 ^ c`
alternately coloured smoothings. -/
theorem card_altColoredSmoothing :
    Nat.card T.AltColoredSmoothing = 2 ^ T.componentCount := by
  rw [Nat.card_congr T.altColoredSmoothingEquivOrientation, T.card_orientation]

end TangleDiagram

/-! ### Oriented Tangle Diagrams and Proposition 5.1 (`prop:heights`) -/

/-- An oriented tangle diagram: a tangle diagram `T` equipped with a fixed "original"
orientation `orig` (used to fix crossing signs and overall homological height shifts). -/
structure OrientedTangleDiagram (k n : ℕ) extends TangleDiagram k n where
  /-- The fixed original orientation of the tangle diagram. -/
  orig : toTangleDiagram.Orientation

namespace OrientedTangleDiagram

variable {k n : ℕ} (T : OrientedTangleDiagram k n)

/-- Whether crossing `i` carries the `1`-smoothing (B-smoothing) in state `st`:
`false` for the `0`-smoothing `slotSmoothing (T.overPair i)` and `true` for the `1`-smoothing
`slotSmoothing (!T.overPair i)`. -/
def cubeBit (st : SmoothingState n) (i : Fin n) : Bool :=
  decide (st i ≠ T.overPair i)

/-- Sign (`+1` or `-1`) of crossing `i` under the fixed original orientation `T.orig`.
A crossing is positive (`+1`) iff its oriented smoothing is the `0`-smoothing (`A`-smoothing),
and negative (`-1`) iff its oriented smoothing is the `1`-smoothing (`B`-smoothing). -/
def crossingSign (i : Fin n) : ℤ :=
  if T.cubeBit (T.toTangleDiagram.orientedSmoothingState T.orig) i then -1 else 1

/-- Number `n₋` of negative crossings in `T`. -/
def negativeCrossingCount : ℕ :=
  (Finset.univ.filter fun i : Fin n => T.crossingSign i = -1).card

/-- Number `n₊` of positive crossings in `T`. -/
def positiveCrossingCount : ℕ :=
  (Finset.univ.filter fun i : Fin n => T.crossingSign i = 1).card

/-- Normalized homological height of a smoothing state `st`:
`# { i | st i is the 1-smoothing } - n₋`. -/
def homologicalHeight (st : SmoothingState n) : ℤ :=
  ((Finset.univ.filter fun i : Fin n => T.cubeBit st i = true).card : ℤ) -
    (T.negativeCrossingCount : ℤ)

/-- For a chosen orientation `ω`, a half-edge belongs to `T_+` (`agrees = true`) when `ω` agrees
with `T.orig` on its component, and to `T_-` (`agrees = false`) when they disagree. -/
def agreesOnHalfEdge (ω : T.toTangleDiagram.Orientation) (h : HalfEdge k n) : Bool :=
  ω.strandOut h == T.orig.strandOut h

/-- A crossing `i` is a mixed crossing between `T_+` and `T_-` when one of its two strands
agrees with the original orientation and the other disagrees. -/
def isMixedCrossing (ω : T.toTangleDiagram.Orientation) (i : Fin n) : Bool :=
  T.agreesOnHalfEdge ω (.inr (i, 0)) != T.agreesOnHalfEdge ω (.inr (i, 1))

/-- The tangle linking number `lk(T_+, T_-)` as defined in Proposition 5.1: the sum of
`T.crossingSign i` over all crossings `i` between `T_+` and `T_-` (equals `±1` on a single
crossing with one strand reversed, and is additive under planar composition; for closed links
this equals `2` times the classical half-sum linking number). -/
def tangleLinkingNumber (ω : T.toTangleDiagram.Orientation) : ℤ :=
  ∑ i : Fin n, if T.isMixedCrossing ω i then T.crossingSign i else 0

/-- Local height contribution of crossing `i` for orientation `ω` equals its contribution to
`lk(T_+, T_-)`. -/
theorem localHeight_eq_localLk (ω : T.toTangleDiagram.Orientation) (i : Fin n) :
    (if T.cubeBit (T.toTangleDiagram.orientedSmoothingState ω) i = true then (1 : ℤ) else 0) -
      (if T.crossingSign i = -1 then (1 : ℤ) else 0) =
      if T.isMixedCrossing ω i then T.crossingSign i else 0 := by
  have aux : ∀ a0 a1 b0 b1 ov : Bool,
      (if decide (decide (a0 ≠ a1) ≠ ov) = true then (1 : ℤ) else 0) -
        (if (if decide (decide (b0 ≠ b1) ≠ ov) = true then (-1 : ℤ) else 1) = -1 then 1 else 0) =
        if ((a0 == b0) != (a1 == b1)) = true then
          (if decide (decide (b0 ≠ b1) ≠ ov) = true then (-1 : ℤ) else 1)
        else 0 := by decide
  exact aux (ω.strandOut (.inr (i, 0))) (ω.strandOut (.inr (i, 1)))
    (T.orig.strandOut (.inr (i, 0))) (T.orig.strandOut (.inr (i, 1))) (T.overPair i)

theorem cubeBit_def (st : SmoothingState n) (i : Fin n) :
    T.cubeBit st i = decide (st i ≠ T.overPair i) := by rfl

theorem crossingSign_def (i : Fin n) :
    T.crossingSign i =
      if T.cubeBit (T.toTangleDiagram.orientedSmoothingState T.orig) i then -1 else 1 := by rfl

theorem agreesOnHalfEdge_def (ω : T.toTangleDiagram.Orientation) (h : HalfEdge k n) :
    T.agreesOnHalfEdge ω h = (ω.strandOut h == T.orig.strandOut h) := by rfl

theorem isMixedCrossing_def (ω : T.toTangleDiagram.Orientation) (i : Fin n) :
    T.isMixedCrossing ω i =
      (T.agreesOnHalfEdge ω (.inr (i, 0)) != T.agreesOnHalfEdge ω (.inr (i, 1))) := by rfl

theorem crossingSign_eq_one_or_neg_one (i : Fin n) :
    T.crossingSign i = 1 ∨ T.crossingSign i = -1 := by
  unfold crossingSign
  split_ifs <;> simp

theorem homologicalHeight_eq_sum (st : SmoothingState n) :
    T.homologicalHeight st =
      ∑ i : Fin n,
        ((if T.cubeBit st i = true then (1 : ℤ) else 0) -
         (if T.crossingSign i = -1 then (1 : ℤ) else 0)) := by
  unfold homologicalHeight negativeCrossingCount
  rw [Finset.card_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib]

theorem tangleLinkingNumber_def (ω : T.toTangleDiagram.Orientation) :
    T.tangleLinkingNumber ω =
      ∑ i : Fin n, if T.isMixedCrossing ω i then T.crossingSign i else 0 := by rfl

/-- Proposition 5.1 (`prop:heights`): splitting `T` into `T_+` (components where `ω` agrees with
the original orientation) and `T_-` (components where `ω` disagrees), the homological height of
the generator corresponding to `ω` is `lk(T_+, T_-)`. -/
theorem homologicalHeight_eq_tangleLinkingNumber (ω : T.toTangleDiagram.Orientation) :
    T.homologicalHeight (T.toTangleDiagram.altColoredSmoothingOfOrientation ω).state =
      T.tangleLinkingNumber ω := by
  unfold homologicalHeight negativeCrossingCount tangleLinkingNumber
  rw [Finset.card_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact T.localHeight_eq_localLk ω i

end OrientedTangleDiagram

/-! ### Bridge from `TauCeti.PDCode` and `TauCeti.OrientedPDCode` -/

section PDCodeBridge

open TauCeti

/-- Convert any planar `TauCeti.PDCode n` into a closed (`0`-boundary) `TangleDiagram 0 n`. -/
def toTangleDiagramOfPDCode {n : ℕ} (D : PDCode n) (hD : D.IsPlanar) : TangleDiagram 0 n where
  pairing := (pdCodeHalfEdgeEquiv D).permCongr D.edgePair.val
  pairing_apply_apply h := by
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    have hinv : D.edgePair.val (D.edgePair.val ((pdCodeHalfEdgeEquiv D).symm h)) =
        (pdCodeHalfEdgeEquiv D).symm h := D.edgePair.prop.apply_apply _
    rw [hinv, Equiv.apply_symm_apply]
  pairing_ne h heq := by
    have h1 := congrArg (pdCodeHalfEdgeEquiv D).symm heq
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply] at h1
    exact (isPerfectMatching_iff.mp D.edgePair.prop).right _ h1
  isPlanar := (isPlanarWiring_pdCode_iff D).mpr hD
  overPair := D.overPair
  closedCircles := D.crossinglessComponentCount

theorem toTangleDiagramOfPDCode_pairing {n : ℕ} (D : PDCode n) (hD : D.IsPlanar) :
    (toTangleDiagramOfPDCode D hD).pairing = (pdCodeHalfEdgeEquiv D).permCongr D.edgePair.val := by
  rfl

theorem toTangleDiagramOfPDCode_overPair {n : ℕ} (D : PDCode n) (hD : D.IsPlanar) :
    (toTangleDiagramOfPDCode D hD).overPair = D.overPair := by rfl

theorem toTangleDiagramOfPDCode_closedCircles {n : ℕ} (D : PDCode n) (hD : D.IsPlanar) :
    (toTangleDiagramOfPDCode D hD).closedCircles = D.crossinglessComponentCount := by rfl

/-- Convert any planar `TauCeti.OrientedPDCode n` into a closed `OrientedTangleDiagram 0 n`. -/
def toOrientedTangleDiagram {n : ℕ} (D : OrientedPDCode n) (hD : D.toPDCode.IsPlanar) :
    OrientedTangleDiagram 0 n where
  toTangleDiagram := toTangleDiagramOfPDCode D.toPDCode hD
  orig :=
    { strandOut := fun h => D.orientation ((pdCodeHalfEdgeEquiv D.toPDCode).symm h)
      out_pairing := fun h => by
        simp only [toTangleDiagramOfPDCode, Equiv.permCongr_apply, Equiv.symm_apply_apply]
        exact D.orientation_edgePair _
      out_opposite := fun i s => by
        simp only [pdCodeHalfEdgeEquiv_symm_inr]
        exact D.orientation_crossing_of_add_two_eq i rfl
      circleDir := fun _ => true }

theorem toOrientedTangleDiagram_toTangleDiagram {n : ℕ} (D : OrientedPDCode n)
    (hD : D.toPDCode.IsPlanar) :
    (toOrientedTangleDiagram D hD).toTangleDiagram = toTangleDiagramOfPDCode D.toPDCode hD := by
  rfl

@[simp]
theorem toOrientedTangleDiagram_crossingSign {n : ℕ} (D : OrientedPDCode n)
    (hD : D.toPDCode.IsPlanar) (i : Fin n) :
    (toOrientedTangleDiagram D hD).crossingSign i = D.crossingSign i := by
  rw [OrientedTangleDiagram.crossingSign_def, OrientedTangleDiagram.cubeBit_def,
    TangleDiagram.orientedSmoothingState_def, D.crossingSign_def]
  simp only [toOrientedTangleDiagram, toTangleDiagramOfPDCode, pdCodeHalfEdgeEquiv_symm_inr]
  cases D.orientation (D.crossing i 0) <;> cases D.orientation (D.crossing i 1) <;>
    cases D.overPair i <;> decide

theorem toOrientedTangleDiagram_negativeCrossingCount {n : ℕ} (D : OrientedPDCode n)
    (hD : D.toPDCode.IsPlanar) :
    (toOrientedTangleDiagram D hD).negativeCrossingCount = D.negativeCrossingCount := by
  simp only [OrientedTangleDiagram.negativeCrossingCount, D.negativeCrossingCount_def,
    toOrientedTangleDiagram_crossingSign]

theorem toOrientedTangleDiagram_positiveCrossingCount {n : ℕ} (D : OrientedPDCode n)
    (hD : D.toPDCode.IsPlanar) :
    (toOrientedTangleDiagram D hD).positiveCrossingCount = D.positiveCrossingCount := by
  simp only [OrientedTangleDiagram.positiveCrossingCount, D.positiveCrossingCount_def,
    toOrientedTangleDiagram_crossingSign]

/-- Canonical bijection between the link components of `toOrientedTangleDiagram D hD` and
`D.Component`. -/
noncomputable def toOrientedTangleDiagramComponentEquiv {n : ℕ} (D : OrientedPDCode n)
    (hD : D.toPDCode.IsPlanar) :
    (toOrientedTangleDiagram D hD).toTangleDiagram.Component ≃ D.Component := by
  let T := (toOrientedTangleDiagram D hD).toTangleDiagram
  let eH : HalfEdge 0 n ≃ Fin (4 * n) := (pdCodeHalfEdgeEquiv D.toPDCode).symm
  have heH_pair : ∀ h : HalfEdge 0 n, eH (T.pairing h) = D.edgePair.val (eH h) := fun h => by
    simp [T, eH, toOrientedTangleDiagram, toTangleDiagramOfPDCode, Equiv.permCongr_apply]
  have heH_opp : ∀ h : HalfEdge 0 n, eH (stepOpposite 0 n h) = D.crossingTurn (eH h) := fun h => by
    rcases h with b | ⟨i, s⟩
    · exact Fin.elim0 b
    · simp only [eH, stepOpposite_inr, pdCodeHalfEdgeEquiv_symm_inr,
        D.toPDCode.crossing_apply i s, D.toPDCode.crossingTurn_crossing,
        oppositeCrossingSlot_apply]
  have hcomp_sound : ∀ h₁ h₂ : HalfEdge 0 n, T.SameStrandComponent h₁ h₂ →
      D.crossingComponentOfHalfEdge (eH h₁) = D.crossingComponentOfHalfEdge (eH h₂) := by
    intro h₁ h₂ hrel
    induction hrel with
    | rel x y hxy =>
      rcases hxy with rfl | rfl
      · rw [heH_pair, D.crossingComponentOfHalfEdge_edgePair]
      · rw [heH_opp, D.crossingComponentOfHalfEdge_crossingTurn]
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hsame_of_out : ∀ (x y : {h : Fin (4 * n) // D.orientation h = true}),
      D.componentPermOutgoing.SameCycle x y →
      T.SameStrandComponent (eH.symm x.val) (eH.symm y.val) := by
    intro x y hsc
    have hstep : ∀ z : {h : Fin (4 * n) // D.orientation h = true},
        T.SameStrandComponent (eH.symm z.val) (eH.symm (D.componentPermOutgoing z).val) := by
      intro z
      have h1 : (D.componentPermOutgoing z).val = D.crossingTurn (D.edgePair.val z.val) := by
        simp only [D.componentPermOutgoing_apply, PDCode.componentPerm_apply]
      have hp : T.pairing (eH.symm z.val) = eH.symm (D.edgePair.val z.val) :=
        eH.injective (by rw [heH_pair, eH.apply_symm_apply, eH.apply_symm_apply])
      have ho : stepOpposite 0 n (eH.symm (D.edgePair.val z.val)) =
          eH.symm (D.crossingTurn (D.edgePair.val z.val)) :=
        eH.injective (by rw [heH_opp, eH.apply_symm_apply, eH.apply_symm_apply])
      rw [h1, ← ho, ← hp]
      exact Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.rel _ _ (Or.inl rfl))
        (Relation.EqvGen.rel _ _ (Or.inr rfl))
    rcases hsc with ⟨m, rfl⟩
    induction m with
    | zero => exact Relation.EqvGen.refl _
    | succ k ih =>
      have hz : (D.componentPermOutgoing ^ ((k : ℤ) + 1)) x =
          D.componentPermOutgoing ((D.componentPermOutgoing ^ (k : ℤ)) x) := by
        rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]
      rw [hz]
      exact Relation.EqvGen.trans _ _ _ ih (hstep _)
    | pred k ih =>
      have hz : D.componentPermOutgoing ((D.componentPermOutgoing ^ (-(k : ℤ) - 1)) x) =
          (D.componentPermOutgoing ^ (-(k : ℤ))) x := by
        rw [← Perm.mul_apply, ← zpow_one_add]
        congr 2; omega
      exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.symm _ _ (hz ▸ hstep _))
  let eStrand : T.StrandComponent ≃ D.CrossingComponent :=
    { toFun := Quotient.lift (fun h => D.crossingComponentOfHalfEdge (eH h))
        (fun _ _ hrel => hcomp_sound _ _ hrel)
      invFun := Quotient.lift (fun x => Quotient.mk _ (eH.symm x.val))
        (fun x y hxy => Quotient.sound (hsame_of_out x y hxy))
      left_inv := fun q => by
        induction q using Quotient.inductionOn with
        | _ h =>
          rw [Quotient.lift_mk]
          by_cases ho : D.orientation (eH h) = true
          · rw [D.crossingComponentOfHalfEdge_of_outgoing _ ho, Quotient.lift_mk]
            apply Quotient.sound
            rw [eH.symm_apply_apply]
          · have hfalse : D.orientation (eH h) = false := by
              cases hh : D.orientation (eH h) <;> simp_all
            rw [D.crossingComponentOfHalfEdge_of_incoming _ hfalse, Quotient.lift_mk]
            apply Quotient.sound
            have hp : eH.symm (D.edgePair.val (eH h)) = T.pairing h :=
              eH.injective (by rw [eH.apply_symm_apply, heH_pair])
            rw [hp]
            exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
      right_inv := fun q => by
        induction q using Quotient.inductionOn with
        | _ x =>
          rw [Quotient.lift_mk, Quotient.lift_mk, eH.apply_symm_apply,
            D.crossingComponentOfHalfEdge_of_outgoing _ x.property] }
  exact Equiv.sumCongr eStrand (Equiv.refl (Fin D.crossinglessComponentCount))

theorem toOrientedTangleDiagram_componentCount {n : ℕ} (D : OrientedPDCode n)
    (hD : D.toPDCode.IsPlanar) :
    (toOrientedTangleDiagram D hD).toTangleDiagram.componentCount =
      D.toPDCode.componentCount := by
  rw [TangleDiagram.componentCount_def,
    Nat.card_congr (toOrientedTangleDiagramComponentEquiv D hD), D.card_component]

/-- Given a subset `S : Finset D.Component` of link components to reverse, construct the
corresponding orientation of `toOrientedTangleDiagram D hD`. -/
noncomputable def orientationOfReversedComponents {n : ℕ} (D : OrientedPDCode n)
    (hD : D.toPDCode.IsPlanar) (S : Finset D.Component) :
    (toOrientedTangleDiagram D hD).toTangleDiagram.Orientation where
  strandOut h :=
    if D.componentOfHalfEdge ((pdCodeHalfEdgeEquiv D.toPDCode).symm h) ∈ S then
      !D.orientation ((pdCodeHalfEdgeEquiv D.toPDCode).symm h)
    else
      D.orientation ((pdCodeHalfEdgeEquiv D.toPDCode).symm h)
  out_pairing h := by
    have hp : (pdCodeHalfEdgeEquiv D.toPDCode).symm
        ((toOrientedTangleDiagram D hD).toTangleDiagram.pairing h) =
        D.edgePair.val ((pdCodeHalfEdgeEquiv D.toPDCode).symm h) := by
      simp [toOrientedTangleDiagram, toTangleDiagramOfPDCode, Equiv.permCongr_apply]
    rw [hp, D.componentOfHalfEdge_edgePair, D.orientation_edgePair]
    split_ifs <;> rfl
  out_opposite i s := by
    simp only [pdCodeHalfEdgeEquiv_symm_inr]
    have hturn : D.crossing i (s + 2) = D.crossingTurn (D.crossing i s) := by
      rw [D.toPDCode.crossing_apply i s, D.toPDCode.crossingTurn_crossing,
        oppositeCrossingSlot_apply]
    rw [hturn, D.componentOfHalfEdge_crossingTurn, ← hturn,
      D.orientation_crossing_of_add_two_eq i rfl]
    split_ifs <;> rfl
  circleDir c := by classical exact decide (Sum.inr c ∉ S)

/-- Sum of `D.overLinkingNumber K L` over disjoint component subsets `A` and `B`. -/
private theorem tg_sum_overLinkingNumber_disjoint {n : ℕ} (D : OrientedPDCode n)
    (A B : Finset D.Component) (hdisj : Disjoint A B) :
    ∑ K ∈ A, ∑ L ∈ B, D.overLinkingNumber K L =
      ∑ i : Fin n,
        if D.overComponent i ∈ A ∧ D.underComponent i ∈ B then D.crossingSign i else 0 := by
  have hinner : ∀ K ∈ A, ∑ L ∈ B, D.overLinkingNumber K L =
      ∑ i : Fin n,
        if D.overComponent i = K ∧ D.underComponent i ∈ B then D.crossingSign i else 0 := by
    intro K hK
    trans ∑ L ∈ B, ∑ i : Fin n,
        if D.overComponent i = K ∧ D.underComponent i = L then D.crossingSign i else 0
    · refine Finset.sum_congr rfl fun L hL => ?_
      have hne : K ≠ L := fun h => Finset.disjoint_left.mp hdisj hK (h ▸ hL)
      exact D.overLinkingNumber_of_ne hne
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hA : D.overComponent i = K
      · by_cases hB : D.underComponent i ∈ B
        · rw [Finset.sum_eq_single (D.underComponent i)]
          · simp [hA, hB]
          · intro L _ hL; simp [hL.symm]
          · intro h; exact absurd hB h
        · simp only [hA, hB, and_false, ↓reduceIte]
          refine Finset.sum_eq_zero fun L hL => ?_
          have hne : D.underComponent i ≠ L := fun h => hB (h ▸ hL)
          simp [hne]
      · simp [hA]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hA : D.overComponent i ∈ A
  · rw [Finset.sum_eq_single (D.overComponent i)]
    · simp [hA]
    · intro K _ hK; simp [hK.symm]
    · intro h; exact absurd hA h
  · simp only [hA, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun K hK => ?_
    have hne : D.overComponent i ≠ K := fun h => hA (h ▸ hK)
    simp [hne]

/-- For any subset `S : Finset D.Component` of reversed components, the tangle linking number of
`orientationOfReversedComponents D hD S` equals the sum of `D.doubledLinkingNumber K L` over
pairs `(K, L) ∈ S × Sᶜ` (for a 2-component link with `S = {K}`, this is literally
`D.doubledLinkingNumber K L`). -/
theorem tangleLinkingNumber_orientationOfReversedComponents {n : ℕ} (D : OrientedPDCode n)
    (hD : D.toPDCode.IsPlanar) (S : Finset D.Component) :
    (toOrientedTangleDiagram D hD).tangleLinkingNumber
        (orientationOfReversedComponents D hD S) =
      ∑ K ∈ S, ∑ L ∈ Sᶜ, D.doubledLinkingNumber K L := by
  have hterm : ∀ i : Fin n,
      (if (toOrientedTangleDiagram D hD).isMixedCrossing
          (orientationOfReversedComponents D hD S) i then
        (toOrientedTangleDiagram D hD).crossingSign i else 0) =
      (if D.overComponent i ∈ S ∧ D.underComponent i ∈ Sᶜ then D.crossingSign i else 0) +
      (if D.overComponent i ∈ Sᶜ ∧ D.underComponent i ∈ S then D.crossingSign i else 0) := by
    intro i
    rw [toOrientedTangleDiagram_crossingSign, OrientedTangleDiagram.isMixedCrossing_def,
      OrientedTangleDiagram.agreesOnHalfEdge_def, OrientedTangleDiagram.agreesOnHalfEdge_def]
    have hag : ∀ s : Fin 4,
        ((orientationOfReversedComponents D hD S).strandOut (.inr (i, s)) ==
          (toOrientedTangleDiagram D hD).orig.strandOut (.inr (i, s))) =
        decide (D.componentOfHalfEdge (D.crossing i s) ∉ S) := by
      intro s
      dsimp only [orientationOfReversedComponents, toOrientedTangleDiagram]
      rw [pdCodeHalfEdgeEquiv_symm_inr]
      by_cases hmem : D.componentOfHalfEdge (D.crossing i s) ∈ S
      · simp only [hmem, ↓reduceIte, not_true_eq_false, decide_false]
        cases D.orientation (D.crossing i s) <;> rfl
      · simp only [hmem, ↓reduceIte, not_false_eq_true, decide_true, beq_self_eq_true]
    rw [hag 0, hag 1]
    have hover := D.overComponent_eq_crossing i
    have hunder := D.underComponent_eq_crossing i
    cases hop : D.overPair i <;> rw [hop] at hover hunder <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at hover hunder
    · rw [← hover, ← hunder]
      by_cases h1 : D.overComponent i ∈ S <;> by_cases h2 : D.underComponent i ∈ S <;>
        simp [h1, h2]
    · rw [← hover, ← hunder]
      by_cases h1 : D.overComponent i ∈ S <;> by_cases h2 : D.underComponent i ∈ S <;>
        simp [h1, h2]
  rw [OrientedTangleDiagram.tangleLinkingNumber_def]
  calc ∑ i : Fin n, (if (toOrientedTangleDiagram D hD).isMixedCrossing
          (orientationOfReversedComponents D hD S) i then
        (toOrientedTangleDiagram D hD).crossingSign i else 0)
      = ∑ i : Fin n,
          ((if D.overComponent i ∈ S ∧ D.underComponent i ∈ Sᶜ then D.crossingSign i else 0) +
           (if D.overComponent i ∈ Sᶜ ∧ D.underComponent i ∈ S then D.crossingSign i else 0)) :=
        Finset.sum_congr rfl fun i _ => hterm i
    _ = (∑ i : Fin n,
          if D.overComponent i ∈ S ∧ D.underComponent i ∈ Sᶜ then D.crossingSign i else 0) +
        (∑ i : Fin n,
          if D.overComponent i ∈ Sᶜ ∧ D.underComponent i ∈ S then D.crossingSign i else 0) :=
        Finset.sum_add_distrib
    _ = (∑ K ∈ S, ∑ L ∈ Sᶜ, D.overLinkingNumber K L) +
        (∑ K ∈ S, ∑ L ∈ Sᶜ, D.overLinkingNumber L K) := by
        congr 1
        · exact (tg_sum_overLinkingNumber_disjoint D S Sᶜ disjoint_compl_right).symm
        · rw [Finset.sum_comm]
          exact (tg_sum_overLinkingNumber_disjoint D Sᶜ S disjoint_compl_left).symm
    _ = ∑ K ∈ S, ∑ L ∈ Sᶜ, D.doubledLinkingNumber K L := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun K _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun L _ => (D.doubledLinkingNumber_def K L).symm

/-- `toOrientedTangleDiagramComponentEquiv` maps the strand component of a half-edge `h` to
`D.componentOfHalfEdge ((pdCodeHalfEdgeEquiv D.toPDCode).symm h)`. -/
private theorem toOrientedTangleDiagramComponentEquiv_inl_mk {n : ℕ} (D : OrientedPDCode n)
    (hD : D.toPDCode.IsPlanar) (h : HalfEdge 0 n) :
    toOrientedTangleDiagramComponentEquiv D hD
        (.inl (Quotient.mk (toOrientedTangleDiagram D hD).toTangleDiagram.strandComponentSetoid
          h)) =
      D.componentOfHalfEdge ((pdCodeHalfEdgeEquiv D.toPDCode).symm h) := by
  let x := (pdCodeHalfEdgeEquiv D.toPDCode).symm h
  -- Unfold `toOrientedTangleDiagramComponentEquiv` on the left summand.
  change Sum.inl (D.crossingComponentOfHalfEdge x) = D.componentOfHalfEdge x
  by_cases ho : D.orientation x = true
  · rw [D.componentOfHalfEdge_of_orientation_true ho,
      D.crossingComponentOfHalfEdge_of_outgoing x ho, D.componentOfOutgoing_def]
  · have hf : D.orientation x = false := by cases hh : D.orientation x <;> simp_all
    rw [D.componentOfHalfEdge_of_orientation_false hf,
      D.crossingComponentOfHalfEdge_of_incoming x hf, D.componentOfOutgoing_def]

/-- Bijection between subsets `S : Finset D.Component` of components to reverse and orientations
of `toOrientedTangleDiagram D hD`, extending `orientationOfReversedComponents`. -/
noncomputable def reversedComponentsEquivOrientation {n : ℕ} (D : OrientedPDCode n)
    (hD : D.toPDCode.IsPlanar) :
    Finset D.Component ≃ (toOrientedTangleDiagram D hD).toTangleDiagram.Orientation := by
  classical
  let T := toOrientedTangleDiagram D hD
  let eC := toOrientedTangleDiagramComponentEquiv D hD
  let isRev : T.toTangleDiagram.Orientation → T.toTangleDiagram.Component → Bool := fun ω c =>
    match c with
    | .inl sc =>
      Quotient.liftOn sc
        (fun h => ω.strandOut h != T.orig.strandOut h)
        (fun _ _ hs => by
          have hbeq := TangleDiagram.Orientation.strandOut_beq_of_sameStrandComponent ω T.orig hs
          simpa [bne] using congrArg not hbeq)
    | .inr ci => ω.circleDir ci != T.orig.circleDir ci
  exact
    { toFun := orientationOfReversedComponents D hD
      invFun := fun ω => Finset.univ.filter fun K => isRev ω (eC.symm K) = true
      left_inv := fun S => by
        ext K
        rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and]
        have hK : eC (eC.symm K) = K := eC.apply_symm_apply K
        cases hc : eC.symm K with
        | inl sc =>
          obtain ⟨h, rfl⟩ := Quotient.exists_rep sc
          have hcomp : D.componentOfHalfEdge ((pdCodeHalfEdgeEquiv D.toPDCode).symm h) = K := by
            rw [← toOrientedTangleDiagramComponentEquiv_inl_mk D hD h, ← hc]
            exact hK
          -- Unfold `isRev` on a quotient strand class.
          change ((orientationOfReversedComponents D hD S).strandOut h != T.orig.strandOut h) =
              true ↔ K ∈ S
          dsimp only [orientationOfReversedComponents, T, toOrientedTangleDiagram]
          rw [hcomp]
          by_cases hmem : K ∈ S <;> simp [hmem]
        | inr ci =>
          have hcomp : (Sum.inr ci : D.Component) = K := by
            rw [← hK, hc]; rfl
          -- Unfold `isRev` on a crossing-free closed circle.
          change ((orientationOfReversedComponents D hD S).circleDir ci != T.orig.circleDir ci) =
              true ↔ K ∈ S
          rw [← hcomp]
          dsimp only [orientationOfReversedComponents, T, toOrientedTangleDiagram]
          by_cases hmem : (Sum.inr ci : D.Component) ∈ S
          · simp only [hmem, iff_true, bne_iff_ne, ne_eq, Bool.not_eq_true]
            exact decide_eq_false (not_not.mpr hmem)
          · simp only [hmem, iff_false, bne_iff_ne, ne_eq, not_not]
            exact decide_eq_true hmem
      right_inv := fun ω => by
        ext h
        · dsimp only [orientationOfReversedComponents]
          have hmem :
              D.componentOfHalfEdge ((pdCodeHalfEdgeEquiv D.toPDCode).symm h) ∈
                Finset.univ.filter (fun K => isRev ω (eC.symm K) = true) ↔
              (ω.strandOut h != T.orig.strandOut h) = true := by
            rw [Finset.mem_filter]
            simp only [Finset.mem_univ, true_and,
              ← toOrientedTangleDiagramComponentEquiv_inl_mk D hD h, eC, Equiv.symm_apply_apply]
            rfl
          simp only [hmem]
          -- Identify `D.orientation (eH h)` with `T.orig.strandOut h`.
          change (if (ω.strandOut h != T.orig.strandOut h) = true then
              !T.orig.strandOut h else T.orig.strandOut h) = ω.strandOut h
          cases ω.strandOut h <;> cases T.orig.strandOut h <;> rfl
        · dsimp only [orientationOfReversedComponents]
          have hsymm : eC.symm (Sum.inr h : D.Component) = .inr h :=
            eC.injective (by rw [eC.apply_symm_apply]; rfl)
          have hmem :
              (Sum.inr h : D.Component) ∈
                Finset.univ.filter (fun K => isRev ω (eC.symm K) = true) ↔
              (ω.circleDir h != true) = true := by
            rw [Finset.mem_filter]
            simp only [Finset.mem_univ, true_and, hsymm]
            rfl
          by_cases hc : ω.circleDir h = true
          · have hnot : (Sum.inr h : D.Component) ∉
                Finset.univ.filter (fun K => isRev ω (eC.symm K) = true) := by
              rw [hmem, hc]; decide
            simp only [hc, decide_eq_true_eq]
            exact hnot
          · have hfalse : ω.circleDir h = false := by cases hh : ω.circleDir h <;> simp_all
            have hin : (Sum.inr h : D.Component) ∈
                Finset.univ.filter (fun K => isRev ω (eC.symm K) = true) := by
              rw [hmem, hfalse]; decide
            simp only [hfalse, decide_eq_false_iff_not, not_not]
            exact hin }

@[simp]
theorem reversedComponentsEquivOrientation_apply {n : ℕ} (D : OrientedPDCode n)
    (hD : D.toPDCode.IsPlanar) (S : Finset D.Component) :
    reversedComponentsEquivOrientation D hD S = orientationOfReversedComponents D hD S := by
  rfl

end PDCodeBridge

end Papers.arxiv_math_0606542
