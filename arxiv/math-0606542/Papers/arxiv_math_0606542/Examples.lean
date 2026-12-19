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

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Data.Rat.Cast.CharZero
public import PaperLib.KnotTheory.PDCode.Alternating
public import Papers.arxiv_math_0606542.StandardLee

import Mathlib.Data.Fintype.Card

/-!
# Concrete Non-Vacuous Examples and Witnesses

This module constructs concrete planar diagrams and unconditional non-vacuous witnesses exercising
all main theorems of Bar-Natan and Morrison (arXiv:math/0606542v4):

1. **Unknot** (`unknotDiagram`): `0` crossings, `1` closed circle, `1` component, Lee homology
   over `ℚ` concentrated in degree `0` with dimension `2 = 2^1`.
2. **Single positive and negative crossings** (`posCrossingDiagram`, `negCrossingDiagram`):
   `4`-boundary-point, `1`-crossing planar tangles with explicit Theorem 1.2 homotopy equivalences
   in `Kom(Mat_(Karoubi (Cob1 ℚ 2)))` and `Kom(Karoubi (Mat_ (Cob1 ℚ 2)))`, including the
   base-category `khovanovLeeBaseComplex` and `khovanovLeeBaseHomotopyEquivAltColoredKaroubiMat`.
3. **Positive Hopf link** (`posHopfLinkDiagram`): `2`-crossing, `2`-component planar link whose
   `4`-dimensional Lee homology splits as `2` in degree `0` and `2` in degree `2`.
4. **Whitehead link** (`whiteheadLinkDiagram`, Figure 2 of the paper): `5`-crossing,
   `2`-component planar link with zero linking number (`tangleLinkingNumber ω = 0` for all
   orientations `ω`), so all `4 = 2^2` generators of Lee homology sit in homological degree `0`.
5. **Right-handed trefoil (`TauCeti.rightHandedTrefoilPDCode`)**: genuine `TauCeti.OrientedPDCode`
   bridge witness exercising `toOrientedTangleDiagram`, `standardLeeComplex`,
   `standardLeeComplexIsoLeeChainComplex`, and `finsum_finrank_standardLeeHomology_eq_two_pow`.
6. **Algebraic and categorical witnesses**: non-vacuous instantiations of Proposition 3.2
   (`karoubiDecompIso`) and Lemma 4.1 (`elementary_algebra`) in `Cob1 ℚ 0`.
-/

public section

namespace Papers.arxiv_math_0606542

open CategoryTheory CategoryTheory.Idempotents Equiv Equiv.Perm TauCeti

private theorem sameStrand_opp {k n : ℕ} (T : TangleDiagram k n) (i : Fin n) (s : Fin 4) :
    T.SameStrandComponent (.inr (i, s)) (.inr (i, s + 2)) := by
  simpa using T.sameStrandComponent_stepOpposite (.inr (i, s))

/-! ### Planarity Verification Helpers for Concrete Diagrams -/

private theorem orbitCount_eq_of_invariants {α : Type*} {m : ℕ} (σ : Perm α)
    (f : α → Fin m) (rep : Fin m → α) (hinv : ∀ x, f (σ x) = f x) (hrep : ∀ j, f (rep j) = j)
    (hcyc : ∀ x, σ.SameCycle x (rep (f x))) :
    orbitCount σ = m := by
  rw [orbitCount_def]
  have hsound : ∀ x y, σ.SameCycle x y → f x = f y := by
    intro x y ⟨t, ht⟩
    subst ht
    induction t using Int.induction_on with
    | zero => rfl
    | succ r ih => rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, hinv, ih]
    | pred r ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Perm.mul_apply]
      have h1 := hinv (σ⁻¹ ((σ ^ (-(r : ℤ))) x))
      rw [perm_apply_inv] at h1
      exact ih.trans h1
  let e : Quotient (Perm.SameCycle.setoid σ) ≃ Fin m :=
    { toFun := Quotient.lift f hsound
      invFun := fun j => Quotient.mk (Perm.SameCycle.setoid σ) (rep j)
      left_inv := fun q => by
        obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        exact Quotient.sound (hcyc x).symm
      right_inv := fun j => hrep j }
  exact (Nat.card_congr e).trans (Nat.card_fin m)

private theorem card_monodromy_eq_one_of_connected {α : Type*} (σ₀ σ₁ : Perm α)
    (x₀ : α)
    (hconn : ∀ x : α,
      MulAction.orbitRel (Subgroup.closure {σ₀, σ₁}) α x x₀) :
    Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure {σ₀, σ₁}) α) = 1 := by
  have : Nonempty (MulAction.orbitRel.Quotient (Subgroup.closure {σ₀, σ₁}) α) :=
    ⟨Quotient.mk _ x₀⟩
  have : Subsingleton (MulAction.orbitRel.Quotient (Subgroup.closure {σ₀, σ₁}) α) :=
    ⟨fun a b => by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep a
      obtain ⟨y, rfl⟩ := Quotient.exists_rep b
      exact (Quotient.sound (hconn x)).trans (Quotient.sound (hconn y)).symm⟩
  exact Nat.card_unique

private theorem orbitRel_step {α : Type*} (σ₀ σ₁ : Perm α) {g : Perm α}
    (hg : g ∈ Subgroup.closure ({σ₀, σ₁} : Set (Perm α))) (x : α) :
    MulAction.orbitRel (Subgroup.closure {σ₀, σ₁}) α (g x) x :=
  ⟨⟨g, hg⟩, rfl⟩

private theorem orbitRel_mem_left {α : Type*} (σ₀ σ₁ : Perm α) (x : α) :
    MulAction.orbitRel (Subgroup.closure {σ₀, σ₁}) α (σ₀ x) x :=
  orbitRel_step σ₀ σ₁ (Subgroup.subset_closure (by simp)) x

private theorem orbitRel_mem_right {α : Type*} (σ₀ σ₁ : Perm α) (x : α) :
    MulAction.orbitRel (Subgroup.closure {σ₀, σ₁}) α (σ₁ x) x :=
  orbitRel_step σ₀ σ₁ (Subgroup.subset_closure (by simp)) x

private theorem sameCycle_of_iterate {α : Type*} (σ : Perm α) {x y : α} (t : ℕ)
    (h : (σ^[t]) x = y) : σ.SameCycle x y :=
  ⟨(t : ℤ), by simpa only [zpow_natCast, Perm.coe_pow] using h⟩

private theorem orbitCount_diagramRotation_closed (n : ℕ) :
    orbitCount (diagramRotation 0 n) = n := by
  refine orbitCount_eq_of_invariants (diagramRotation 0 n)
    (fun h => match h with | .inl b => Fin.elim0 b | .inr (i, _) => i)
    (fun i => .inr (i, 0)) ?_ (fun _ => rfl) ?_
  · intro h; rcases h with b | ⟨i, s⟩
    · exact Fin.elim0 b
    · simp only [diagramRotation_inr]
  · intro h; rcases h with b | ⟨i, s⟩
    · exact Fin.elim0 b
    · fin_cases s
      · exact sameCycle_of_iterate _ 0 rfl
      · exact sameCycle_of_iterate _ 3 (by
          simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, diagramRotation_inr]
          rfl)
      · exact sameCycle_of_iterate _ 2 (by
          simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, diagramRotation_inr]
          rfl)
      · exact sameCycle_of_iterate _ 1 (by
          simp only [Function.iterate_one, diagramRotation_inr]; rfl)

private theorem orbitRel_sameCrossing {k n : ℕ} (w : Perm (HalfEdge k n)) (i : Fin n) (s : Fin 4) :
    MulAction.orbitRel (Subgroup.closure {diagramRotation k n, w}) (HalfEdge k n)
      (.inr (i, s)) (.inr (i, 0)) := by
  let r := (MulAction.orbitRel (Subgroup.closure {diagramRotation k n, w}) (HalfEdge k n))
  have hstep : ∀ s' : Fin 4, r (.inr (i, finRotate 4 s')) (.inr (i, s')) := fun s' => by
    have h := orbitRel_mem_left (diagramRotation k n) w (.inr (i, s'))
    simpa only [diagramRotation_inr] using h
  have h1 := hstep 0
  have h2 := r.trans (hstep 1) h1
  have h3 := r.trans (hstep 2) h2
  fin_cases s
  · exact r.refl _
  · exact h1
  · exact h2
  · exact h3

/-! ### Example 1: The Unknot (`k = 0, n = 0, closedCircles = 1`) -/

/-- The crossing-free unknot diagram (`0` boundary points, `0` crossings, `1` closed circle). -/
def unknotDiagram : OrientedTangleDiagram 0 0 where
  pairing := 1
  pairing_apply_apply h := by rcases h with b | ⟨i, _⟩ <;> exact Fin.elim0 ‹_›
  pairing_ne h := by rcases h with b | ⟨i, _⟩ <;> exact Fin.elim0 ‹_›
  isPlanar := by
    rw [isPlanarWiring_iff, isPlanarPair_iff]
    have : IsEmpty (HalfEdge 0 0) := ⟨fun h => by rcases h with b | ⟨i, _⟩ <;> exact Fin.elim0 ‹_›⟩
    have h0 : ∀ σ : Perm (HalfEdge 0 0), orbitCount σ = 0 := fun σ => by
      rw [orbitCount_def]
      have : IsEmpty (Quotient (Perm.SameCycle.setoid σ)) :=
        ⟨fun q => by obtain ⟨x, _⟩ := Quotient.exists_rep q; exact isEmptyElim x⟩
      exact Nat.card_eq_zero.mpr (Or.inl inferInstance)
    have hm : Nat.card (MulAction.orbitRel.Quotient
        (Subgroup.closure ({diagramRotation 0 0, (1 : Perm (HalfEdge 0 0))} : Set _))
        (HalfEdge 0 0)) = 0 := by
      have : IsEmpty (MulAction.orbitRel.Quotient
          (Subgroup.closure ({diagramRotation 0 0, (1 : Perm (HalfEdge 0 0))} : Set _))
          (HalfEdge 0 0)) :=
        ⟨fun q => by obtain ⟨x, _⟩ := Quotient.exists_rep q; exact isEmptyElim x⟩
      exact Nat.card_eq_zero.mpr (Or.inl inferInstance)
    rw [h0, h0, h0, hm, Nat.card_eq_zero.mpr (Or.inl inferInstance)]
  overPair i := Fin.elim0 i
  closedCircles := 1
  orig :=
    { strandOut := fun h => by rcases h with b | ⟨i, _⟩ <;> exact Fin.elim0 ‹_›
      out_pairing := fun h => by rcases h with b | ⟨i, _⟩ <;> exact Fin.elim0 ‹_›
      out_opposite := fun i => Fin.elim0 i
      circleDir := fun _ => true }

theorem unknotDiagram_componentCount : unknotDiagram.toTangleDiagram.componentCount = 1 := by
  rw [TangleDiagram.componentCount_def]
  have hemp : IsEmpty unknotDiagram.toTangleDiagram.StrandComponent :=
    ⟨fun q => by
      obtain ⟨h, _⟩ := Quotient.exists_rep q
      rcases h with b | ⟨i, _⟩ <;> exact Fin.elim0 ‹_›⟩
  have heq : unknotDiagram.toTangleDiagram.Component ≃ Fin 1 :=
    Equiv.emptySum _ _
  exact (Nat.card_congr heq).trans (Nat.card_fin 1)

theorem unknotDiagram_leeHomology_dim :
    Module.finrank ℚ (leeHomology ℚ unknotDiagram 0) = 2 := by
  have hsum := sum_finrank_leeHomology_eq_two_pow ℚ unknotDiagram
  rw [unknotDiagram_componentCount] at hsum
  simpa using hsum

/-! ### Example 2: Single Positive and Negative Crossings (`k = 2, n = 1`) -/

private def singleCrossingPairing : Perm (HalfEdge 2 1) where
  toFun
    | .inl b => .inr (0, b)
    | .inr (_, s) => .inl s
  invFun
    | .inl b => .inr (0, b)
    | .inr (_, s) => .inl s
  left_inv h := by
    rcases h with b | ⟨i, s⟩
    · rfl
    · fin_cases i; rfl
  right_inv h := by
    rcases h with b | ⟨i, s⟩
    · rfl
    · fin_cases i; rfl

private theorem singleCrossing_isPlanar : IsPlanarWiring singleCrossingPairing := by
  rw [isPlanarWiring_iff, isPlanarPair_iff]
  have hcard : Nat.card (HalfEdge 2 1) = 8 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hσ0 : orbitCount (diagramRotation 2 1) = 2 := by
    refine orbitCount_eq_of_invariants (diagramRotation 2 1)
      (fun h => match h with | .inl _ => 0 | .inr _ => 1)
      (fun j => if j = 0 then .inl 0 else .inr (0, 0)) ?_ (by decide) ?_
    · intro h; rcases h with b | ⟨i, s⟩
      · simp only [diagramRotation_inl]
      · simp only [diagramRotation_inr]
    · intro h; rcases h with b | ⟨i, s⟩
      · fin_cases b
        · exact sameCycle_of_iterate _ 0 rfl
        · exact sameCycle_of_iterate _ 1 (by
            simp only [Function.iterate_one, diagramRotation_inl]; decide)
        · exact sameCycle_of_iterate _ 2 (by
            simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
              diagramRotation_inl]; decide)
        · exact sameCycle_of_iterate _ 3 (by
            simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
              diagramRotation_inl]; decide)
      · fin_cases i; fin_cases s
        · exact sameCycle_of_iterate _ 0 rfl
        · exact sameCycle_of_iterate _ 3 (by
            simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
              diagramRotation_inr]; rfl)
        · exact sameCycle_of_iterate _ 2 (by
            simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
              diagramRotation_inr]; rfl)
        · exact sameCycle_of_iterate _ 1 (by
            simp only [Function.iterate_one, diagramRotation_inr]; rfl)
  have hσ1 : orbitCount singleCrossingPairing = 4 := by
    have h2 := two_mul_orbitCount_of_fpf_inv (σ := singleCrossingPairing)
      (fun h => by
        rcases h with b | ⟨i, s⟩
        · rfl
        · fin_cases i; rfl)
      (fun h => by rcases h with b | ⟨i, s⟩ <;> simp [singleCrossingPairing])
    omega
  have hface : orbitCount (singleCrossingPairing * diagramRotation 2 1) = 4 := by
    have hstepL : ∀ b : Fin 4,
        (singleCrossingPairing * diagramRotation 2 1) (.inl b) =
          .inr (0, (finRotate 4)⁻¹ b) := fun b => by
      rw [Perm.mul_apply, diagramRotation_inl]; rfl
    have hstepR : ∀ (i : Fin 1) (s : Fin 4),
        (singleCrossingPairing * diagramRotation 2 1) (.inr (i, s)) =
          .inl (finRotate 4 s) := fun i s => by
      rw [Perm.mul_apply, diagramRotation_inr]; rfl
    refine orbitCount_eq_of_invariants (singleCrossingPairing * diagramRotation 2 1)
      (fun h => match h with | .inl b => b | .inr (_, s) => s + 1)
      (fun b => .inl b) ?_ (fun _ => rfl) ?_
    · intro h; rcases h with b | ⟨i, s⟩
      · rw [hstepL]; fin_cases b <;> decide
      · rw [hstepR]; fin_cases i; fin_cases s <;> decide
    · intro h; rcases h with b | ⟨i, s⟩
      · exact sameCycle_of_iterate _ 0 rfl
      · fin_cases i; fin_cases s <;>
          exact sameCycle_of_iterate _ 1 (by rw [Function.iterate_one, hstepR]; decide)
  have hconn : Nat.card (MulAction.orbitRel.Quotient
      (Subgroup.closure {diagramRotation 2 1, singleCrossingPairing}) (HalfEdge 2 1)) = 1 := by
    refine card_monodromy_eq_one_of_connected (diagramRotation 2 1) singleCrossingPairing
      (.inr (0, 0)) fun h => ?_
    let r := MulAction.orbitRel
      (Subgroup.closure {diagramRotation 2 1, singleCrossingPairing}) (HalfEdge 2 1)
    rcases h with b | ⟨i, s⟩
    · have hp : r (.inl b) (.inr (0, b)) :=
        orbitRel_mem_right (diagramRotation 2 1) singleCrossingPairing (.inr (0, b))
      exact r.trans hp (orbitRel_sameCrossing singleCrossingPairing 0 b)
    · fin_cases i; exact orbitRel_sameCrossing singleCrossingPairing 0 s
  rw [hσ0, hσ1, hface, hcard, hconn]

private def singleCrossingTangle (ov : Bool) : TangleDiagram 2 1 where
  pairing := singleCrossingPairing
  pairing_apply_apply h := by
    rcases h with b | ⟨i, s⟩
    · rfl
    · fin_cases i; rfl
  pairing_ne h := by
    rcases h with b | ⟨i, s⟩ <;> simp [singleCrossingPairing]
  isPlanar := singleCrossing_isPlanar
  overPair _ := ov
  closedCircles := 0

private def singleCrossingOrig (ov : Bool) : (singleCrossingTangle ov).Orientation where
  strandOut
    | .inl b => decide (b = 0 ∨ b = 1)
    | .inr (_, s) => !decide (s = 0 ∨ s = 1)
  out_pairing h := by
    rcases h with b | ⟨i, s⟩
    · fin_cases b <;> simp [singleCrossingTangle, singleCrossingPairing]
    · fin_cases i; fin_cases s <;> simp [singleCrossingTangle, singleCrossingPairing]
  out_opposite i s := by
    fin_cases i; fin_cases s <;> decide
  circleDir j := Fin.elim0 j

/-- The single positive crossing tangle diagram (`4` boundary points, `1` positive crossing). -/
def posCrossingDiagram : OrientedTangleDiagram 2 1 where
  toTangleDiagram := singleCrossingTangle false
  orig := singleCrossingOrig false

/-- The single negative crossing tangle diagram (`4` boundary points, `1` negative crossing). -/
def negCrossingDiagram : OrientedTangleDiagram 2 1 where
  toTangleDiagram := singleCrossingTangle true
  orig := singleCrossingOrig true

theorem posCrossingDiagram_sign : posCrossingDiagram.crossingSign 0 = 1 := by
  rw [OrientedTangleDiagram.crossingSign_def, OrientedTangleDiagram.cubeBit_def,
    TangleDiagram.orientedSmoothingState_def]
  decide

theorem negCrossingDiagram_sign : negCrossingDiagram.crossingSign 0 = -1 := by
  rw [OrientedTangleDiagram.crossingSign_def, OrientedTangleDiagram.cubeBit_def,
    TangleDiagram.orientedSmoothingState_def]
  decide

/-- Non-vacuous witness of Theorem 1.2 in `Kom(Mat_(Karoubi (Cob1 ℚ 2)))` for a single positive
crossing over `ℚ`. -/
theorem posCrossingDiagram_theorem_1_2 :
    Nonempty (HomotopyEquiv
      (khovanovLeeComplex (cob1LeePlanarAlgebra ℚ) posCrossingDiagram)
      (altColoredComplex (cob1LeePlanarAlgebra ℚ) posCrossingDiagram)) :=
  ⟨khovanovLeeHomotopyEquivAltColored (cob1LeePlanarAlgebra ℚ) posCrossingDiagram⟩

/-- Non-vacuous witness of the base-category `toKaroubi` comparison and Theorem 1.2 in
`Kom(Karoubi (Mat_ (Cob1 ℚ 2)))` for a single negative crossing. -/
theorem negCrossingDiagram_theorem_1_2_karoubiMat :
    Nonempty (HomotopyEquiv
      (((toKaroubi (Mat_ (Cob1 ℚ 2))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (khovanovLeeBaseComplex (cob1LeePlanarAlgebra ℚ) negCrossingDiagram))
      (((matKaroubiToKaroubiMat (Cob1 ℚ 2)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (altColoredComplex (cob1LeePlanarAlgebra ℚ) negCrossingDiagram))) :=
  ⟨khovanovLeeBaseHomotopyEquivAltColoredKaroubiMat (cob1LeePlanarAlgebra ℚ) negCrossingDiagram⟩

/-! ### Example 3: The Positive Hopf Link (`k = 0, n = 2`) -/

private def hopfPairFn : (Fin 2 × Fin 4) → (Fin 2 × Fin 4)
  | (0, 0) => (1, 0)
  | (1, 0) => (0, 0)
  | (0, 2) => (1, 2)
  | (1, 2) => (0, 2)
  | (0, 3) => (1, 1)
  | (1, 1) => (0, 3)
  | (0, 1) => (1, 3)
  | (1, 3) => (0, 1)

private def hopfPairing : Perm (HalfEdge 0 2) where
  toFun
    | .inl b => Fin.elim0 b
    | .inr p => .inr (hopfPairFn p)
  invFun
    | .inl b => Fin.elim0 b
    | .inr p => .inr (hopfPairFn p)
  left_inv h := by
    rcases h with b | ⟨i, s⟩
    · exact Fin.elim0 b
    · fin_cases i <;> fin_cases s <;> rfl
  right_inv h := by
    rcases h with b | ⟨i, s⟩
    · exact Fin.elim0 b
    · fin_cases i <;> fin_cases s <;> rfl

private theorem hopfPairing_inr (p : Fin 2 × Fin 4) :
    hopfPairing (.inr p) = .inr (hopfPairFn p) := rfl

private theorem hopf_isPlanar : IsPlanarWiring hopfPairing := by
  rw [isPlanarWiring_iff, isPlanarPair_iff]
  have hcard : Nat.card (HalfEdge 0 2) = 8 := by rw [Nat.card_eq_fintype_card]; decide
  have hσ0 : orbitCount (diagramRotation 0 2) = 2 := orbitCount_diagramRotation_closed 2
  have hσ1 : orbitCount hopfPairing = 4 := by
    have h2 := two_mul_orbitCount_of_fpf_inv (σ := hopfPairing)
      (fun h => by
        rcases h with b | ⟨i, s⟩
        · exact Fin.elim0 b
        · fin_cases i <;> fin_cases s <;> rfl)
      (fun h => by
        rcases h with b | ⟨i, s⟩
        · exact Fin.elim0 b
        · fin_cases i <;> fin_cases s <;> decide)
    omega
  have hface : orbitCount (hopfPairing * diagramRotation 0 2) = 4 := by
    have hstep : ∀ (i : Fin 2) (s : Fin 4),
        (hopfPairing * diagramRotation 0 2) (.inr (i, s)) =
          .inr (hopfPairFn (i, finRotate 4 s)) := fun i s => by
      rw [Perm.mul_apply, diagramRotation_inr, hopfPairing_inr]
    let f : HalfEdge 0 2 → Fin 4
      | .inl b => Fin.elim0 b
      | .inr (0, s) => s
      | .inr (1, s) => 3 - s
    refine orbitCount_eq_of_invariants (hopfPairing * diagramRotation 0 2) f
      (fun s => .inr (0, s)) ?_ (fun _ => rfl) ?_
    · intro h; rcases h with b | ⟨i, s⟩
      · exact Fin.elim0 b
      · rw [hstep]; fin_cases i <;> fin_cases s <;> rfl
    · intro h; rcases h with b | ⟨i, s⟩
      · exact Fin.elim0 b
      · fin_cases i
        · exact sameCycle_of_iterate _ 0 rfl
        · fin_cases s <;>
            exact sameCycle_of_iterate _ 1 (by rw [Function.iterate_one, hstep]; rfl)
  have hconn : Nat.card (MulAction.orbitRel.Quotient
      (Subgroup.closure {diagramRotation 0 2, hopfPairing}) (HalfEdge 0 2)) = 1 := by
    refine card_monodromy_eq_one_of_connected (diagramRotation 0 2) hopfPairing
      (.inr (0, 0)) fun h => ?_
    let r := MulAction.orbitRel
      (Subgroup.closure {diagramRotation 0 2, hopfPairing}) (HalfEdge 0 2)
    rcases h with b | ⟨i, s⟩
    · exact Fin.elim0 b
    · fin_cases i
      · exact orbitRel_sameCrossing hopfPairing 0 s
      · have h10 : r (.inr (1, 0)) (.inr (0, 0)) :=
          orbitRel_mem_right (diagramRotation 0 2) hopfPairing (.inr (0, 0))
        exact r.trans (orbitRel_sameCrossing hopfPairing 1 s) h10
  rw [hσ0, hσ1, hface, hcard, hconn]

private def hopfOrigOut : HalfEdge 0 2 → Bool
  | .inl b => Fin.elim0 b
  | .inr (0, 0) => true
  | .inr (1, 0) => false
  | .inr (1, 2) => true
  | .inr (0, 2) => false
  | .inr (0, 3) => true
  | .inr (1, 1) => false
  | .inr (1, 3) => true
  | .inr (0, 1) => false

/-- The alternating positive Hopf link diagram (`2` crossings, `2` components, linking number
`+1`, tangle linking number `+2` on antiparallel orientations). -/
def posHopfLinkDiagram : OrientedTangleDiagram 0 2 where
  pairing := hopfPairing
  pairing_apply_apply h := by
    rcases h with b | ⟨i, s⟩
    · exact Fin.elim0 b
    · fin_cases i <;> fin_cases s <;> rfl
  pairing_ne h := by
    rcases h with b | ⟨i, s⟩
    · exact Fin.elim0 b
    · fin_cases i <;> fin_cases s <;> decide
  isPlanar := hopf_isPlanar
  overPair i := if i = 0 then true else false
  closedCircles := 0
  orig :=
    { strandOut := hopfOrigOut
      out_pairing := fun h => by
        rcases h with b | ⟨i, s⟩
        · exact Fin.elim0 b
        · fin_cases i <;> fin_cases s <;> simp [hopfPairing, hopfPairFn, hopfOrigOut]
      out_opposite := fun i s => by
        fin_cases i <;> fin_cases s <;> simp [hopfOrigOut]
      circleDir := fun j => Fin.elim0 j }

theorem posHopfLinkDiagram_signs (i : Fin 2) : posHopfLinkDiagram.crossingSign i = 1 := by
  rw [OrientedTangleDiagram.crossingSign_def, OrientedTangleDiagram.cubeBit_def,
    TangleDiagram.orientedSmoothingState_def]
  fin_cases i <;> decide

private def hopfCompIdx : HalfEdge 0 2 → Fin 2
  | .inl b => Fin.elim0 b
  | .inr (_, s) => if s.val % 2 = 0 then 0 else 1

private theorem hopf_sameStrand (h : HalfEdge 0 2) :
    posHopfLinkDiagram.toTangleDiagram.SameStrandComponent h
      (if hopfCompIdx h = 0 then .inr (0, 0) else .inr (0, 1)) := by
  let T := posHopfLinkDiagram.toTangleDiagram
  have hp : ∀ p : Fin 2 × Fin 4, T.SameStrandComponent (.inr p) (.inr (hopfPairFn p)) := fun p =>
    T.sameStrandComponent_pairing (.inr p)
  have ho : ∀ i s, T.SameStrandComponent (.inr (i, s)) (.inr (i, s + 2)) :=
    sameStrand_opp T
  rcases h with b | ⟨i, s⟩
  · exact Fin.elim0 b
  · fin_cases i <;> fin_cases s
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.refl _
    · exact ho 0 2
    · exact ho 0 3
    · exact hp (1, 0)
    · exact Relation.EqvGen.trans _ _ _ (hp (1, 1)) (ho 0 3)
    · exact Relation.EqvGen.trans _ _ _ (hp (1, 2)) (ho 0 2)
    · exact hp (1, 3)

theorem posHopfLinkDiagram_componentCount :
    posHopfLinkDiagram.toTangleDiagram.componentCount = 2 := by
  rw [TangleDiagram.componentCount_def]
  let T := posHopfLinkDiagram.toTangleDiagram
  have hinv : ∀ h₁ h₂ : HalfEdge 0 2, T.SameStrandComponent h₁ h₂ →
      hopfCompIdx h₁ = hopfCompIdx h₂ := by
    intro h₁ h₂ hs
    induction hs with
    | rel x y h =>
      rcases h with rfl | rfl
      · rcases x with b | ⟨i, s⟩
        · exact Fin.elim0 b
        · -- Unfold `T.pairing` to `hopfPairing`.
          change hopfCompIdx (.inr (i, s)) = hopfCompIdx (hopfPairing (.inr (i, s)))
          rw [hopfPairing_inr]
          fin_cases i <;> fin_cases s <;> simp [hopfPairFn, hopfCompIdx]
      · rcases x with b | ⟨i, s⟩
        · exact Fin.elim0 b
        · rw [stepOpposite_inr]
          fin_cases i <;> fin_cases s <;> simp [hopfCompIdx]
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  let eStrand : T.StrandComponent ≃ Fin 2 :=
    { toFun := Quotient.lift hopfCompIdx hinv
      invFun := fun c => Quotient.mk T.strandComponentSetoid
        (if c = 0 then .inr (0, 0) else .inr (0, 1))
      left_inv := fun q => by
        obtain ⟨h, rfl⟩ := Quotient.exists_rep q
        exact Quotient.sound (Relation.EqvGen.symm _ _ (hopf_sameStrand h))
      right_inv := fun c => by fin_cases c <;> simp [hopfCompIdx] }
  let eComp : T.Component ≃ Fin 2 :=
    (Equiv.sumEmpty T.StrandComponent (Fin 0)).trans eStrand
  exact (Nat.card_congr eComp).trans (Nat.card_fin 2)

theorem posHopfLinkDiagram_tangleLinkingNumber
    (ω : posHopfLinkDiagram.toTangleDiagram.Orientation) :
    posHopfLinkDiagram.tangleLinkingNumber ω =
      if (posHopfLinkDiagram.agreesOnHalfEdge ω (.inr (0, 0)) !=
          posHopfLinkDiagram.agreesOnHalfEdge ω (.inr (0, 1))) then 2 else 0 := by
  have hEq : ∀ h : HalfEdge 0 2,
      posHopfLinkDiagram.agreesOnHalfEdge ω h =
        posHopfLinkDiagram.agreesOnHalfEdge ω
          (if hopfCompIdx h = 0 then .inr (0, 0) else .inr (0, 1)) := fun h => by
    simp only [OrientedTangleDiagram.agreesOnHalfEdge_def]
    exact TangleDiagram.Orientation.strandOut_beq_of_sameStrandComponent ω
      posHopfLinkDiagram.orig (hopf_sameStrand h)
  have hmixed : ∀ i : Fin 2,
      posHopfLinkDiagram.isMixedCrossing ω i =
        (posHopfLinkDiagram.agreesOnHalfEdge ω (.inr (0, 0)) !=
         posHopfLinkDiagram.agreesOnHalfEdge ω (.inr (0, 1))) := by
    intro i
    rw [OrientedTangleDiagram.isMixedCrossing_def, hEq (.inr (i, 0)), hEq (.inr (i, 1))]
    fin_cases i <;> simp [hopfCompIdx]
  rw [posHopfLinkDiagram.tangleLinkingNumber_def]
  simp_rw [hmixed, posHopfLinkDiagram_signs]
  cases (posHopfLinkDiagram.agreesOnHalfEdge ω (.inr (0, 0)) !=
      posHopfLinkDiagram.agreesOnHalfEdge ω (.inr (0, 1))) <;>
    simp

private def hopfOrientOfBools (b₀ b₁ : Bool) :
    posHopfLinkDiagram.toTangleDiagram.Orientation where
  strandOut h :=
    if hopfCompIdx h = 0 then (if b₀ then hopfOrigOut h else !hopfOrigOut h)
    else (if b₁ then hopfOrigOut h else !hopfOrigOut h)
  out_pairing h := by
    rcases h with b | ⟨i, s⟩
    · exact Fin.elim0 b
    · -- Unfold `strandOut` and `T.pairing` to `hopfPairing`.
      change (if hopfCompIdx (hopfPairing (.inr (i, s))) = 0 then
          (if b₀ then hopfOrigOut (hopfPairing (.inr (i, s)))
            else !hopfOrigOut (hopfPairing (.inr (i, s))))
        else
          (if b₁ then hopfOrigOut (hopfPairing (.inr (i, s)))
            else !hopfOrigOut (hopfPairing (.inr (i, s))))) = _
      rw [hopfPairing_inr]
      fin_cases i <;> fin_cases s <;> cases b₀ <;> cases b₁ <;>
        simp [hopfPairFn, hopfCompIdx, hopfOrigOut]
  out_opposite i s := by
    fin_cases i <;> fin_cases s <;> cases b₀ <;> cases b₁ <;>
      simp [hopfCompIdx, hopfOrigOut]
  circleDir j := Fin.elim0 j

private def hopfOrientEquiv :
    posHopfLinkDiagram.toTangleDiagram.Orientation ≃ Bool × Bool where
  toFun ω :=
    (posHopfLinkDiagram.agreesOnHalfEdge ω (.inr (0, 0)),
     posHopfLinkDiagram.agreesOnHalfEdge ω (.inr (0, 1)))
  invFun p := hopfOrientOfBools p.fst p.snd
  left_inv ω := by
    ext h
    · have hEq : posHopfLinkDiagram.agreesOnHalfEdge ω h =
          posHopfLinkDiagram.agreesOnHalfEdge ω
            (if hopfCompIdx h = 0 then .inr (0, 0) else .inr (0, 1)) := by
        simp only [OrientedTangleDiagram.agreesOnHalfEdge_def]
        exact TangleDiagram.Orientation.strandOut_beq_of_sameStrandComponent ω
          posHopfLinkDiagram.orig (hopf_sameStrand h)
      simp only [OrientedTangleDiagram.agreesOnHalfEdge_def] at hEq
      -- Unfold `posHopfLinkDiagram.orig.strandOut` to `hopfOrigOut`.
      change (ω.strandOut h == hopfOrigOut h) =
        (ω.strandOut (if hopfCompIdx h = 0 then .inr (0, 0) else .inr (0, 1)) ==
          hopfOrigOut (if hopfCompIdx h = 0 then .inr (0, 0) else .inr (0, 1))) at hEq
      dsimp only [hopfOrientOfBools]
      simp only [OrientedTangleDiagram.agreesOnHalfEdge_def]
      -- Unfold `posHopfLinkDiagram.orig.strandOut` to `hopfOrigOut` in the goal.
      change (if hopfCompIdx h = 0 then
          if (ω.strandOut (.inr (0, 0)) == hopfOrigOut (.inr (0, 0))) then hopfOrigOut h
          else !hopfOrigOut h
        else
          if (ω.strandOut (.inr (0, 1)) == hopfOrigOut (.inr (0, 1))) then hopfOrigOut h
          else !hopfOrigOut h) = ω.strandOut h
      split_ifs at hEq ⊢ with hc h0 h1
      · cases hω : ω.strandOut h <;> cases ho : hopfOrigOut h <;> simp_all
      · cases hω : ω.strandOut h <;> cases ho : hopfOrigOut h <;> simp_all
      · cases hω : ω.strandOut h <;> cases ho : hopfOrigOut h <;> simp_all
      · cases hω : ω.strandOut h <;> cases ho : hopfOrigOut h <;> simp_all
    · exact Fin.elim0 h
  right_inv p := by
    rcases p with ⟨b₀, b₁⟩
    cases b₀ <;> cases b₁ <;>
      simp [OrientedTangleDiagram.agreesOnHalfEdge_def, hopfOrientOfBools, hopfCompIdx,
        posHopfLinkDiagram, hopfOrigOut]

theorem posHopfLinkDiagram_leeHomology_dim_zero :
    Module.finrank ℚ (leeHomology ℚ posHopfLinkDiagram 0) = 2 := by
  rw [finrank_leeHomology_eq_card_orientations]
  let e : { ω : posHopfLinkDiagram.toTangleDiagram.Orientation //
      posHopfLinkDiagram.tangleLinkingNumber ω = 0 } ≃ Bool :=
    { toFun := fun ⟨ω, _⟩ => (hopfOrientEquiv ω).fst
      invFun := fun b => ⟨hopfOrientEquiv.symm (b, b), by
        rw [posHopfLinkDiagram_tangleLinkingNumber]
        have h := hopfOrientEquiv.apply_symm_apply (b, b)
        have h0 : posHopfLinkDiagram.agreesOnHalfEdge (hopfOrientEquiv.symm (b, b)) (.inr (0, 0)) =
            b := congrArg Prod.fst h
        have h1 : posHopfLinkDiagram.agreesOnHalfEdge (hopfOrientEquiv.symm (b, b)) (.inr (0, 1)) =
            b := congrArg Prod.snd h
        rw [h0, h1]; cases b <;> rfl⟩
      left_inv := fun ⟨ω, hω⟩ => by
        ext1
        dsimp only
        have hlk := posHopfLinkDiagram_tangleLinkingNumber ω
        rw [hω] at hlk
        have heq : posHopfLinkDiagram.agreesOnHalfEdge ω (.inr (0, 0)) =
            posHopfLinkDiagram.agreesOnHalfEdge ω (.inr (0, 1)) := by
          cases h0 : posHopfLinkDiagram.agreesOnHalfEdge ω (.inr (0, 0)) <;>
            cases h1 : posHopfLinkDiagram.agreesOnHalfEdge ω (.inr (0, 1)) <;>
            simp [h0, h1] at hlk ⊢
        have hp : ((hopfOrientEquiv ω).fst, (hopfOrientEquiv ω).fst) = hopfOrientEquiv ω := by
          ext <;> simp [hopfOrientEquiv, heq]
        rw [hp, hopfOrientEquiv.symm_apply_apply]
      right_inv := fun b => by simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

theorem posHopfLinkDiagram_leeHomology_dim_two :
    Module.finrank ℚ (leeHomology ℚ posHopfLinkDiagram 2) = 2 := by
  rw [finrank_leeHomology_eq_card_orientations]
  let e : { ω : posHopfLinkDiagram.toTangleDiagram.Orientation //
      posHopfLinkDiagram.tangleLinkingNumber ω = 2 } ≃ Bool :=
    { toFun := fun ⟨ω, _⟩ => (hopfOrientEquiv ω).fst
      invFun := fun b => ⟨hopfOrientEquiv.symm (b, !b), by
        rw [posHopfLinkDiagram_tangleLinkingNumber]
        have h := hopfOrientEquiv.apply_symm_apply (b, !b)
        have h0 : posHopfLinkDiagram.agreesOnHalfEdge (hopfOrientEquiv.symm (b, !b))
            (.inr (0, 0)) = b := congrArg Prod.fst h
        have h1 : posHopfLinkDiagram.agreesOnHalfEdge (hopfOrientEquiv.symm (b, !b))
            (.inr (0, 1)) = !b := congrArg Prod.snd h
        rw [h0, h1]; cases b <;> rfl⟩
      left_inv := fun ⟨ω, hω⟩ => by
        ext1
        dsimp only
        have hlk := posHopfLinkDiagram_tangleLinkingNumber ω
        rw [hω] at hlk
        have hne : (!posHopfLinkDiagram.agreesOnHalfEdge ω (.inr (0, 0))) =
            posHopfLinkDiagram.agreesOnHalfEdge ω (.inr (0, 1)) := by
          cases h0 : posHopfLinkDiagram.agreesOnHalfEdge ω (.inr (0, 0)) <;>
            cases h1 : posHopfLinkDiagram.agreesOnHalfEdge ω (.inr (0, 1)) <;>
            simp [h0, h1] at hlk ⊢
        have hp : ((hopfOrientEquiv ω).fst, !(hopfOrientEquiv ω).fst) = hopfOrientEquiv ω := by
          ext
          · rfl
          · exact hne
        rw [hp, hopfOrientEquiv.symm_apply_apply]
      right_inv := fun b => by simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

theorem posHopfLinkDiagram_total_leeHomology_dim :
    ∑ d ∈ Finset.Icc (-2 : ℤ) 2, Module.finrank ℚ (leeHomology ℚ posHopfLinkDiagram d) = 4 := by
  have h := sum_finrank_leeHomology_eq_two_pow ℚ posHopfLinkDiagram
  rw [posHopfLinkDiagram_componentCount] at h
  simpa using h

/-! ### Example 4: The Whitehead Link (Figure 2 of the Paper, `k = 0, n = 5`) -/

private def whiteheadPairFn : (Fin 5 × Fin 4) → (Fin 5 × Fin 4)
  | (0, 0) => (1, 2)
  | (1, 2) => (0, 0)
  | (1, 0) => (2, 0)
  | (2, 0) => (1, 0)
  | (2, 2) => (3, 0)
  | (3, 0) => (2, 2)
  | (3, 2) => (0, 2)
  | (0, 2) => (3, 2)
  | (0, 1) => (1, 1)
  | (1, 1) => (0, 1)
  | (2, 3) => (3, 3)
  | (3, 3) => (2, 3)
  | (4, 1) => (0, 3)
  | (0, 3) => (4, 1)
  | (4, 0) => (1, 3)
  | (1, 3) => (4, 0)
  | (4, 3) => (2, 1)
  | (2, 1) => (4, 3)
  | (4, 2) => (3, 1)
  | (3, 1) => (4, 2)

private def whiteheadPairing : Perm (HalfEdge 0 5) where
  toFun
    | .inl b => Fin.elim0 b
    | .inr p => .inr (whiteheadPairFn p)
  invFun
    | .inl b => Fin.elim0 b
    | .inr p => .inr (whiteheadPairFn p)
  left_inv h := by
    rcases h with b | ⟨i, s⟩
    · exact Fin.elim0 b
    · fin_cases i <;> fin_cases s <;> rfl
  right_inv h := by
    rcases h with b | ⟨i, s⟩
    · exact Fin.elim0 b
    · fin_cases i <;> fin_cases s <;> rfl

private theorem whiteheadPairing_inr (p : Fin 5 × Fin 4) :
    whiteheadPairing (.inr p) = .inr (whiteheadPairFn p) := rfl

private def whiteheadFaceIdx : HalfEdge 0 5 → Fin 7
  | .inl b => Fin.elim0 b
  | .inr (0, 0) => 0
  | .inr (1, 1) => 0
  | .inr (0, 1) => 1
  | .inr (3, 2) => 1
  | .inr (2, 3) => 1
  | .inr (1, 0) => 1
  | .inr (0, 2) => 2
  | .inr (4, 1) => 2
  | .inr (3, 1) => 2
  | .inr (0, 3) => 3
  | .inr (1, 2) => 3
  | .inr (4, 0) => 3
  | .inr (1, 3) => 4
  | .inr (2, 0) => 4
  | .inr (4, 3) => 4
  | .inr (2, 1) => 5
  | .inr (3, 0) => 5
  | .inr (4, 2) => 5
  | .inr (2, 2) => 6
  | .inr (3, 3) => 6

private def whiteheadFaceRep : Fin 7 → HalfEdge 0 5
  | 0 => .inr (0, 0)
  | 1 => .inr (0, 1)
  | 2 => .inr (0, 2)
  | 3 => .inr (0, 3)
  | 4 => .inr (1, 3)
  | 5 => .inr (2, 1)
  | 6 => .inr (2, 2)

private theorem whitehead_isPlanar : IsPlanarWiring whiteheadPairing := by
  rw [isPlanarWiring_iff, isPlanarPair_iff]
  have hcard : Nat.card (HalfEdge 0 5) = 20 := by rw [Nat.card_eq_fintype_card]; decide
  have hσ0 : orbitCount (diagramRotation 0 5) = 5 := orbitCount_diagramRotation_closed 5
  have hσ1 : orbitCount whiteheadPairing = 10 := by
    have h2 := two_mul_orbitCount_of_fpf_inv (σ := whiteheadPairing)
      (fun h => by
        rcases h with b | ⟨i, s⟩
        · exact Fin.elim0 b
        · fin_cases i <;> fin_cases s <;> rfl)
      (fun h => by
        rcases h with b | ⟨i, s⟩
        · exact Fin.elim0 b
        · fin_cases i <;> fin_cases s <;> decide)
    omega
  have hface : orbitCount (whiteheadPairing * diagramRotation 0 5) = 7 := by
    have hstep : ∀ (i : Fin 5) (s : Fin 4),
        (whiteheadPairing * diagramRotation 0 5) (.inr (i, s)) =
          .inr (whiteheadPairFn (i, finRotate 4 s)) := fun i s => by
      rw [Perm.mul_apply, diagramRotation_inr, whiteheadPairing_inr]
    refine orbitCount_eq_of_invariants (whiteheadPairing * diagramRotation 0 5)
      whiteheadFaceIdx whiteheadFaceRep ?_ (by decide) ?_
    · intro h; rcases h with b | ⟨i, s⟩
      · exact Fin.elim0 b
      · rw [hstep]; fin_cases i <;> fin_cases s <;> rfl
    · intro h; rcases h with b | ⟨i, s⟩
      · exact Fin.elim0 b
      · fin_cases i <;> fin_cases s <;>
          first
          | exact sameCycle_of_iterate _ 0 rfl
          | exact sameCycle_of_iterate _ 1 (by rw [Function.iterate_one, hstep]; rfl)
          | exact sameCycle_of_iterate _ 2 (by
              rw [Function.iterate_succ_apply', Function.iterate_one, hstep, hstep]; rfl)
          | exact sameCycle_of_iterate _ 3 (by
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
                Function.iterate_one, hstep, hstep, hstep]; rfl)
  have hconn : Nat.card (MulAction.orbitRel.Quotient
      (Subgroup.closure {diagramRotation 0 5, whiteheadPairing}) (HalfEdge 0 5)) = 1 := by
    refine card_monodromy_eq_one_of_connected (diagramRotation 0 5) whiteheadPairing
      (.inr (0, 0)) fun h => ?_
    let r := MulAction.orbitRel
      (Subgroup.closure {diagramRotation 0 5, whiteheadPairing}) (HalfEdge 0 5)
    have h0 : ∀ s, r (.inr (0, s)) (.inr (0, 0)) := orbitRel_sameCrossing whiteheadPairing 0
    have h10 : r (.inr (1, 0)) (.inr (0, 0)) :=
      r.trans (r.symm (orbitRel_sameCrossing whiteheadPairing 1 2))
        (orbitRel_mem_right (diagramRotation 0 5) whiteheadPairing (.inr (0, 0)))
    have h1 : ∀ s, r (.inr (1, s)) (.inr (0, 0)) := fun s =>
      r.trans (orbitRel_sameCrossing whiteheadPairing 1 s) h10
    have h20 : r (.inr (2, 0)) (.inr (0, 0)) :=
      r.trans (orbitRel_mem_right (diagramRotation 0 5) whiteheadPairing (.inr (1, 0))) h10
    have h2 : ∀ s, r (.inr (2, s)) (.inr (0, 0)) := fun s =>
      r.trans (orbitRel_sameCrossing whiteheadPairing 2 s) h20
    have h30 : r (.inr (3, 0)) (.inr (0, 0)) :=
      r.trans (orbitRel_mem_right (diagramRotation 0 5) whiteheadPairing (.inr (2, 2))) (h2 2)
    have h3 : ∀ s, r (.inr (3, s)) (.inr (0, 0)) := fun s =>
      r.trans (orbitRel_sameCrossing whiteheadPairing 3 s) h30
    have h40 : r (.inr (4, 0)) (.inr (0, 0)) :=
      r.trans (orbitRel_mem_right (diagramRotation 0 5) whiteheadPairing (.inr (1, 3))) (h1 3)
    have h4 : ∀ s, r (.inr (4, s)) (.inr (0, 0)) := fun s =>
      r.trans (orbitRel_sameCrossing whiteheadPairing 4 s) h40
    rcases h with b | ⟨i, s⟩
    · exact Fin.elim0 b
    · fin_cases i
      · exact h0 s
      · exact h1 s
      · exact h2 s
      · exact h3 s
      · exact h4 s
  rw [hσ0, hσ1, hface, hcard, hconn]

private def whiteheadOrigOut : HalfEdge 0 5 → Bool
  | .inl b => Fin.elim0 b
  | .inr (0, 0) => true
  | .inr (1, 2) => false
  | .inr (1, 0) => true
  | .inr (2, 0) => false
  | .inr (2, 2) => true
  | .inr (3, 0) => false
  | .inr (3, 2) => true
  | .inr (0, 2) => false
  | .inr (4, 1) => true
  | .inr (0, 3) => false
  | .inr (0, 1) => true
  | .inr (1, 1) => false
  | .inr (1, 3) => true
  | .inr (4, 0) => false
  | .inr (4, 2) => true
  | .inr (3, 1) => false
  | .inr (3, 3) => true
  | .inr (2, 3) => false
  | .inr (2, 1) => true
  | .inr (4, 3) => false

/-- The alternating 5-crossing Whitehead link diagram (Figure 2 of the paper): `2` components,
zero linking number, and all `4` Lee homology generators concentrated in homological degree `0`. -/
def whiteheadLinkDiagram : OrientedTangleDiagram 0 5 where
  pairing := whiteheadPairing
  pairing_apply_apply h := by
    rcases h with b | ⟨i, s⟩
    · exact Fin.elim0 b
    · fin_cases i <;> fin_cases s <;> rfl
  pairing_ne h := by
    rcases h with b | ⟨i, s⟩
    · exact Fin.elim0 b
    · fin_cases i <;> fin_cases s <;> decide
  isPlanar := whitehead_isPlanar
  overPair
    | 0 => false
    | 1 => true
    | 2 => false
    | 3 => true
    | 4 => true
  closedCircles := 0
  orig :=
    { strandOut := whiteheadOrigOut
      out_pairing := fun h => by
        rcases h with b | ⟨i, s⟩
        · exact Fin.elim0 b
        · fin_cases i <;> fin_cases s <;>
            simp [whiteheadPairing, whiteheadPairFn, whiteheadOrigOut]
      out_opposite := fun i s => by
        fin_cases i <;> fin_cases s <;> simp [whiteheadOrigOut]
      circleDir := fun j => Fin.elim0 j }

private def whiteheadCompIdx : HalfEdge 0 5 → Fin 2
  | .inl b => Fin.elim0 b
  | .inr (4, _) => 1
  | .inr (_, s) => if s.val % 2 = 0 then 0 else 1

private theorem whitehead_sameStrand (h : HalfEdge 0 5) :
    whiteheadLinkDiagram.toTangleDiagram.SameStrandComponent h
      (if whiteheadCompIdx h = 0 then .inr (0, 0) else .inr (0, 1)) := by
  let T := whiteheadLinkDiagram.toTangleDiagram
  have hp : ∀ p : Fin 5 × Fin 4, T.SameStrandComponent (.inr p) (.inr (whiteheadPairFn p)) :=
    fun p => T.sameStrandComponent_pairing (.inr p)
  have ho : ∀ i s, T.SameStrandComponent (.inr (i, s)) (.inr (i, s + 2)) :=
    sameStrand_opp T
  have htr := @Relation.EqvGen.trans (HalfEdge 0 5) T.StrandAdj
  have h12 : T.SameStrandComponent (.inr (1, 2)) (.inr (0, 0)) := hp (1, 2)
  have h10 : T.SameStrandComponent (.inr (1, 0)) (.inr (0, 0)) := htr _ _ _ (ho 1 0) h12
  have h20 : T.SameStrandComponent (.inr (2, 0)) (.inr (0, 0)) := htr _ _ _ (hp (2, 0)) h10
  have h22 : T.SameStrandComponent (.inr (2, 2)) (.inr (0, 0)) := htr _ _ _ (ho 2 2) h20
  have h30 : T.SameStrandComponent (.inr (3, 0)) (.inr (0, 0)) := htr _ _ _ (hp (3, 0)) h22
  have h32 : T.SameStrandComponent (.inr (3, 2)) (.inr (0, 0)) := htr _ _ _ (ho 3 2) h30
  have h02 : T.SameStrandComponent (.inr (0, 2)) (.inr (0, 0)) := ho 0 2
  have h03 : T.SameStrandComponent (.inr (0, 3)) (.inr (0, 1)) := ho 0 3
  have h11 : T.SameStrandComponent (.inr (1, 1)) (.inr (0, 1)) := hp (1, 1)
  have h13 : T.SameStrandComponent (.inr (1, 3)) (.inr (0, 1)) := htr _ _ _ (ho 1 3) h11
  have h40 : T.SameStrandComponent (.inr (4, 0)) (.inr (0, 1)) := htr _ _ _ (hp (4, 0)) h13
  have h42 : T.SameStrandComponent (.inr (4, 2)) (.inr (0, 1)) := htr _ _ _ (ho 4 2) h40
  have h31 : T.SameStrandComponent (.inr (3, 1)) (.inr (0, 1)) := htr _ _ _ (hp (3, 1)) h42
  have h33 : T.SameStrandComponent (.inr (3, 3)) (.inr (0, 1)) := htr _ _ _ (ho 3 3) h31
  have h23 : T.SameStrandComponent (.inr (2, 3)) (.inr (0, 1)) := htr _ _ _ (hp (2, 3)) h33
  have h21 : T.SameStrandComponent (.inr (2, 1)) (.inr (0, 1)) := htr _ _ _ (ho 2 1) h23
  have h43 : T.SameStrandComponent (.inr (4, 3)) (.inr (0, 1)) := htr _ _ _ (hp (4, 3)) h21
  have h41 : T.SameStrandComponent (.inr (4, 1)) (.inr (0, 1)) := htr _ _ _ (ho 4 1) h43
  rcases h with b | ⟨i, s⟩
  · exact Fin.elim0 b
  · fin_cases i <;> fin_cases s
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.refl _
    · exact h02
    · exact h03
    · exact h10
    · exact h11
    · exact h12
    · exact h13
    · exact h20
    · exact h21
    · exact h22
    · exact h23
    · exact h30
    · exact h31
    · exact h32
    · exact h33
    · exact h40
    · exact h41
    · exact h42
    · exact h43

theorem whiteheadLinkDiagram_componentCount :
    whiteheadLinkDiagram.toTangleDiagram.componentCount = 2 := by
  rw [TangleDiagram.componentCount_def]
  let T := whiteheadLinkDiagram.toTangleDiagram
  have hinv : ∀ h₁ h₂ : HalfEdge 0 5, T.SameStrandComponent h₁ h₂ →
      whiteheadCompIdx h₁ = whiteheadCompIdx h₂ := by
    intro h₁ h₂ hs
    induction hs with
    | rel x y h =>
      rcases h with rfl | rfl
      · rcases x with b | ⟨i, s⟩
        · exact Fin.elim0 b
        · -- Unfold `T.pairing` to `whiteheadPairing`.
          change whiteheadCompIdx (.inr (i, s)) =
            whiteheadCompIdx (whiteheadPairing (.inr (i, s)))
          rw [whiteheadPairing_inr]
          fin_cases i <;> fin_cases s <;> simp [whiteheadPairFn, whiteheadCompIdx]
      · rcases x with b | ⟨i, s⟩
        · exact Fin.elim0 b
        · rw [stepOpposite_inr]
          fin_cases i <;> fin_cases s <;> simp [whiteheadCompIdx]
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  let eStrand : T.StrandComponent ≃ Fin 2 :=
    { toFun := Quotient.lift whiteheadCompIdx hinv
      invFun := fun c => Quotient.mk T.strandComponentSetoid
        (if c = 0 then .inr (0, 0) else .inr (0, 1))
      left_inv := fun q => by
        obtain ⟨h, rfl⟩ := Quotient.exists_rep q
        exact Quotient.sound (Relation.EqvGen.symm _ _ (whitehead_sameStrand h))
      right_inv := fun c => by fin_cases c <;> simp [whiteheadCompIdx] }
  let eComp : T.Component ≃ Fin 2 :=
    (Equiv.sumEmpty T.StrandComponent (Fin 0)).trans eStrand
  exact (Nat.card_congr eComp).trans (Nat.card_fin 2)

/-- Every orientation of the Whitehead link has tangle linking number `0` (matching Section 5 and
Figure 2 of the paper). -/
theorem whiteheadLinkDiagram_tangleLinkingNumber_eq_zero
    (ω : whiteheadLinkDiagram.toTangleDiagram.Orientation) :
    whiteheadLinkDiagram.tangleLinkingNumber ω = 0 := by
  have hEq : ∀ h : HalfEdge 0 5,
      whiteheadLinkDiagram.agreesOnHalfEdge ω h =
        whiteheadLinkDiagram.agreesOnHalfEdge ω
          (if whiteheadCompIdx h = 0 then .inr (0, 0) else .inr (0, 1)) := fun h => by
    simp only [OrientedTangleDiagram.agreesOnHalfEdge_def]
    exact TangleDiagram.Orientation.strandOut_beq_of_sameStrandComponent ω
      whiteheadLinkDiagram.orig (whitehead_sameStrand h)
  have hmixed : ∀ i : Fin 5,
      whiteheadLinkDiagram.isMixedCrossing ω i =
        if i = 4 then false
        else (whiteheadLinkDiagram.agreesOnHalfEdge ω (.inr (0, 0)) !=
              whiteheadLinkDiagram.agreesOnHalfEdge ω (.inr (0, 1))) := by
    intro i
    rw [OrientedTangleDiagram.isMixedCrossing_def, hEq (.inr (i, 0)), hEq (.inr (i, 1))]
    fin_cases i <;> simp [whiteheadCompIdx]
  rw [whiteheadLinkDiagram.tangleLinkingNumber_def]
  simp_rw [hmixed]
  have hs0 : whiteheadLinkDiagram.crossingSign 0 = 1 := by
    rw [OrientedTangleDiagram.crossingSign_def, OrientedTangleDiagram.cubeBit_def,
      TangleDiagram.orientedSmoothingState_def]; decide
  have hs1 : whiteheadLinkDiagram.crossingSign 1 = 1 := by
    rw [OrientedTangleDiagram.crossingSign_def, OrientedTangleDiagram.cubeBit_def,
      TangleDiagram.orientedSmoothingState_def]; decide
  have hs2 : whiteheadLinkDiagram.crossingSign 2 = -1 := by
    rw [OrientedTangleDiagram.crossingSign_def, OrientedTangleDiagram.cubeBit_def,
      TangleDiagram.orientedSmoothingState_def]; decide
  have hs3 : whiteheadLinkDiagram.crossingSign 3 = -1 := by
    rw [OrientedTangleDiagram.crossingSign_def, OrientedTangleDiagram.cubeBit_def,
      TangleDiagram.orientedSmoothingState_def]; decide
  rw [Fin.sum_univ_five]
  cases (whiteheadLinkDiagram.agreesOnHalfEdge ω (.inr (0, 0)) !=
      whiteheadLinkDiagram.agreesOnHalfEdge ω (.inr (0, 1))) <;>
    simp [hs0, hs1, hs2, hs3]

/-- All `4 = 2^2` generators of the Lee homology of the Whitehead link live in homological degree
`0`, with zero homology in all other degrees. -/
theorem whiteheadLinkDiagram_leeHomology_dim_zero :
    Module.finrank ℚ (leeHomology ℚ whiteheadLinkDiagram 0) = 4 := by
  rw [finrank_leeHomology_eq_card_orientations]
  let e : { ω : whiteheadLinkDiagram.toTangleDiagram.Orientation //
      whiteheadLinkDiagram.tangleLinkingNumber ω = 0 } ≃
      whiteheadLinkDiagram.toTangleDiagram.Orientation :=
    { toFun := Subtype.val
      invFun := fun ω => ⟨ω, whiteheadLinkDiagram_tangleLinkingNumber_eq_zero ω⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, whiteheadLinkDiagram.toTangleDiagram.card_orientation,
    whiteheadLinkDiagram_componentCount]
  rfl

/-! ### Example 5: Right-Handed Trefoil via `TauCeti.OrientedPDCode` and `standardLeeComplex` -/

/-- Non-vacuous witness of `standardLeeComplexIsoLeeChainComplex` on the planar
`TauCeti.rightHandedTrefoilPDCode`. -/
theorem trefoil_standardLee_iso :
    Nonempty (standardLeeComplex TauCeti.rightHandedTrefoilPDCode
        TauCeti.isPlanar_rightHandedTrefoilPDCode ℚ ≅
      leeChainComplex ℚ (toOrientedTangleDiagram TauCeti.rightHandedTrefoilPDCode
        TauCeti.isPlanar_rightHandedTrefoilPDCode)) :=
  ⟨standardLeeComplexIsoLeeChainComplex TauCeti.rightHandedTrefoilPDCode
    TauCeti.isPlanar_rightHandedTrefoilPDCode ℚ⟩

/-- The unclipped total dimension of the standard `{1, X}`-basis Lee homology of the right-handed
trefoil over `ℚ` equals `2 = 2^1`. -/
theorem trefoil_standardLeeHomology_total_dim :
    ∑ᶠ d : ℤ, Module.finrank ℚ (standardLeeHomology TauCeti.rightHandedTrefoilPDCode
        TauCeti.isPlanar_rightHandedTrefoilPDCode ℚ d) = 2 := by
  rw [finsum_finrank_standardLeeHomology_eq_two_pow, ← Nat.card_eq_fintype_card,
    TauCeti.rightHandedTrefoilPDCode.card_component,
    TauCeti.rightHandedTrefoilPDCode_componentCount]
  rfl

/-! ### Example 6: Non-Vacuous Witnesses for Proposition 3.2 and Lemma 4.1 -/

/-- Non-vacuous witness of Lemma 4.1 applied to the dotted circle `dotCircle` in `Cob1 ℚ 0`. -/
theorem example_lemma_4_1_dotCircle :
    ∃ (I : Invertible (2 : End (Cob1.circleObj (R := ℚ)))),
      let b : End (Cob1.circleObj (R := ℚ)) := End.of Cob1.dotCircle
      @redProj _ _ I b * @redProj _ _ I b = @redProj _ _ I b ∧
      @greenProj _ _ I b * @greenProj _ _ I b = @greenProj _ _ I b ∧
      @redProj _ _ I b + @greenProj _ _ I b = 1 ∧
      @redProj _ _ I b * @greenProj _ _ I b = 0 ∧
      @greenProj _ _ I b * @redProj _ _ I b = 0 := by
  let I : Invertible (2 : End (Cob1.circleObj (R := ℚ))) :=
    { invOf := End.of ((⅟(2 : ℚ)) • 𝟙 Cob1.circleObj)
      invOf_mul_self := by
        rw [← one_add_one_eq_two (R := End (Cob1.circleObj (R := ℚ)))]
        apply End.ext
        -- Unfold `End` multiplication and identity to category composition.
        change (𝟙 Cob1.circleObj + 𝟙 Cob1.circleObj) ≫ ((⅟(2 : ℚ)) • 𝟙 Cob1.circleObj) = 𝟙 _
        simp [← two_smul ℚ, smul_smul]
      mul_invOf_self := by
        rw [← one_add_one_eq_two (R := End (Cob1.circleObj (R := ℚ)))]
        apply End.ext
        -- Unfold `End` multiplication and identity to category composition.
        change ((⅟(2 : ℚ)) • 𝟙 Cob1.circleObj) ≫ (𝟙 Cob1.circleObj + 𝟙 Cob1.circleObj) = 𝟙 _
        simp [← two_smul ℚ, smul_smul] }
  have hb : (End.of (Cob1.dotCircle (R := ℚ))) * End.of Cob1.dotCircle = 1 := by
    apply End.ext
    exact Cob1.dotCircle_comp_dotCircle
  obtain ⟨⟨hr, hg⟩, hsum, ⟨hrg, hgr⟩, _⟩ := @elementary_algebra (End (Cob1.circleObj (R := ℚ))) _ I
    (End.of (Cob1.dotCircle (R := ℚ))) hb
  exact ⟨I, hr, hg, hsum, hrg, hgr⟩

/-- Non-vacuous witness of Proposition 3.2 splitting `circleObj` in `Karoubi (Cob1 ℚ 0)` into its
red and green eigenprojections. -/
theorem example_prop_3_2_circleObj :
    let p : Cob1.circleObj (R := ℚ) ⟶ Cob1.circleObj :=
      Cob1.coloringProj Cob1.circleObj ⟨Fin.elim0, fun b => Fin.elim0 b, fun _ => .red⟩
    have hp : IsProjection p := Cob1.coloringProj_idem _ _
    Nonempty ((toKaroubi (Cob1 ℚ 0)).obj Cob1.circleObj ≅
      karoubiImage p hp ⊞ (karoubiImage p hp).complement) :=
  ⟨karoubiDecompIso _ (Cob1.coloringProj_idem _ _)⟩

end Papers.arxiv_math_0606542
