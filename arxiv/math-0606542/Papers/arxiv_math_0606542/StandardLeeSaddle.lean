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

public import Papers.arxiv_math_0606542.LeeCube
public import Papers.arxiv_math_0606542.PlanarAlgebra

import Mathlib.Data.Fintype.BigOperators

/-!
# Resolved-Circle Bijection and Planar Saddle Action in `Cob1`

This module provides the two key geometric-algebraic bridges used in `StandardLee.lean` to build
the isomorphism `standardLeeComplex D hD R ≅ leeChainComplex R (toOrientedTangleDiagram D hD)`:

1. `resolvedCircleEquivGluedCircles`: canonical bijection between `D.ResolvedCircle s` and
   `Fin ((toTangleDiagramOfPDCode D hD).gluedSmoothing (D.smoothingChoice s)).circles`.
2. `cob1_planarSaddle_action`: under the `{1, X} ↔ {r, g}` diagonalization
   `LeeAlgebra.circleEquivColorFun` and `closedHomEquivColorFun`, composing a closed morphism in
   `Cob1 R 0` with a single planar saddle at crossing `a` agrees with `leeResolutionEdgeMap`
   with zero rescaling.
-/

public section

namespace Papers.arxiv_math_0606542

open CategoryTheory Finset
open TauCeti TauCeti.PDCode

universe u

section ResolvedCircleBijection

variable {n : ℕ}

theorem toTangleDiagramOfPDCode_PD_closedCircles (D : PDCode n) (hD : D.IsPlanar) :
    (toTangleDiagramOfPDCode D hD).toPlanarDiagram.closedCircles =
      D.crossinglessComponentCount :=
  ((toTangleDiagramOfPDCode D hD).toPlanarDiagram_closedCircles).trans
    (toTangleDiagramOfPDCode_closedCircles D hD)

/-- Half-edge to glued-circle map for a closed `PlanarDiagram 0 n` (no outer boundary). -/
private noncomputable def closedDotCircle (PD : PlanarDiagram 0 n)
    (Sm : Fin n → BoundarySmoothing 2) (h : HalfEdge 0 n) :
    Fin (PD.applySmoothing Sm).circles :=
  match PD.dotTarget Sm h with
  | .inl b => Fin.elim0 b
  | .inr j => j

private theorem fullColor_eq_closedDotCircle (PD : PlanarDiagram 0 n)
    (Sm : Fin n → BoundarySmoothing 2) (c : Fin (PD.applySmoothing Sm).circles → Color)
    (h : HalfEdge 0 n) :
    PD.fullColor Sm Fin.elim0 (PD.splitCirc Sm c).snd.snd h = c (closedDotCircle PD Sm h) := by
  let C : (PD.applySmoothing Sm).Coloring := ⟨Fin.elim0, fun b => Fin.elim0 b, c⟩
  have h1 := PD.fullColor_eq_dotTarget Sm C h
  have hsc : (fun nc => C.circ ((PD.circleIdxEquiv Sm).symm (.inr (.inr nc)))) =
      (PD.splitCirc Sm c).snd.snd := funext fun nc => (PD.splitCirc_snd_snd_eq Sm c nc).symm
  rw [hsc] at h1
  dsimp only [closedDotCircle]
  cases hdt : PD.dotTarget Sm h with
  | inl b => exact Fin.elim0 b
  | inr j => rw [hdt] at h1; exact h1

private theorem closedDotCircle_wiring (PD : PlanarDiagram 0 n)
    (Sm : Fin n → BoundarySmoothing 2) (h : HalfEdge 0 n) :
    closedDotCircle PD Sm (PD.wiring h) = closedDotCircle PD Sm h := by
  let c : Fin (PD.applySmoothing Sm).circles → Color :=
    fun j => if j = closedDotCircle PD Sm h then .red else .green
  have h1 := PD.fullColor_wiring Sm Fin.elim0 (PD.splitCirc Sm c).snd.snd h
  rw [fullColor_eq_closedDotCircle, fullColor_eq_closedDotCircle] at h1
  dsimp only [c] at h1
  rw [ite_eq_left rfl] at h1
  by_contra hne
  rw [ite_eq_right hne] at h1
  exact Color.noConfusion h1

private theorem closedDotCircle_tildeMatch (PD : PlanarDiagram 0 n)
    (Sm : Fin n → BoundarySmoothing 2) (h : HalfEdge 0 n) :
    closedDotCircle PD Sm (PD.tildeMatch Sm h) = closedDotCircle PD Sm h := by
  let c : Fin (PD.applySmoothing Sm).circles → Color :=
    fun j => if j = closedDotCircle PD Sm h then .red else .green
  have h1 := PD.fullColor_tildeMatch Sm Fin.elim0 (PD.splitCirc Sm c).snd.snd h
  rw [fullColor_eq_closedDotCircle, fullColor_eq_closedDotCircle] at h1
  dsimp only [c] at h1
  rw [ite_eq_left rfl] at h1
  by_contra hne
  rw [ite_eq_right hne] at h1
  exact Color.noConfusion h1

private theorem sls_he_wiring (D : PDCode n) (hD : D.IsPlanar) (h : HalfEdge 0 n) :
    (pdCodeHalfEdgeEquiv D).symm ((toTangleDiagramOfPDCode D hD).toPlanarDiagram.wiring h) =
      D.edgePair.val ((pdCodeHalfEdgeEquiv D).symm h) := by
  rw [(toTangleDiagramOfPDCode D hD).toPlanarDiagram_wiring,
    toTangleDiagramOfPDCode_pairing D hD]
  simp [Equiv.permCongr_apply]

private theorem sls_he_tildeMatch (D : PDCode n) (hD : D.IsPlanar) (s : Fin n → Bool)
    (h : HalfEdge 0 n) :
    (pdCodeHalfEdgeEquiv D).symm
        ((toTangleDiagramOfPDCode D hD).toPlanarDiagram.tildeMatch
          (fun i => Cob1.crossingSmoothing (D.smoothingChoice s i)) h) =
      D.smoothingTurn (D.smoothingChoice s) ((pdCodeHalfEdgeEquiv D).symm h) := by
  rcases h with b | ⟨i, sl⟩
  · exact Fin.elim0 b
  · rw [PlanarDiagram.tildeMatch_inr]
    -- Unfold `Cob1.crossingSmoothing` pairing on slot `sl` to `slotSmoothing`.
    change (pdCodeHalfEdgeEquiv D).symm (.inr (i, slotSmoothing (D.smoothingChoice s i) sl)) =
      D.smoothingTurn (D.smoothingChoice s) ((pdCodeHalfEdgeEquiv D).symm (.inr (i, sl)))
    rw [pdCodeHalfEdgeEquiv_symm_inr, pdCodeHalfEdgeEquiv_symm_inr,
      D.crossing_apply i sl, D.smoothingTurn_crossing]

private theorem sls_closedDotCircle_sound (D : PDCode n) (hD : D.IsPlanar) (s : Fin n → Bool)
    {x y : Fin (4 * n)} (hrel : Relation.EqvGen (D.CircleStep s) x y) :
    closedDotCircle (toTangleDiagramOfPDCode D hD).toPlanarDiagram
        (fun i => Cob1.crossingSmoothing (D.smoothingChoice s i)) (pdCodeHalfEdgeEquiv D x) =
      closedDotCircle (toTangleDiagramOfPDCode D hD).toPlanarDiagram
        (fun i => Cob1.crossingSmoothing (D.smoothingChoice s i)) (pdCodeHalfEdgeEquiv D y) := by
  let PD := (toTangleDiagramOfPDCode D hD).toPlanarDiagram
  let Sm : Fin n → BoundarySmoothing 2 :=
    fun i => Cob1.crossingSmoothing (D.smoothingChoice s i)
  let eH : HalfEdge 0 n ≃ Fin (4 * n) := (pdCodeHalfEdgeEquiv D).symm
  induction hrel with
  | rel a b hab =>
    rcases hab with rfl | rfl
    · have h1 : eH.symm (D.edgePair.val a) = PD.wiring (eH.symm a) :=
        eH.injective (by rw [eH.apply_symm_apply, sls_he_wiring, eH.apply_symm_apply])
      exact ((congrArg (closedDotCircle PD Sm) h1).trans (closedDotCircle_wiring PD Sm _)).symm
    · have h1 : eH.symm (D.smoothingTurn (D.smoothingChoice s) a) =
          PD.tildeMatch Sm (eH.symm a) :=
        eH.injective (by rw [eH.apply_symm_apply, sls_he_tildeMatch, eH.apply_symm_apply])
      exact ((congrArg (closedDotCircle PD Sm) h1).trans (closedDotCircle_tildeMatch PD Sm _)).symm
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem sls_evenGlue_sameCycle_circleStep (D : PDCode n) (hD : D.IsPlanar)
    (s : Fin n → Bool)
    (x y : (toTangleDiagramOfPDCode D hD).toPlanarDiagram.EvenHalfEdge)
    (hsc : ((toTangleDiagramOfPDCode D hD).toPlanarDiagram.evenGluePerm
      (fun i => Cob1.crossingSmoothing (D.smoothingChoice s i))).SameCycle x y) :
    Relation.EqvGen (D.CircleStep s)
      ((pdCodeHalfEdgeEquiv D).symm x.val) ((pdCodeHalfEdgeEquiv D).symm y.val) := by
  let PD := (toTangleDiagramOfPDCode D hD).toPlanarDiagram
  let Sm : Fin n → BoundarySmoothing 2 :=
    fun i => Cob1.crossingSmoothing (D.smoothingChoice s i)
  let eH : HalfEdge 0 n ≃ Fin (4 * n) := (pdCodeHalfEdgeEquiv D).symm
  have hstep : ∀ z : PD.EvenHalfEdge,
      Relation.EqvGen (D.CircleStep s) (eH z.val) (eH (PD.evenGluePerm Sm z).val) := fun z => by
    rw [PD.evenGluePerm_apply Sm z, sls_he_wiring, sls_he_tildeMatch]
    exact Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.rel _ _ (Or.inr rfl)) (Relation.EqvGen.rel _ _ (Or.inl rfl))
  rcases hsc with ⟨m, hm⟩
  subst hm
  induction m using Int.induction_on with
  | zero => exact Relation.EqvGen.refl _
  | succ k ih =>
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    exact Relation.EqvGen.trans _ _ _ ih (hstep _)
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    have hback := hstep ((PD.evenGluePerm Sm)⁻¹ (((PD.evenGluePerm Sm) ^ (- (k : ℤ))) x))
    have hinv : (PD.evenGluePerm Sm)
          ((PD.evenGluePerm Sm)⁻¹ (((PD.evenGluePerm Sm) ^ (- (k : ℤ))) x)) =
        ((PD.evenGluePerm Sm) ^ (- (k : ℤ))) x := by
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    rw [hinv] at hback
    exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.symm _ _ hback)

private theorem sls_closedDotCircle_newCircle (PD : PlanarDiagram 0 n)
    (Sm : Fin n → BoundarySmoothing 2) (x : PD.EvenHalfEdge) (nc : PD.NewCircle Sm)
    (hq : Quotient.mk (Equiv.Perm.SameCycle.setoid (PD.evenGluePerm Sm)) x = nc.val) :
    closedDotCircle PD Sm x.val = (PD.circleIdxEquiv Sm).symm (.inr (.inr nc)) := by
  let j₀ := (PD.circleIdxEquiv Sm).symm (.inr (.inr nc))
  let c : Fin (PD.applySmoothing Sm).circles → Color :=
    fun j => if j = j₀ then .red else .green
  have h1 := fullColor_eq_closedDotCircle PD Sm c x.val
  rw [PD.fullColor_newCircle Sm Fin.elim0 (PD.splitCirc Sm c).snd.snd x nc hq,
    PD.splitCirc_snd_snd_eq Sm c nc] at h1
  dsimp only [c] at h1
  rw [ite_eq_left rfl] at h1
  by_contra hne
  rw [ite_eq_right hne] at h1
  exact Color.noConfusion h1

/-- Canonical bijection between `D.ResolvedCircle s` and the circles of the glued smoothing of
`toTangleDiagramOfPDCode D hD` at state `s`. -/
noncomputable def resolvedCircleEquivGluedCircles (D : PDCode n) (hD : D.IsPlanar)
    (s : Fin n → Bool) :
    D.ResolvedCircle s ≃
      Fin ((toTangleDiagramOfPDCode D hD).toPlanarDiagram.applySmoothing
        (fun i => Cob1.crossingSmoothing (D.smoothingChoice s i))).circles := by
  let PD := (toTangleDiagramOfPDCode D hD).toPlanarDiagram
  let Sm : Fin n → BoundarySmoothing 2 :=
    fun i => Cob1.crossingSmoothing (D.smoothingChoice s i)
  let eH : HalfEdge 0 n ≃ Fin (4 * n) := (pdCodeHalfEdgeEquiv D).symm
  let toFun : D.ResolvedCircle s → Fin (PD.applySmoothing Sm).circles :=
    Sum.elim
      (Quotient.lift (fun x => closedDotCircle PD Sm (eH.symm x)) fun _ _ hxy =>
        sls_closedDotCircle_sound D hD s hxy)
      (fun i => (PD.circleIdxEquiv Sm).symm
        (.inr (.inl (Fin.cast (toTangleDiagramOfPDCode_PD_closedCircles D hD).symm i))))
  let invFun : Fin (PD.applySmoothing Sm).circles → D.ResolvedCircle s := fun j =>
    match PD.circleIdxEquiv Sm j with
    | .inl ⟨_, r⟩ => Fin.elim0 r
    | .inr (.inl i) => .inr (Fin.cast (toTangleDiagramOfPDCode_PD_closedCircles D hD) i)
    | .inr (.inr nc) => .inl ⟦eH (Quotient.out nc.val).val⟧
  refine ⟨toFun, invFun, ?_, ?_⟩
  · intro C
    rcases C with C | i
    · induction C using Quotient.ind with
      | _ x =>
        dsimp only [toFun, invFun, Sum.elim_inl, Quotient.lift_mk]
        let h := eH.symm x
        let x₀ : PD.EvenHalfEdge :=
          if hp : PD.parity h = false then ⟨h, hp⟩
          else ⟨PD.wiring h, by rw [PD.parity_wiring]; cases h' : PD.parity h <;> simp_all⟩
        have hx₀_cd : closedDotCircle PD Sm h = closedDotCircle PD Sm x₀.val := by
          dsimp only [x₀]
          split_ifs with hp
          · rfl
          · exact (closedDotCircle_wiring PD Sm h).symm
        have hx₀_eq : Relation.EqvGen (D.CircleStep s) (eH x₀.val) x := by
          dsimp only [x₀]
          split_ifs with hp
          · rw [eH.apply_symm_apply]; exact Relation.EqvGen.refl _
          · rw [sls_he_wiring, eH.apply_symm_apply]
            exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
        cases horb : PD.evenGlueOrbitEquiv Sm
            (Quotient.mk (Equiv.Perm.SameCycle.setoid (PD.evenGluePerm Sm)) x₀) with
        | inl b => exact Fin.elim0 b.val
        | inr nc =>
          have hq : Quotient.mk (Equiv.Perm.SameCycle.setoid (PD.evenGluePerm Sm)) x₀ = nc.val := by
            have := congrArg (PD.evenGlueOrbitEquiv Sm).symm horb
            simpa only [Equiv.symm_apply_apply, PlanarDiagram.evenGlueOrbitEquiv_symm_inr]
              using this
          have hcd : closedDotCircle PD Sm h = (PD.circleIdxEquiv Sm).symm (.inr (.inr nc)) :=
            hx₀_cd.trans (sls_closedDotCircle_newCircle PD Sm x₀ nc hq)
          rw [hcd, Equiv.apply_symm_apply]
          apply congrArg Sum.inl
          apply Quotient.sound
          have hsc : (PD.evenGluePerm Sm).SameCycle (Quotient.out nc.val) x₀ :=
            Quotient.exact ((Quotient.out_eq nc.val).trans hq.symm)
          exact Relation.EqvGen.trans _ _ _
            (sls_evenGlue_sameCycle_circleStep D hD s _ _ hsc) hx₀_eq
    · dsimp only [toFun, invFun, Sum.elim_inr]
      rw [Equiv.apply_symm_apply]
      simp
  · intro j
    dsimp only [invFun]
    cases hj : PD.circleIdxEquiv Sm j with
    | inl p => exact Fin.elim0 p.snd
    | inr q =>
      cases q with
      | inl i =>
        dsimp only [toFun, Sum.elim_inr]
        have hcast : Fin.cast (toTangleDiagramOfPDCode_PD_closedCircles D hD).symm
            (Fin.cast (toTangleDiagramOfPDCode_PD_closedCircles D hD) i) = i := Fin.ext rfl
        rw [hcast]
        have := congrArg (PD.circleIdxEquiv Sm).symm hj
        simpa only [Equiv.symm_apply_apply] using this.symm
      | inr nc =>
        dsimp only [toFun, Sum.elim_inl, Quotient.lift_mk]
        rw [eH.symm_apply_apply,
          sls_closedDotCircle_newCircle PD Sm (Quotient.out nc.val) nc (Quotient.out_eq nc.val)]
        have := congrArg (PD.circleIdxEquiv Sm).symm hj
        simpa only [Equiv.symm_apply_apply] using this.symm

theorem fullColor_eq_resolvedCircleEquiv (D : PDCode n) (hD : D.IsPlanar)
    (s : Fin n → Bool)
    (c : Fin ((toTangleDiagramOfPDCode D hD).toPlanarDiagram.applySmoothing
      (fun i => Cob1.crossingSmoothing (D.smoothingChoice s i))).circles → Color)
    (x : Fin (4 * n)) :
    (toTangleDiagramOfPDCode D hD).toPlanarDiagram.fullColor
        (fun i => Cob1.crossingSmoothing (D.smoothingChoice s i))
        Fin.elim0
        ((toTangleDiagramOfPDCode D hD).toPlanarDiagram.splitCirc
          (fun i => Cob1.crossingSmoothing (D.smoothingChoice s i)) c).snd.snd
        ((pdCodeHalfEdgeEquiv D) x) =
      c (resolvedCircleEquivGluedCircles D hD s (.inl ⟦x⟧)) :=
  fullColor_eq_closedDotCircle _ _ c _

theorem splitCirc_diag_eq_resolvedCircleEquiv (D : PDCode n) (hD : D.IsPlanar)
    (s : Fin n → Bool)
    (c : Fin ((toTangleDiagramOfPDCode D hD).toPlanarDiagram.applySmoothing
      (fun i => Cob1.crossingSmoothing (D.smoothingChoice s i))).circles → Color)
    (i : Fin D.crossinglessComponentCount) :
    ((toTangleDiagramOfPDCode D hD).toPlanarDiagram.splitCirc
        (fun j => Cob1.crossingSmoothing (D.smoothingChoice s j)) c).snd.fst
      (Fin.cast (toTangleDiagramOfPDCode_PD_closedCircles D hD).symm i) =
      c (resolvedCircleEquivGluedCircles D hD s (.inr i)) := by
  rw [PlanarDiagram.splitCirc_snd_fst_eq]
  rfl

end ResolvedCircleBijection

/-! ### Closed Hom-Modules and Planar Saddle Action in `Cob1 R 0` -/

section Cob1SaddleAction

variable {n : ℕ} (R : Type u) [CommRing R] [Invertible (2 : R)]

/-- For a closed smoothing `S : Cob1 R 0`, `Cob1.emptyObj ⟶ S` is canonically linearly
isomorphic to `(Fin S.smoothing.circles → Color) → R`. -/
noncomputable def closedHomEquivColorFun (S : Cob1 R 0) :
    (Cob1.emptyObj (R := R) ⟶ S) ≃ₗ[R] (Fin S.smoothing.circles → Color) → R where
  toFun x c := x.coeff ⟨Fin.elim0, fun b => Fin.elim0 b, fun b => Fin.elim0 b, Fin.elim0, c⟩
  invFun v := ⟨fun p => v p.circ₂⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    ext p
    rcases p with ⟨bd, h1, h2, c1, c2⟩
    have hbd : bd = Fin.elim0 := funext fun b => Fin.elim0 b
    have hc1 : c1 = Fin.elim0 := funext fun b => Fin.elim0 b
    subst hbd; subst hc1; rfl
  right_inv _ := rfl

private theorem closedHom_toSymMatrix (S : Cob1 R 0) (x : Cob1.emptyObj (R := R) ⟶ S)
    (c₀ : Cob1.emptySmoothing.ColoringAt Fin.elim0) (c : S.smoothing.ColoringAt Fin.elim0) :
    Cob1.toSymMatrix x Fin.elim0 c₀ c =
      QuadExt.ofBaseHom (closedHomEquivColorFun R S x c.circ) *
        ((QuadExt.alphaUnit (R := R) .red ^ (-(S.smoothing.circCount c.circ .red : ℤ)) :
            (QuadExt R)ˣ) : QuadExt R) *
        ((QuadExt.alphaUnit (R := R) .green ^ (-(S.smoothing.circCount c.circ .green : ℤ)) :
            (QuadExt R)ˣ) : QuadExt R) := by
  rw [Cob1.toSymMatrix_apply]
  have hse : ∀ κ : Color,
      symExp Cob1.emptySmoothing S.smoothing Fin.elim0 c₀.hbd c.hbd c₀.circ c.circ κ =
        -(S.smoothing.circCount c.circ κ : ℤ) := fun κ => by
    rw [symExp_def]
    have h1 : Fintype.card (EvenPt 0 Fin.elim0 κ) = 0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun p => Fin.elim0 p.val⟩
    have h2 : orbitCount (loopPerm Cob1.emptySmoothing S.smoothing Fin.elim0 c₀.hbd c.hbd κ) = 0 :=
      Nat.eq_zero_of_le_zero ((Equiv.Perm.orbitCount_le_card _).trans
        (by rw [Nat.card_eq_fintype_card, h1]))
    have h3 : Cob1.emptySmoothing.circCount c₀.circ κ = 0 := by
      rw [Cob1.emptySmoothing.circCount_def]
      exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _)
    rw [h1, h2, h3]; omega
  rw [hse .red, hse .green]
  congr 2; congr 1
  dsimp only [closedHomEquivColorFun, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  ext b
  · exact Fin.elim0 b
  · exact Fin.elim0 b
  · rfl

/-- Shared counting helper: when `f : α → β` is surjective with a single 2-element fibre over `b₀`
and singleton fibres elsewhere, pulling back a colouring `col : β → Color` along `f` increases the
count of colour `col b₀` by `1` and leaves the other colour unchanged. -/
private theorem card_pullback_two_to_one {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (f : α → β) (b₀ : β)
    (hfib : ∀ b : β, #{a : α | f a = b} = if b = b₀ then 2 else 1)
    (col : β → Color) (κ : Color) :
    (#{a : α | col (f a) = κ} : ℤ) =
      (#{b : β | col b = κ} : ℤ) + if κ = col b₀ then 1 else 0 := by
  classical
  have hsplit : #{a : α | col (f a) = κ} =
      ∑ b ∈ Finset.univ.filter (fun b : β => col b = κ), #{a : α | f a = b} := by
    rw [← Finset.card_biUnion]
    · congr 1; ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h => ⟨f a, h, rfl⟩, fun ⟨_, h1, h2⟩ => h2 ▸ h1⟩
    · intro x _ y _ hxy
      exact Finset.disjoint_left.mpr fun a h1 h2 =>
        hxy ((Finset.mem_filter.mp h1).right.symm.trans (Finset.mem_filter.mp h2).right)
  rw [hsplit]
  simp_rw [hfib]
  have hsum :
      ∑ b ∈ Finset.univ.filter (fun b : β => col b = κ), (if b = b₀ then (2 : ℕ) else 1) =
        #{b : β | col b = κ} + if κ = col b₀ then 1 else 0 := by
    by_cases hκ : κ = col b₀
    · subst hκ
      have hmem : b₀ ∈ Finset.univ.filter (fun b : β => col b = col b₀) := by simp
      rw [ite_eq_left rfl, ← Finset.add_sum_erase _ _ hmem, ite_eq_left rfl]
      have hrest :
          ∑ b ∈ (Finset.univ.filter (fun b : β => col b = col b₀)).erase b₀,
            (if b = b₀ then (2 : ℕ) else 1) =
          #((Finset.univ.filter (fun b : β => col b = col b₀)).erase b₀) := by
        rw [Finset.sum_congr rfl fun b hb => ite_eq_right (Finset.mem_erase.mp hb).left,
          Finset.sum_const, smul_eq_mul, mul_one]
      rw [hrest, Finset.card_erase_of_mem hmem]
      have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
    · rw [ite_eq_right hκ, add_zero]
      rw [Finset.sum_congr rfl fun b hb => ite_eq_right (fun h => hκ (by
        have h1 := (Finset.mem_filter.mp hb).right
        rw [h] at h1; exact h1.symm)), Finset.sum_const, smul_eq_mul, mul_one]
  rw [hsum]; push_cast; split_ifs <;> omega

private theorem sls_quadExt_cancel_alpha {r₁ r₂ : R} (a₁ a₂ : ℤ)
    (h : QuadExt.ofBaseHom r₁ *
          ((QuadExt.alphaUnit (R := R) .red ^ a₁ : (QuadExt R)ˣ) : QuadExt R) *
          ((QuadExt.alphaUnit (R := R) .green ^ a₂ : (QuadExt R)ˣ) : QuadExt R) =
        QuadExt.ofBaseHom r₂ *
          ((QuadExt.alphaUnit (R := R) .red ^ a₁ : (QuadExt R)ˣ) : QuadExt R) *
          ((QuadExt.alphaUnit (R := R) .green ^ a₂ : (QuadExt R)ˣ) : QuadExt R)) :
    r₁ = r₂ := by
  let u₁ : (QuadExt R)ˣ := QuadExt.alphaUnit (R := R) .red ^ a₁
  let u₂ : (QuadExt R)ˣ := QuadExt.alphaUnit (R := R) .green ^ a₂
  have h1 : QuadExt.ofBaseHom r₁ * (u₁ : QuadExt R) =
      QuadExt.ofBaseHom r₂ * (u₁ : QuadExt R) := by
    have := congrArg (· * ((u₂⁻¹ : (QuadExt R)ˣ) : QuadExt R)) h
    rw [mul_assoc (QuadExt.ofBaseHom r₁ * (u₁ : QuadExt R)),
      mul_assoc (QuadExt.ofBaseHom r₂ * (u₁ : QuadExt R)),
      ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one, mul_one] at this
    exact this
  have h2 : QuadExt.ofBaseHom r₁ = QuadExt.ofBaseHom r₂ := by
    have := congrArg (· * ((u₁⁻¹ : (QuadExt R)ˣ) : QuadExt R)) h1
    rw [mul_assoc, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one,
      mul_one] at this
    exact this
  exact QuadExt.ofBaseHom_injective h2

private theorem sls_circCount_bij {S : BoundarySmoothing 0} {α : Type} [Fintype α]
    (e : α ≃ Fin S.circles) (c : Fin S.circles → Color) (κ : Color) :
    S.circCount c κ = #{x : α | c (e x) = κ} := by
  rw [S.circCount_def]
  refine Finset.card_bij (fun j _ => e.symm j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simpa only [e.apply_symm_apply] using hj
  · intro j₁ _ j₂ _ h; exact e.symm.injective h
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact ⟨e x, by simp [hx], e.symm_apply_apply x⟩

private theorem sls_alpha_merge_cancel {r₁ r₂ : R} {κ₀ : Color} {nr₁ ng₁ nr₂ ng₂ : ℕ}
    (hred : (nr₁ : ℤ) = (nr₂ : ℤ) + if Color.red = κ₀ then 1 else 0)
    (hgrn : (ng₁ : ℤ) = (ng₂ : ℤ) + if Color.green = κ₀ then 1 else 0)
    (h : QuadExt.ofBaseHom r₁ *
          ((QuadExt.alphaUnit (R := R) .red ^ (-(nr₂ : ℤ)) : (QuadExt R)ˣ) : QuadExt R) *
          ((QuadExt.alphaUnit (R := R) .green ^ (-(ng₂ : ℤ)) : (QuadExt R)ˣ) : QuadExt R) =
        QuadExt.ofBaseHom r₂ *
          ((QuadExt.alphaUnit (R := R) .red ^ (-(nr₁ : ℤ)) : (QuadExt R)ˣ) : QuadExt R) *
          ((QuadExt.alphaUnit (R := R) .green ^ (-(ng₁ : ℤ)) : (QuadExt R)ˣ) : QuadExt R) *
          ((QuadExt.alphaUnit (R := R) κ₀ ^ (1 : ℤ) : (QuadExt R)ˣ) : QuadExt R)) :
    r₁ = r₂ := by
  apply sls_quadExt_cancel_alpha R (-(nr₂ : ℤ)) (-(ng₂ : ℤ))
  rw [h]
  cases κ₀
  · rw [ite_eq_left rfl] at hred; rw [ite_eq_right (by decide)] at hgrn
    rw [hred, hgrn, add_zero]
    have hpow :
        ((QuadExt.alphaUnit (R := R) .red ^ (-((nr₂ : ℤ) + 1)) : (QuadExt R)ˣ) : QuadExt R) *
        ((QuadExt.alphaUnit (R := R) .red ^ (1 : ℤ) : (QuadExt R)ˣ) : QuadExt R) =
        ((QuadExt.alphaUnit (R := R) .red ^ (-(nr₂ : ℤ)) : (QuadExt R)ˣ) : QuadExt R) := by
      rw [← Units.val_mul, ← zpow_add]; congr 2; omega
    calc _ = QuadExt.ofBaseHom r₂ *
          (((QuadExt.alphaUnit (R := R) .red ^ (-((nr₂ : ℤ) + 1)) : (QuadExt R)ˣ) : QuadExt R) *
            ((QuadExt.alphaUnit (R := R) .red ^ (1 : ℤ) : (QuadExt R)ˣ) : QuadExt R)) *
          ((QuadExt.alphaUnit (R := R) .green ^ (-(ng₂ : ℤ)) : (QuadExt R)ˣ) : QuadExt R) := by
          ring
      _ = _ := by rw [hpow]
  · rw [ite_eq_right (by decide)] at hred; rw [ite_eq_left rfl] at hgrn
    rw [hred, hgrn, add_zero]
    have hpow :
        ((QuadExt.alphaUnit (R := R) .green ^ (-((ng₂ : ℤ) + 1)) : (QuadExt R)ˣ) : QuadExt R) *
        ((QuadExt.alphaUnit (R := R) .green ^ (1 : ℤ) : (QuadExt R)ˣ) : QuadExt R) =
        ((QuadExt.alphaUnit (R := R) .green ^ (-(ng₂ : ℤ)) : (QuadExt R)ˣ) : QuadExt R) := by
      rw [← Units.val_mul, ← zpow_add]; congr 2; omega
    calc _ = QuadExt.ofBaseHom r₂ *
          ((QuadExt.alphaUnit (R := R) .red ^ (-(nr₂ : ℤ)) : (QuadExt R)ˣ) : QuadExt R) *
          (((QuadExt.alphaUnit (R := R) .green ^ (-((ng₂ : ℤ) + 1)) : (QuadExt R)ˣ) : QuadExt R) *
            ((QuadExt.alphaUnit (R := R) .green ^ (1 : ℤ) : (QuadExt R)ˣ) : QuadExt R)) := by
          ring
      _ = _ := by rw [hpow]

private theorem sls_alpha_split_cancel {r₁ r₂ : R} {κ₀ : Color} {nr₁ ng₁ nr₂ ng₂ : ℕ}
    (hred : (nr₂ : ℤ) = (nr₁ : ℤ) + if Color.red = κ₀ then 1 else 0)
    (hgrn : (ng₂ : ℤ) = (ng₁ : ℤ) + if Color.green = κ₀ then 1 else 0)
    (h : QuadExt.ofBaseHom r₁ *
          ((QuadExt.alphaUnit (R := R) .red ^ (-(nr₂ : ℤ)) : (QuadExt R)ˣ) : QuadExt R) *
          ((QuadExt.alphaUnit (R := R) .green ^ (-(ng₂ : ℤ)) : (QuadExt R)ˣ) : QuadExt R) =
        QuadExt.ofBaseHom r₂ *
          ((QuadExt.alphaUnit (R := R) .red ^ (-(nr₁ : ℤ)) : (QuadExt R)ˣ) : QuadExt R) *
          ((QuadExt.alphaUnit (R := R) .green ^ (-(ng₁ : ℤ)) : (QuadExt R)ˣ) : QuadExt R) *
          ((QuadExt.alphaUnit (R := R) κ₀ ^ (1 : ℤ) : (QuadExt R)ˣ) : QuadExt R)) :
    r₁ = κ₀.lambda * r₂ := by
  apply sls_quadExt_cancel_alpha R (-(nr₂ : ℤ)) (-(ng₂ : ℤ))
  rw [h, map_mul]
  have halpha_sq : ∀ κ : Color,
      ((QuadExt.alphaUnit (R := R) κ ^ (2 : ℤ) : (QuadExt R)ˣ) : QuadExt R) =
        QuadExt.ofBaseHom (κ.lambda (R := R)) := fun κ => by
    rw [QuadExt.alphaUnit_sq, Units.coe_map]
    exact congrArg QuadExt.ofBaseHom (Color.lambdaUnit_val κ)
  cases κ₀
  · rw [ite_eq_left rfl] at hred; rw [ite_eq_right (by decide)] at hgrn
    have hred' : -(nr₁ : ℤ) = -(nr₂ : ℤ) + 1 := by omega
    have hgrn' : -(ng₁ : ℤ) = -(ng₂ : ℤ) := by omega
    rw [hred', hgrn']
    have hpow :
        ((QuadExt.alphaUnit (R := R) .red ^ (-(nr₂ : ℤ) + 1) : (QuadExt R)ˣ) : QuadExt R) *
        ((QuadExt.alphaUnit (R := R) .red ^ (1 : ℤ) : (QuadExt R)ˣ) : QuadExt R) =
        QuadExt.ofBaseHom (Color.red.lambda (R := R)) *
          ((QuadExt.alphaUnit (R := R) .red ^ (-(nr₂ : ℤ)) : (QuadExt R)ˣ) : QuadExt R) := by
      rw [← halpha_sq .red, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
      congr 2; omega
    calc _ = QuadExt.ofBaseHom r₂ *
          (((QuadExt.alphaUnit (R := R) .red ^ (-(nr₂ : ℤ) + 1) : (QuadExt R)ˣ) : QuadExt R) *
            ((QuadExt.alphaUnit (R := R) .red ^ (1 : ℤ) : (QuadExt R)ˣ) : QuadExt R)) *
          ((QuadExt.alphaUnit (R := R) .green ^ (-(ng₂ : ℤ)) : (QuadExt R)ˣ) : QuadExt R) := by
          ring
      _ = _ := by rw [hpow]; ring
  · rw [ite_eq_right (by decide)] at hred; rw [ite_eq_left rfl] at hgrn
    have hred' : -(nr₁ : ℤ) = -(nr₂ : ℤ) := by omega
    have hgrn' : -(ng₁ : ℤ) = -(ng₂ : ℤ) + 1 := by omega
    rw [hred', hgrn']
    have hpow :
        ((QuadExt.alphaUnit (R := R) .green ^ (-(ng₂ : ℤ) + 1) : (QuadExt R)ˣ) : QuadExt R) *
        ((QuadExt.alphaUnit (R := R) .green ^ (1 : ℤ) : (QuadExt R)ˣ) : QuadExt R) =
        QuadExt.ofBaseHom (Color.green.lambda (R := R)) *
          ((QuadExt.alphaUnit (R := R) .green ^ (-(ng₂ : ℤ)) : (QuadExt R)ˣ) : QuadExt R) := by
      rw [← halpha_sq .green, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
      congr 2; omega
    calc _ = QuadExt.ofBaseHom r₂ *
          ((QuadExt.alphaUnit (R := R) .red ^ (-(nr₂ : ℤ)) : (QuadExt R)ˣ) : QuadExt R) *
          (((QuadExt.alphaUnit (R := R) .green ^ (-(ng₂ : ℤ) + 1) : (QuadExt R)ˣ) : QuadExt R) *
            ((QuadExt.alphaUnit (R := R) .green ^ (1 : ℤ) : (QuadExt R)ˣ) : QuadExt R)) := by
          ring
      _ = _ := by rw [hpow]; ring

private theorem sls_toSymMatrix_planarSaddle (D : PDCode n) (hD : D.IsPlanar)
    {s t : Fin n → Bool} {a : Fin n}
    (hst : ∀ j, j ≠ a → s j = t j) (ha : s a ≠ t a)
    (fSad : ∀ i : Fin n, Cob1.crossingObj (R := R) (D.smoothingChoice s i) ⟶
      Cob1.crossingObj (R := R) (D.smoothingChoice t i))
    (hfSad_a : fSad a = Cob1.saddle (R := R) (D.smoothingChoice s a) ≫
      eqToHom (by rw [D.smoothingChoice_eq_not_smoothingChoice ha]))
    (hfSad_ne : ∀ i (hi : i ≠ a), fSad i =
      eqToHom (by rw [D.smoothingChoice_eq_smoothingChoice (hst i hi)]))
    (c₁At : ((toTangleDiagramOfPDCode D hD).toPlanarDiagram.applyObj
      (fun i => Cob1.crossingObj (R := R) (D.smoothingChoice s i))).smoothing.ColoringAt Fin.elim0)
    (c₂At : ((toTangleDiagramOfPDCode D hD).toPlanarDiagram.applyObj
      (fun i => Cob1.crossingObj (R := R) (D.smoothingChoice t i))).smoothing.ColoringAt
        Fin.elim0) :
    Cob1.toSymMatrix ((toTangleDiagramOfPDCode D hD).toPlanarDiagram.planarMap fSad)
        Fin.elim0 c₁At c₂At =
      if (∀ z : Fin (4 * n), c₁At.circ (resolvedCircleEquivGluedCircles D hD s (.inl ⟦z⟧)) =
            c₂At.circ (resolvedCircleEquivGluedCircles D hD t (.inl ⟦z⟧))) ∧
         (∀ i : Fin D.crossinglessComponentCount,
           c₁At.circ (resolvedCircleEquivGluedCircles D hD s (.inr i)) =
           c₂At.circ (resolvedCircleEquivGluedCircles D hD t (.inr i))) then
        ((QuadExt.alphaUnit (R := R)
            (c₂At.circ (resolvedCircleEquivGluedCircles D hD t (.inl ⟦D.crossing a 0⟧))) ^
            (1 : ℤ) : (QuadExt R)ˣ) : QuadExt R)
      else 0 := by
  let PD := (toTangleDiagramOfPDCode D hD).toPlanarDiagram
  let eS := resolvedCircleEquivGluedCircles D hD s
  let eT := resolvedCircleEquivGluedCircles D hD t
  let SmS : Fin n → BoundarySmoothing 2 := fun i => Cob1.crossingSmoothing (D.smoothingChoice s i)
  let SmT : Fin n → BoundarySmoothing 2 := fun i => Cob1.crossingSmoothing (D.smoothingChoice t i)
  rw [PD.toSymMatrix_planarMap fSad Fin.elim0 c₁At c₂At]
  have hcond_iff :
      (PD.fullColor SmS Fin.elim0 (PD.splitCirc SmS c₁At.circ).snd.snd =
          PD.fullColor SmT Fin.elim0 (PD.splitCirc SmT c₂At.circ).snd.snd ∧
        (PD.splitCirc SmS c₁At.circ).snd.fst = (PD.splitCirc SmT c₂At.circ).snd.fst) ↔
      ((∀ z : Fin (4 * n), c₁At.circ (eS (.inl ⟦z⟧)) = c₂At.circ (eT (.inl ⟦z⟧))) ∧
       (∀ i : Fin D.crossinglessComponentCount,
         c₁At.circ (eS (.inr i)) = c₂At.circ (eT (.inr i)))) := by
    constructor
    · rintro ⟨hfc, hdiag⟩
      refine ⟨fun z => ?_, fun i => ?_⟩
      · have hz := congrFun hfc ((pdCodeHalfEdgeEquiv D) z)
        exact (fullColor_eq_resolvedCircleEquiv D hD s c₁At.circ z).symm.trans
          (hz.trans (fullColor_eq_resolvedCircleEquiv D hD t c₂At.circ z))
      · have hi := congrFun hdiag
          (Fin.cast (toTangleDiagramOfPDCode_PD_closedCircles D hD).symm i)
        exact (splitCirc_diag_eq_resolvedCircleEquiv D hD s c₁At.circ i).symm.trans
          (hi.trans (splitCirc_diag_eq_resolvedCircleEquiv D hD t c₂At.circ i))
    · rintro ⟨hhe, hdiag⟩
      refine ⟨funext fun h => ?_, funext fun i => ?_⟩
      · have h1 := fullColor_eq_resolvedCircleEquiv D hD s c₁At.circ
          ((pdCodeHalfEdgeEquiv D).symm h)
        have h2 := fullColor_eq_resolvedCircleEquiv D hD t c₂At.circ
          ((pdCodeHalfEdgeEquiv D).symm h)
        rw [Equiv.apply_symm_apply] at h1 h2
        exact h1.trans ((hhe _).trans h2.symm)
      · let j : Fin D.crossinglessComponentCount :=
          Fin.cast (toTangleDiagramOfPDCode_PD_closedCircles D hD) i
        have hj : Fin.cast (toTangleDiagramOfPDCode_PD_closedCircles D hD).symm j = i := by
          ext; rfl
        rw [← hj]
        exact (splitCirc_diag_eq_resolvedCircleEquiv D hD s c₁At.circ j).trans
          ((hdiag j).trans (splitCirc_diag_eq_resolvedCircleEquiv D hD t c₂At.circ j).symm)
  split_ifs with h1 h2 h2
  · rw [Finset.prod_eq_single a]
    · rw [hfSad_a]
      have hcomp_eq : ∀ {A B C : Cob1 R 2} (hBC : B = C) (g : A ⟶ B) (bc : Fin 4 → Color)
          (x₁ : A.smoothing.ColoringAt bc) (x₂ : C.smoothing.ColoringAt bc),
          Cob1.toSymMatrix (g ≫ eqToHom hBC) bc x₁ x₂ =
            Cob1.toSymMatrix g bc x₁ (hBC ▸ x₂) := by
        intro A B C hBC g bc x₁ x₂; subst hBC; simp
      rw [hcomp_eq, Cob1.toSymMatrix_saddle_apply]
      have hz0 : PD.fullColor SmS Fin.elim0 (PD.splitCirc SmS c₁At.circ).snd.snd (.inr (a, 0)) =
          c₂At.circ (eT (.inl ⟦D.crossing a 0⟧)) := by
        have h0 : (pdCodeHalfEdgeEquiv D) (D.crossing a 0) = .inr (a, 0) :=
          (Equiv.eq_symm_apply (pdCodeHalfEdgeEquiv D)).mp
            (pdCodeHalfEdgeEquiv_symm_inr D a 0).symm
        rw [← h0]
        exact (fullColor_eq_resolvedCircleEquiv D hD s c₁At.circ (D.crossing a 0)).trans
          (h2.left (D.crossing a 0))
      rw [hz0]
    · intro i _ hia
      rw [hfSad_ne i hia]
      have hId : ∀ {A B : Cob1 R 2} (hAB : A = B) (bc : Fin 4 → Color)
          (x₁ : A.smoothing.ColoringAt bc) (x₂ : B.smoothing.ColoringAt bc),
          (∀ r : Fin A.smoothing.circles, False) →
          Cob1.toSymMatrix (eqToHom hAB) bc x₁ x₂ = 1 := by
        intro A B hAB bc x₁ x₂ hemp; subst hAB
        have hx : x₁ = x₂ := by ext r; exact False.elim (hemp r)
        subst hx
        rw [eqToHom_refl]
        have := Cob1.toSymMatrix_id_hom A bc
        have hdiag := congrFun (congrFun this x₁) x₁
        simpa only [Matrix.one_apply_eq] using hdiag
      exact hId _ _ _ _ (fun r => Fin.elim0 r)
    · intro h; exact absurd (Finset.mem_univ _) h
  · exact absurd (hcond_iff.mp h1) h2
  · exact absurd (hcond_iff.mpr h2) h1
  · rfl

private theorem sls_saddle_fiber_card (D : PDCode n) {s t : Fin n → Bool} {a : Fin n}
    (hst : ∀ j, j ≠ a → s j = t j) (hs : #(D.circlesAt s a) = 2) (ht1 : #(D.circlesAt t a) = 1)
    (C' : D.ResolvedCircle t) :
    #{C : D.ResolvedCircle s | D.saddleResolvedCircleMap hst ht1 C = C'} =
      if C' = .inl ⟦D.crossing a 0⟧ then 2 else 1 := by
  by_cases hC' : C' = .inl ⟦D.crossing a 0⟧
  · subst hC'
    rw [ite_eq_left rfl, D.filter_saddleResolvedCircleMap_eq_crossing hst ht1,
      Finset.card_pair (fun h => (D.card_circlesAt_eq_two_iff s a).mp hs (Sum.inl.inj h))]
  · rw [ite_eq_right hC']
    rcases D.existsUnique_saddleResolvedCircleMap_eq hst ht1 C' hC' with ⟨C₀, hC₀, huniq⟩
    have hset : Finset.univ.filter
        (fun C : D.ResolvedCircle s => D.saddleResolvedCircleMap hst ht1 C = C') = {C₀} := by
      ext C; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨huniq C, fun h => h ▸ hC₀⟩
    rw [hset, Finset.card_singleton]

private theorem sls_saddle_merge_case (D : PDCode n) (hD : D.IsPlanar)
    {s t : Fin n → Bool} {a : Fin n}
    (hst : ∀ j, j ≠ a → s j = t j) (ha : s a ≠ t a) (hs : #(D.circlesAt s a) = 2)
    (fSad : ∀ i : Fin n, Cob1.crossingObj (R := R) (D.smoothingChoice s i) ⟶
      Cob1.crossingObj (R := R) (D.smoothingChoice t i))
    (hfSad_a : fSad a = Cob1.saddle (R := R) (D.smoothingChoice s a) ≫
      eqToHom (by rw [D.smoothingChoice_eq_not_smoothingChoice ha]))
    (hfSad_ne : ∀ i (hi : i ≠ a), fSad i =
      eqToHom (by rw [D.smoothingChoice_eq_smoothingChoice (hst i hi)]))
    (x : LeeAlgebra.CircleTensor R (D.ResolvedCircle s))
    (c₂ : Fin ((toTangleDiagramOfPDCode D hD).toPlanarDiagram.applyObj
      (fun i => Cob1.crossingObj (R := R) (D.smoothingChoice t i))).smoothing.circles → Color) :
    let PD := (toTangleDiagramOfPDCode D hD).toPlanarDiagram
    let Ss : Fin n → Cob1 R 2 := fun i => Cob1.crossingObj (D.smoothingChoice s i)
    let St : Fin n → Cob1 R 2 := fun i => Cob1.crossingObj (D.smoothingChoice t i)
    let xCob : Cob1.emptyObj (R := R) ⟶ PD.applyObj Ss :=
      (closedHomEquivColorFun R (PD.applyObj Ss)).symm
        (fun c => LeeAlgebra.circleEquivColorFun R (D.ResolvedCircle s) x
          (c ∘ resolvedCircleEquivGluedCircles D hD s))
    let ht1 : #(D.circlesAt t a) = 1 :=
      D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst ha hs
    closedHomEquivColorFun R (PD.applyObj St) (xCob ≫ PD.planarMap fSad) c₂ =
      LeeAlgebra.circleEquivColorFun R (D.ResolvedCircle s) x
        ((c₂ ∘ resolvedCircleEquivGluedCircles D hD t) ∘ D.saddleResolvedCircleMap hst ht1) := by
  intro PD Ss St xCob ht1
  let eS := resolvedCircleEquivGluedCircles D hD s
  let eT := resolvedCircleEquivGluedCircles D hD t
  let fM : D.ResolvedCircle s → D.ResolvedCircle t := D.saddleResolvedCircleMap hst ht1
  let c₀ : Cob1.emptySmoothing.ColoringAt Fin.elim0 := ⟨fun b => Fin.elim0 b, Fin.elim0⟩
  let c₂At : (PD.applyObj St).smoothing.ColoringAt Fin.elim0 := ⟨fun b => Fin.elim0 b, c₂⟩
  let c₁Target : (PD.applyObj Ss).smoothing.ColoringAt Fin.elim0 :=
    ⟨fun b => Fin.elim0 b, fun j => c₂ (eT (fM (eS.symm j)))⟩
  have hentry := congrFun (congrFun (Cob1.toSymMatrix_comp_hom xCob (PD.planarMap fSad) Fin.elim0)
    c₀) c₂At
  rw [Matrix.mul_apply] at hentry
  have hmatch_iff : ∀ c₁At : (PD.applyObj Ss).smoothing.ColoringAt Fin.elim0,
      ((∀ z : Fin (4 * n), c₁At.circ (eS (.inl ⟦z⟧)) = c₂At.circ (eT (.inl ⟦z⟧))) ∧
       (∀ i : Fin D.crossinglessComponentCount,
         c₁At.circ (eS (.inr i)) = c₂At.circ (eT (.inr i)))) ↔ c₁At = c₁Target := by
    intro c₁At
    constructor
    · rintro ⟨hhe, hdiag⟩
      ext j
      rw [← eS.apply_symm_apply j]
      rcases eS.symm j with C | i
      · induction C using Quotient.ind with
        | _ z =>
          rw [hhe z]
          dsimp only [c₁Target, c₂At, fM]
          rw [Equiv.symm_apply_apply, saddleResolvedCircleMap_inl, saddleCircleMap_mk]
      · rw [hdiag i]
        dsimp only [c₁Target, c₂At, fM]
        rw [Equiv.symm_apply_apply, saddleResolvedCircleMap_inr]
    · rintro rfl
      refine ⟨fun z => ?_, fun i => ?_⟩
      · dsimp only [c₁Target, c₂At, fM]
        rw [Equiv.symm_apply_apply, saddleResolvedCircleMap_inl, saddleCircleMap_mk]
      · dsimp only [c₁Target, c₂At, fM]
        rw [Equiv.symm_apply_apply, saddleResolvedCircleMap_inr]
  rw [Finset.sum_eq_single c₁Target] at hentry
  · rw [sls_toSymMatrix_planarSaddle R D hD hst ha fSad hfSad_a hfSad_ne c₁Target c₂At,
      ite_eq_left ((hmatch_iff c₁Target).mpr rfl),
      closedHom_toSymMatrix, closedHom_toSymMatrix] at hentry
    let κ₀ : Color := c₂ (eT (.inl ⟦D.crossing a 0⟧))
    have hcnt_diff : ∀ κ : Color,
        ((PD.applyObj Ss).smoothing.circCount c₁Target.circ κ : ℤ) =
        ((PD.applyObj St).smoothing.circCount c₂At.circ κ : ℤ) +
          if κ = κ₀ then 1 else 0 := fun κ => by
      rw [sls_circCount_bij eS c₁Target.circ κ, sls_circCount_bij eT c₂At.circ κ]
      have hfun : ∀ C : D.ResolvedCircle s, c₁Target.circ (eS C) = c₂ (eT (fM C)) :=
        fun C => by dsimp only [c₁Target]; rw [Equiv.symm_apply_apply]
      simp_rw [hfun]
      exact card_pullback_two_to_one fM (.inl ⟦D.crossing a 0⟧)
        (sls_saddle_fiber_card D hst hs ht1) (fun C' => c₂ (eT C')) κ
    have hxCob_eval :
        closedHomEquivColorFun R (PD.applyObj Ss) xCob c₁Target.circ =
          LeeAlgebra.circleEquivColorFun R (D.ResolvedCircle s) x ((c₂ ∘ eT) ∘ fM) := by
      dsimp only [xCob]
      rw [LinearEquiv.apply_symm_apply]
      exact congrArg (LeeAlgebra.circleEquivColorFun R (D.ResolvedCircle s) x)
        (funext fun C => by
          dsimp only [c₁Target, Function.comp_apply, eS]
          rw [Equiv.symm_apply_apply])
    rw [hxCob_eval] at hentry
    exact sls_alpha_merge_cancel R (hcnt_diff .red) (hcnt_diff .green) hentry
  · intro c₁At _ hne
    rw [sls_toSymMatrix_planarSaddle R D hD hst ha fSad hfSad_a hfSad_ne c₁At c₂At,
      ite_eq_right (mt (hmatch_iff c₁At).mp hne), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [CommRing R] [Invertible (2 : R)] in
private theorem sls_saddle_split_match_iff (D : PDCode n) (hD : D.IsPlanar)
    {s t : Fin n → Bool} {a : Fin n}
    (hts : ∀ j, j ≠ a → t j = s j) (hs1 : #(D.circlesAt s a) = 1)
    (c₂ : Fin ((toTangleDiagramOfPDCode D hD).toPlanarDiagram.applyObj
      (fun i => Cob1.crossingObj (R := R) (D.smoothingChoice t i))).smoothing.circles → Color)
    (hagree : c₂ (resolvedCircleEquivGluedCircles D hD t (.inl ⟦D.crossing a 0⟧)) =
      c₂ (resolvedCircleEquivGluedCircles D hD t (.inl ⟦D.crossing a 2⟧)))
    (c₁At : ((toTangleDiagramOfPDCode D hD).toPlanarDiagram.applyObj
      (fun i => Cob1.crossingObj (R := R) (D.smoothingChoice s i))).smoothing.ColoringAt
        Fin.elim0) :
    let eS := resolvedCircleEquivGluedCircles D hD s
    let eT := resolvedCircleEquivGluedCircles D hD t
    let hsurj : Function.Surjective (D.saddleResolvedCircleMap hts hs1) :=
      D.saddleResolvedCircleMap_surjective hts hs1
    let c₁Target : ((toTangleDiagramOfPDCode D hD).toPlanarDiagram.applyObj
      (fun i => Cob1.crossingObj (R := R) (D.smoothingChoice s i))).smoothing.ColoringAt
        Fin.elim0 :=
      ⟨fun b => Fin.elim0 b, fun j => c₂ (eT (Function.surjInv hsurj (eS.symm j)))⟩
    ((∀ z : Fin (4 * n), c₁At.circ (eS (.inl ⟦z⟧)) = c₂ (eT (.inl ⟦z⟧))) ∧
     (∀ i : Fin D.crossinglessComponentCount,
       c₁At.circ (eS (.inr i)) = c₂ (eT (.inr i)))) ↔ c₁At = c₁Target := by
  intro eS eT hsurj c₁Target
  let fS : D.ResolvedCircle t → D.ResolvedCircle s := D.saddleResolvedCircleMap hts hs1
  have hconst_fS : ∀ C : D.ResolvedCircle t,
      c₂ (eT (Function.surjInv hsurj (fS C))) = c₂ (eT C) := fun C => by
    have hfeq : fS (Function.surjInv hsurj (fS C)) = fS C := Function.surjInv_eq hsurj (fS C)
    rcases (D.saddleResolvedCircleMap_eq_iff hts hs1 _ C).mp hfeq with h | ⟨h1 | h1, h2 | h2⟩
    · rw [h]
    · rw [h1, h2]
    · rw [h1, h2, hagree]
    · rw [h1, h2, hagree]
    · rw [h1, h2]
  constructor
  · rintro ⟨hhe, hdiag⟩
    ext j
    rw [← eS.apply_symm_apply j]
    rcases eS.symm j with C | i
    · induction C using Quotient.ind with
      | _ z =>
        rw [hhe z]; dsimp only [c₁Target]; rw [eS.symm_apply_apply]
        have hfz : fS (.inl ⟦z⟧) = .inl ⟦z⟧ := by
          simp [fS, saddleResolvedCircleMap_inl, saddleCircleMap_mk]
        rw [← hfz, hconst_fS]
    · rw [hdiag i]; dsimp only [c₁Target]; rw [eS.symm_apply_apply]
      have hfi : fS (.inr i) = .inr i := by simp [fS, saddleResolvedCircleMap_inr]
      rw [← hfi, hconst_fS]
  · rintro rfl
    refine ⟨fun z => ?_, fun i => ?_⟩
    · dsimp only [c₁Target]; rw [eS.symm_apply_apply]
      have hfz : fS (.inl ⟦z⟧) = .inl ⟦z⟧ := by
        simp [fS, saddleResolvedCircleMap_inl, saddleCircleMap_mk]
      rw [← hfz, hconst_fS]
    · dsimp only [c₁Target]; rw [eS.symm_apply_apply]
      have hfi : fS (.inr i) = .inr i := by simp [fS, saddleResolvedCircleMap_inr]
      rw [← hfi, hconst_fS]

private theorem sls_saddle_split_agree_case (D : PDCode n) (hD : D.IsPlanar)
    {s t : Fin n → Bool} {a : Fin n}
    (hst : ∀ j, j ≠ a → s j = t j) (ha : s a ≠ t a) (ht : #(D.circlesAt t a) = 2)
    (fSad : ∀ i : Fin n, Cob1.crossingObj (R := R) (D.smoothingChoice s i) ⟶
      Cob1.crossingObj (R := R) (D.smoothingChoice t i))
    (hfSad_a : fSad a = Cob1.saddle (R := R) (D.smoothingChoice s a) ≫
      eqToHom (by rw [D.smoothingChoice_eq_not_smoothingChoice ha]))
    (hfSad_ne : ∀ i (hi : i ≠ a), fSad i =
      eqToHom (by rw [D.smoothingChoice_eq_smoothingChoice (hst i hi)]))
    (x : LeeAlgebra.CircleTensor R (D.ResolvedCircle s))
    (c₂ : Fin ((toTangleDiagramOfPDCode D hD).toPlanarDiagram.applyObj
      (fun i => Cob1.crossingObj (R := R) (D.smoothingChoice t i))).smoothing.circles → Color)
    (hagree : c₂ (resolvedCircleEquivGluedCircles D hD t (.inl ⟦D.crossing a 0⟧)) =
      c₂ (resolvedCircleEquivGluedCircles D hD t (.inl ⟦D.crossing a 2⟧))) :
    let PD := (toTangleDiagramOfPDCode D hD).toPlanarDiagram
    let Ss : Fin n → Cob1 R 2 := fun i => Cob1.crossingObj (D.smoothingChoice s i)
    let St : Fin n → Cob1 R 2 := fun i => Cob1.crossingObj (D.smoothingChoice t i)
    let xCob : Cob1.emptyObj (R := R) ⟶ PD.applyObj Ss :=
      (closedHomEquivColorFun R (PD.applyObj Ss)).symm
        (fun c => LeeAlgebra.circleEquivColorFun R (D.ResolvedCircle s) x
          (c ∘ resolvedCircleEquivGluedCircles D hD s))
    let hts : ∀ j, j ≠ a → t j = s j := fun j hj => (hst j hj).symm
    let hs1 : #(D.circlesAt s a) = 1 :=
      D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hts ha.symm ht
    let hsurj : Function.Surjective (D.saddleResolvedCircleMap hts hs1) :=
      D.saddleResolvedCircleMap_surjective hts hs1
    closedHomEquivColorFun R (PD.applyObj St) (xCob ≫ PD.planarMap fSad) c₂ =
      (c₂ (resolvedCircleEquivGluedCircles D hD t (.inl ⟦D.crossing a 0⟧))).lambda *
        LeeAlgebra.circleEquivColorFun R (D.ResolvedCircle s) x
          ((c₂ ∘ resolvedCircleEquivGluedCircles D hD t) ∘ Function.surjInv hsurj) := by
  intro PD Ss St xCob hts hs1 hsurj
  let eS := resolvedCircleEquivGluedCircles D hD s
  let eT := resolvedCircleEquivGluedCircles D hD t
  let fS : D.ResolvedCircle t → D.ResolvedCircle s := D.saddleResolvedCircleMap hts hs1
  let c₀ : Cob1.emptySmoothing.ColoringAt Fin.elim0 := ⟨fun b => Fin.elim0 b, Fin.elim0⟩
  let c₂At : (PD.applyObj St).smoothing.ColoringAt Fin.elim0 := ⟨fun b => Fin.elim0 b, c₂⟩
  let c₁Target : (PD.applyObj Ss).smoothing.ColoringAt Fin.elim0 :=
    ⟨fun b => Fin.elim0 b, fun j => c₂ (eT (Function.surjInv hsurj (eS.symm j)))⟩
  have hentry := congrFun (congrFun (Cob1.toSymMatrix_comp_hom xCob (PD.planarMap fSad) Fin.elim0)
    c₀) c₂At
  rw [Matrix.mul_apply] at hentry
  have hconst_fS : ∀ C : D.ResolvedCircle t,
      c₂ (eT (Function.surjInv hsurj (fS C))) = c₂ (eT C) := fun C => by
    have hfeq : fS (Function.surjInv hsurj (fS C)) = fS C := Function.surjInv_eq hsurj (fS C)
    rcases (D.saddleResolvedCircleMap_eq_iff hts hs1 _ C).mp hfeq with h | ⟨h1 | h1, h2 | h2⟩
    · rw [h]
    · rw [h1, h2]
    · rw [h1, h2, hagree]
    · rw [h1, h2, hagree]
    · rw [h1, h2]
  have hmatch_iff := sls_saddle_split_match_iff R D hD hts hs1 c₂ hagree
  rw [Finset.sum_eq_single c₁Target] at hentry
  · rw [sls_toSymMatrix_planarSaddle R D hD hst ha fSad hfSad_a hfSad_ne c₁Target c₂At,
      ite_eq_left ((hmatch_iff c₁Target).mpr rfl),
      closedHom_toSymMatrix, closedHom_toSymMatrix] at hentry
    let κ₀ : Color := c₂ (eT (.inl ⟦D.crossing a 0⟧))
    have hc0_eq : c₂ (eT (Function.surjInv hsurj (.inl ⟦D.crossing a 0⟧))) = κ₀ := by
      have hfz : fS (.inl ⟦D.crossing a 0⟧) = .inl ⟦D.crossing a 0⟧ := by
        simp [fS, saddleResolvedCircleMap_inl, saddleCircleMap_mk]
      rw [← hfz, hconst_fS]
    have hcnt_diff : ∀ κ : Color,
        ((PD.applyObj St).smoothing.circCount c₂At.circ κ : ℤ) =
        ((PD.applyObj Ss).smoothing.circCount c₁Target.circ κ : ℤ) +
          if κ = κ₀ then 1 else 0 := fun κ => by
      rw [sls_circCount_bij eT c₂At.circ κ, sls_circCount_bij eS c₁Target.circ κ]
      have hfunS : ∀ C : D.ResolvedCircle s,
          c₁Target.circ (eS C) = c₂ (eT (Function.surjInv hsurj C)) :=
        fun C => by dsimp only [c₁Target]; rw [Equiv.symm_apply_apply]
      have hfunT : ∀ C : D.ResolvedCircle t,
          c₂At.circ (eT C) = c₂ (eT (Function.surjInv hsurj (fS C))) :=
        fun C => (hconst_fS C).symm
      simp_rw [hfunS, hfunT]
      rw [← hc0_eq]
      exact card_pullback_two_to_one fS (.inl ⟦D.crossing a 0⟧)
        (sls_saddle_fiber_card D hts ht hs1)
        (fun C => c₂ (eT (Function.surjInv hsurj C))) κ
    have hxCob_eval :
        closedHomEquivColorFun R (PD.applyObj Ss) xCob c₁Target.circ =
          LeeAlgebra.circleEquivColorFun R (D.ResolvedCircle s) x
            ((c₂ ∘ eT) ∘ Function.surjInv hsurj) := by
      dsimp only [xCob]
      rw [LinearEquiv.apply_symm_apply]
      exact congrArg (LeeAlgebra.circleEquivColorFun R (D.ResolvedCircle s) x)
        (funext fun C => by
          dsimp only [c₁Target, Function.comp_apply, eS]
          rw [Equiv.symm_apply_apply])
    rw [hxCob_eval] at hentry
    exact sls_alpha_split_cancel R (hcnt_diff .red) (hcnt_diff .green) hentry
  · intro c₁At _ hne
    rw [sls_toSymMatrix_planarSaddle R D hD hst ha fSad hfSad_a hfSad_ne c₁At c₂At,
      ite_eq_right (mt (hmatch_iff c₁At).mp hne), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Under `closedHomEquivColorFun` and `resolvedCircleEquivGluedCircles`, composing with a single
planar saddle at crossing `a` in `Cob1 R 0` matches `leeResolutionEdgeMap` in `{r, g}` coordinates
with zero rescaling. -/
theorem cob1_planarSaddle_action (D : PDCode n) (hD : D.IsPlanar)
    {s t : Fin n → Bool} {a : Fin n}
    (hst : ∀ j, j ≠ a → s j = t j) (ha : s a ≠ t a)
    (x : LeeAlgebra.CircleTensor R (D.ResolvedCircle s)) :
    let T := toTangleDiagramOfPDCode D hD
    let PD := T.toPlanarDiagram
    let Ss : Fin n → Cob1 R 2 := fun i => Cob1.crossingObj (D.smoothingChoice s i)
    let St : Fin n → Cob1 R 2 := fun i => Cob1.crossingObj (D.smoothingChoice t i)
    let fSad : ∀ i : Fin n, Ss i ⟶ St i := fun i =>
      if hi : i = a then
        by
          subst hi
          have hnot : D.smoothingChoice t i = !D.smoothingChoice s i :=
            D.smoothingChoice_eq_not_smoothingChoice ha
          exact Cob1.saddle (R := R) (D.smoothingChoice s i) ≫ eqToHom (by simp [St, hnot])
      else
        eqToHom (by simp [Ss, St, D.smoothingChoice_eq_smoothingChoice (hst i hi)])
    let xCob : Cob1.emptyObj (R := R) ⟶ PD.applyObj Ss :=
      (closedHomEquivColorFun R (PD.applyObj Ss)).symm
        (fun c => LeeAlgebra.circleEquivColorFun R (D.ResolvedCircle s) x
          (c ∘ resolvedCircleEquivGluedCircles D hD s))
    ∀ c₂ : Fin (PD.applyObj St).smoothing.circles → Color,
      closedHomEquivColorFun R (PD.applyObj St) (xCob ≫ PD.planarMap fSad) c₂ =
        LeeAlgebra.circleEquivColorFun R (D.ResolvedCircle t)
          (leeResolutionEdgeMap D hst ha R
            (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst ha) x)
          (c₂ ∘ resolvedCircleEquivGluedCircles D hD t) := by
  intro T PD Ss St fSad xCob c₂
  have hfSad_a : fSad a = Cob1.saddle (R := R) (D.smoothingChoice s a) ≫
      eqToHom (by simp [St, D.smoothingChoice_eq_not_smoothingChoice ha]) := by
    dsimp only [fSad]; rw [dite_eq_left rfl]
  have hfSad_ne : ∀ i (hi : i ≠ a), fSad i =
      eqToHom (by simp [Ss, St, D.smoothingChoice_eq_smoothingChoice (hst i hi)]) := fun i hi => by
    dsimp only [fSad]; rw [dite_eq_right hi]
  have hsad := hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst ha
  by_cases hs : #(D.circlesAt s a) = 2
  · rw [leeResolutionEdgeMap_eq_merge D hst ha R hsad hs, AlgHom.toLinearMap_apply,
      leeResolutionMergeMap_def, LeeAlgebra.circleEquivColorFun_fiberwiseMul]
    exact sls_saddle_merge_case R D hD hst ha hs fSad hfSad_a hfSad_ne x c₂
  · have ht : #(D.circlesAt t a) = 2 := hsad.resolve_left hs
    rw [leeResolutionEdgeMap_eq_split D hst ha R hsad ht, leeResolutionSplitMap_def]
    have hts : ∀ j, j ≠ a → t j = s j := fun j hj => (hst j hj).symm
    have hs1 : #(D.circlesAt s a) = 1 :=
      D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hts ha.symm ht
    let fS : D.ResolvedCircle t → D.ResolvedCircle s := D.saddleResolvedCircleMap hts hs1
    have hsurj : Function.Surjective fS := D.saddleResolvedCircleMap_surjective hts hs1
    have hab : (.inl (⟦D.crossing a 0⟧ : D.CrossingCircle t) : D.ResolvedCircle t) ≠
        .inl ⟦D.crossing a 2⟧ := fun h =>
      (D.card_circlesAt_eq_two_iff t a).mp ht (Sum.inl.inj h)
    have hfab : fS (.inl ⟦D.crossing a 0⟧) = fS (.inl ⟦D.crossing a 2⟧) := by
      simp only [fS, saddleResolvedCircleMap_inl, saddleCircleMap_mk, Sum.inl.injEq]
      exact (D.card_circlesAt_eq_one_iff s a).mp hs1
    rw [LeeAlgebra.circleEquivColorFun_fiberwiseSplit_of_single_pair hsurj hab hfab
      (fun x₁ x₂ h => (D.saddleResolvedCircleMap_eq_iff hts hs1 x₁ x₂).mp h)]
    dsimp only [Function.comp_apply]
    by_cases hagree : c₂ (resolvedCircleEquivGluedCircles D hD t (.inl ⟦D.crossing a 0⟧)) =
        c₂ (resolvedCircleEquivGluedCircles D hD t (.inl ⟦D.crossing a 2⟧))
    · rw [ite_eq_left hagree]
      exact sls_saddle_split_agree_case R D hD hst ha ht fSad hfSad_a hfSad_ne x c₂ hagree
    · rw [ite_eq_right hagree]
      let c₀ : Cob1.emptySmoothing.ColoringAt Fin.elim0 := ⟨fun b => Fin.elim0 b, Fin.elim0⟩
      let c₂At : (PD.applyObj St).smoothing.ColoringAt Fin.elim0 := ⟨fun b => Fin.elim0 b, c₂⟩
      have hentry := congrFun (congrFun
        (Cob1.toSymMatrix_comp_hom xCob (PD.planarMap fSad) Fin.elim0) c₀) c₂At
      rw [Matrix.mul_apply] at hentry
      have hzero : ∀ c₁At : (PD.applyObj Ss).smoothing.ColoringAt Fin.elim0,
          Cob1.toSymMatrix (PD.planarMap fSad) Fin.elim0 c₁At c₂At = 0 := fun c₁At => by
        rw [sls_toSymMatrix_planarSaddle R D hD hst ha fSad hfSad_a hfSad_ne c₁At c₂At]
        refine ite_eq_right ?_
        rintro ⟨hhe, _⟩
        apply hagree
        have h0 := hhe (D.crossing a 0)
        have h2 := hhe (D.crossing a 2)
        have hsame : (⟦D.crossing a 0⟧ : D.CrossingCircle s) = ⟦D.crossing a 2⟧ :=
          (D.card_circlesAt_eq_one_iff s a).mp hs1
        rw [hsame] at h0
        exact h0.symm.trans h2
      simp_rw [hzero, mul_zero, Finset.sum_const_zero] at hentry
      rw [closedHom_toSymMatrix] at hentry
      apply sls_quadExt_cancel_alpha R
        (-((PD.applyObj St).smoothing.circCount c₂At.circ .red : ℤ))
        (-((PD.applyObj St).smoothing.circCount c₂At.circ .green : ℤ))
      rw [hentry, map_zero, zero_mul, zero_mul]

end Cob1SaddleAction

end Papers.arxiv_math_0606542
