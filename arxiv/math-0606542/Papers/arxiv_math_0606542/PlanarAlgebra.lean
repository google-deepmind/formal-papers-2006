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

public import Papers.arxiv_math_0606542.LeePlanarAlgebra
public import Papers.arxiv_math_0606542.PlanarParity

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Planar Algebra Structure on `Cob1` and the `LeePlanarAlgebra` Instance

This module constructs horizontal (planar algebra) morphism composition `PlanarDiagram.planarMap`
in `Cob1`, proves functoriality, multilinearity, and dot-sliding along glued strands and closed
circles (`planarMap_dotBoundary`, `planarMap_dotCircle`), and packages `Cob1 R` as a verified
non-vacuous instance `cob1LeePlanarAlgebra R : LeePlanarAlgebra R`.
-/

public section

namespace Papers.arxiv_math_0606542

open CategoryTheory CategoryTheory.Idempotents Equiv Equiv.Perm

namespace PlanarDiagram

variable {k n : ℕ} (D : PlanarDiagram k n)

/-! ### Horizontal Morphism Composition `planarMap` in `Cob1` -/

section PlanarMap

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

private theorem pa_compat_of_fullColor_eq {Sm Sm' : Fin n → BoundarySmoothing 2}
    {bc₀ : Fin (2 * k) → Color} {cn : D.NewCircle Sm → Color} {cn' : D.NewCircle Sm' → Color}
    (heq : D.fullColor Sm bc₀ cn = D.fullColor Sm' bc₀ cn') (i : Fin n) :
    (Sm' i).CompatBoundary (fun s => D.fullColor Sm bc₀ cn (.inr (i, s))) := by
  intro s
  dsimp only
  rw [heq]
  simpa [tildeMatch_inr] using D.fullColor_tildeMatch Sm' bc₀ cn' (.inr (i, s))

/-- Horizontal (planar algebra) composition of morphisms in `Cob1`: given `n` morphisms
`f i : S i ⟶ S' i` in `Cob1 R 2`, produce `D.planarMap f : D.applyObj S ⟶ D.applyObj S'` in
`Cob1 R k`. -/
noncomputable def planarMap {S S' : Fin n → Cob1 R 2}
    (f : ∀ i : Fin n, S i ⟶ S' i) : D.applyObj S ⟶ D.applyObj S' := by
  classical
  exact
    ⟨fun p =>
      let Sm := fun i => (S i).smoothing
      let Sm' := fun i => (S' i).smoothing
      if h : D.fullColor Sm p.bd (D.splitCirc Sm p.circ₁).snd.snd =
              D.fullColor Sm' p.bd (D.splitCirc Sm' p.circ₂).snd.snd ∧
            (D.splitCirc Sm p.circ₁).snd.fst = (D.splitCirc Sm' p.circ₂).snd.fst then
        (∏ i : Fin n, (f i).coeff
          ⟨fun s => D.fullColor Sm p.bd (D.splitCirc Sm p.circ₁).snd.snd (.inr (i, s)),
           D.fullColor_compat_inner Sm p.bd _ i,
           D.pa_compat_of_fullColor_eq h.left i,
           (D.splitCirc Sm p.circ₁).fst i,
           (D.splitCirc Sm' p.circ₂).fst i⟩) *
        ((Color.red.lambdaUnit (R := R) ^
          D.planarHalfExp Sm Sm' p.bd p.hbd₁ p.hbd₂ p.circ₁ p.circ₂ h.left .red : Rˣ) : R) *
        ((Color.green.lambdaUnit (R := R) ^
          D.planarHalfExp Sm Sm' p.bd p.hbd₁ p.hbd₂ p.circ₁ p.circ₂ h.left .green : Rˣ) : R)
      else 0⟩

/-- In the faithful symmetric matrix representation `toSymMatrix`, `D.planarMap f` acts as the
exact pointwise product of the input matrices `toSymMatrix (f i)` whenever the glued colourings
and diagram-circle colourings match, and `0` otherwise. -/
theorem toSymMatrix_planarMap {S S' : Fin n → Cob1 R 2}
    (f : ∀ i : Fin n, S i ⟶ S' i) (bc₀ : Fin (2 * k) → Color)
    (c₁ : (D.applyObj S).smoothing.ColoringAt bc₀)
    (c₂ : (D.applyObj S').smoothing.ColoringAt bc₀) :
    Cob1.toSymMatrix (D.planarMap f) bc₀ c₁ c₂ =
      if h : D.fullColor (fun i => (S i).smoothing) bc₀
                (D.splitCirc (fun i => (S i).smoothing) c₁.circ).snd.snd =
              D.fullColor (fun i => (S' i).smoothing) bc₀
                (D.splitCirc (fun i => (S' i).smoothing) c₂.circ).snd.snd ∧
            (D.splitCirc (fun i => (S i).smoothing) c₁.circ).snd.fst =
              (D.splitCirc (fun i => (S' i).smoothing) c₂.circ).snd.fst then
        ∏ i : Fin n, Cob1.toSymMatrix (f i)
          (fun s => D.fullColor (fun j => (S j).smoothing) bc₀
            (D.splitCirc (fun j => (S j).smoothing) c₁.circ).snd.snd (.inr (i, s)))
          ⟨D.fullColor_compat_inner (fun j => (S j).smoothing) bc₀ _ i,
            (D.splitCirc (fun j => (S j).smoothing) c₁.circ).fst i⟩
          ⟨by
            intro s
            dsimp only
            rw [h.left]
            simpa [tildeMatch_inr] using
              D.fullColor_tildeMatch (fun j => (S' j).smoothing) bc₀ _ (.inr (i, s)),
           (D.splitCirc (fun j => (S' j).smoothing) c₂.circ).fst i⟩
      else 0 := by
  classical
  rw [Cob1.toSymMatrix_apply]
  dsimp only [planarMap]
  let Sm := fun i => (S i).smoothing
  let Sm' := fun i => (S' i).smoothing
  -- abbreviate input smoothing families with local bindings Sm and Sm'
  change (QuadExt.ofBaseHom (if h : D.fullColor Sm bc₀ (D.splitCirc Sm c₁.circ).snd.snd =
              D.fullColor Sm' bc₀ (D.splitCirc Sm' c₂.circ).snd.snd ∧
            (D.splitCirc Sm c₁.circ).snd.fst = (D.splitCirc Sm' c₂.circ).snd.fst then _ else 0)) *
        _ * _ =
      if h : D.fullColor Sm bc₀ (D.splitCirc Sm c₁.circ).snd.snd =
              D.fullColor Sm' bc₀ (D.splitCirc Sm' c₂.circ).snd.snd ∧
            (D.splitCirc Sm c₁.circ).snd.fst = (D.splitCirc Sm' c₂.circ).snd.fst then _ else 0
  by_cases h : D.fullColor Sm bc₀ (D.splitCirc Sm c₁.circ).snd.snd =
          D.fullColor Sm' bc₀ (D.splitCirc Sm' c₂.circ).snd.snd ∧
        (D.splitCirc Sm c₁.circ).snd.fst = (D.splitCirc Sm' c₂.circ).snd.fst
  · rw [dite_eq_left h, dite_eq_left h]
    simp only [map_mul, map_prod, Cob1.toSymMatrix_apply]
    rw [← QuadExt.alphaUnit_zpow_two_mul, ← QuadExt.alphaUnit_zpow_two_mul,
      D.two_mul_planarHalfExp Sm Sm' bc₀ c₁.hbd c₂.hbd c₁.circ c₂.circ h.left h.right .red,
      D.two_mul_planarHalfExp Sm Sm' bc₀ c₁.hbd c₂.hbd c₁.circ c₂.circ h.left h.right .green]
    have hprod_mul : ∀ (A B C : Fin n → QuadExt R),
        (∏ i, A i * B i * C i) = (∏ i, A i) * (∏ i, B i) * (∏ i, C i) := by
      intro A B C
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    rw [hprod_mul]
    have hα : ∀ κ : Color,
        ((QuadExt.alphaUnit (R := R) κ ^
            ((∑ i : Fin n, symExp (Sm i) (Sm' i)
                (fun s => D.fullColor Sm bc₀ (D.splitCirc Sm c₁.circ).snd.snd (.inr (i, s)))
                (D.fullColor_compat_inner Sm bc₀ _ i)
                (D.pa_compat_of_fullColor_eq h.left i)
                ((D.splitCirc Sm c₁.circ).fst i) ((D.splitCirc Sm' c₂.circ).fst i) κ) -
              symExp (D.applySmoothing Sm) (D.applySmoothing Sm') bc₀ c₁.hbd c₂.hbd
                c₁.circ c₂.circ κ) : (QuadExt R)ˣ) : QuadExt R) *
        ((QuadExt.alphaUnit (R := R) κ ^
            symExp (D.applySmoothing Sm) (D.applySmoothing Sm') bc₀ c₁.hbd c₂.hbd
              c₁.circ c₂.circ κ : (QuadExt R)ˣ) : QuadExt R) =
        ∏ i : Fin n, ((QuadExt.alphaUnit (R := R) κ ^
            symExp (Sm i) (Sm' i)
              (fun s => D.fullColor Sm bc₀ (D.splitCirc Sm c₁.circ).snd.snd (.inr (i, s)))
              (D.fullColor_compat_inner Sm bc₀ _ i)
              (D.pa_compat_of_fullColor_eq h.left i)
              ((D.splitCirc Sm c₁.circ).fst i) ((D.splitCirc Sm' c₂.circ).fst i) κ :
              (QuadExt R)ˣ) : QuadExt R) := by
      intro κ
      rw [← Units.val_mul, ← zpow_add, sub_add_cancel]
      have hzpow_sum : ∀ (u : (QuadExt R)ˣ) (g : Fin n → ℤ) (s : Finset (Fin n)),
          ((u ^ (∑ i ∈ s, g i) : (QuadExt R)ˣ) : QuadExt R) =
            ∏ i ∈ s, ((u ^ g i : (QuadExt R)ˣ) : QuadExt R) := by
        intro u g s
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, zpow_add, Units.val_mul, Finset.prod_insert ha, ih]
      exact hzpow_sum _ _ Finset.univ
    have hr := hα .red
    have hg := hα .green
    rw [← hr, ← hg]
    ring
  · rw [dite_eq_right h, dite_eq_right h]
    simp only [map_zero, zero_mul]

/-- Functoriality (identities): `D.planarMap (fun i => 𝟙 (S i)) = 𝟙 (D.applyObj S)`. -/
theorem planarMap_id (S : Fin n → Cob1 R 2) :
    D.planarMap (fun i => 𝟙 (S i)) = 𝟙 (D.applyObj S) := by
  apply Cob1.toSymMatrix_injective
  funext bc₀ c₁ c₂
  rw [D.toSymMatrix_planarMap, Cob1.toSymMatrix_id_hom, Matrix.one_apply]
  let Sm := fun i => (S i).smoothing
  split_ifs with h heq heq
  · subst heq
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Cob1.toSymMatrix_id_hom, Matrix.one_apply]
    simp
  · have hnew : (D.splitCirc Sm c₁.circ).snd.snd = (D.splitCirc Sm c₂.circ).snd.snd := by
      funext c
      obtain ⟨x, hx⟩ := Quotient.exists_rep c.val
      rw [← D.fullColor_newCircle Sm bc₀ (D.splitCirc Sm c₁.circ).snd.snd x c hx, h.left,
        D.fullColor_newCircle Sm bc₀ (D.splitCirc Sm c₂.circ).snd.snd x c hx]
    have hne_in : (D.splitCirc Sm c₁.circ).fst ≠ (D.splitCirc Sm c₂.circ).fst := by
      intro hin
      apply heq
      apply BoundarySmoothing.ColoringAt.ext
      rw [← D.joinCirc_splitCirc Sm c₁.circ, ← D.joinCirc_splitCirc Sm c₂.circ, hin, h.right, hnew]
    obtain ⟨i, hi⟩ :
        ∃ i : Fin n, (D.splitCirc Sm c₁.circ).fst i ≠ (D.splitCirc Sm c₂.circ).fst i := by
      by_contra hall
      push Not at hall
      exact hne_in (funext hall)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [Cob1.toSymMatrix_id_hom, Matrix.one_apply]
    have hne_sub : (⟨D.fullColor_compat_inner Sm bc₀ (D.splitCirc Sm c₁.circ).snd.snd i,
            (D.splitCirc Sm c₁.circ).fst i⟩ :
          (Sm i).ColoringAt
            (fun s => D.fullColor Sm bc₀ (D.splitCirc Sm c₁.circ).snd.snd (.inr (i, s)))) ≠
        ⟨D.fullColor_compat_inner Sm bc₀ (D.splitCirc Sm c₁.circ).snd.snd i,
            (D.splitCirc Sm c₂.circ).fst i⟩ := by
      intro hsub
      exact hi (congrArg BoundarySmoothing.ColoringAt.circ hsub)
    dsimp only [Sm] at hne_sub
    simp only [hne_sub, ↓reduceIte]
  · subst heq
    exact absurd ⟨rfl, rfl⟩ h
  · rfl

private theorem pa_applySmoothing_compatBoundary {Sm₁ Sm₂ : Fin n → BoundarySmoothing 2}
    {bc₀ : Fin (2 * k) → Color} {cn₁ : D.NewCircle Sm₁ → Color}
    (hbd₁ : (D.applySmoothing Sm₁).CompatBoundary bc₀)
    (hcompat2 : ∀ i : Fin n,
      (Sm₂ i).CompatBoundary (fun s => D.fullColor Sm₁ bc₀ cn₁ (.inr (i, s)))) :
    (D.applySmoothing Sm₂).CompatBoundary bc₀ := by
  let col₁ := D.fullColor Sm₁ bc₀ cn₁
  have hw1 : ∀ h : HalfEdge k n, col₁ (D.wiring h) = col₁ h := D.fullColor_wiring Sm₁ bc₀ _
  intro b
  rw [applySmoothing_matching]
  have hstep_col : ∀ h : HalfEdge k n, col₁ (D.stepPerm Sm₂ h) = col₁ h := by
    intro h
    rw [stepPerm_apply]
    cases hw : D.wiring h with
    | inl b' => rw [innerMatch_inl, ← hw, hw1]
    | inr p =>
      rcases p with ⟨i, s⟩
      rw [innerMatch_inr]
      exact (hcompat2 i s).trans (by dsimp only; rw [← hw]; exact hw1 h)
  have hpow_col : ∀ m : ℕ, col₁ ((D.stepPerm Sm₂ ^ m) (.inl b)) = col₁ (.inl b) := by
    intro m
    induction m with
    | zero => rfl
    | succ j ih => rw [pow_succ', Perm.mul_apply, hstep_col, ih]
  have h1 := hpow_col (D.exitTime Sm₂ b)
  rw [D.stepPerm_exitTime_eq] at h1
  have hinl₁ : col₁ (.inl (D.outerPartner Sm₂ b)) = bc₀ (D.outerPartner Sm₂ b) :=
    D.fullColor_inl Sm₁ hbd₁ _ _
  have hinl₂ : col₁ (.inl b) = bc₀ b := D.fullColor_inl Sm₁ hbd₁ _ _
  rw [hinl₁, hinl₂] at h1
  exact h1

private theorem pa_exists_mid_newCircle {Sm₁ Sm₂ : Fin n → BoundarySmoothing 2}
    {bc₀ : Fin (2 * k) → Color} {cn₁ : D.NewCircle Sm₁ → Color}
    (hbd₁ : (D.applySmoothing Sm₁).CompatBoundary bc₀)
    (hbd2 : (D.applySmoothing Sm₂).CompatBoundary bc₀)
    (hcompat2 : ∀ i : Fin n,
      (Sm₂ i).CompatBoundary (fun s => D.fullColor Sm₁ bc₀ cn₁ (.inr (i, s)))) :
    ∃ c₂_new : D.NewCircle Sm₂ → Color,
      D.fullColor Sm₂ bc₀ c₂_new = D.fullColor Sm₁ bc₀ cn₁ ∧
      ∀ cn : D.NewCircle Sm₂ → Color,
        D.fullColor Sm₂ bc₀ cn = D.fullColor Sm₁ bc₀ cn₁ → cn = c₂_new := by
  let col₁ := D.fullColor Sm₁ bc₀ cn₁
  have hw1 : ∀ h : HalfEdge k n, col₁ (D.wiring h) = col₁ h := D.fullColor_wiring Sm₁ bc₀ _
  have hm2 : ∀ h : HalfEdge k n, col₁ (D.tildeMatch Sm₂ h) = col₁ h := by
    intro h
    rcases h with b | ⟨i, s⟩
    · rw [tildeMatch_inl]
      have hinl₁ : col₁ (.inl (D.outerPartner Sm₂ b)) = bc₀ (D.outerPartner Sm₂ b) :=
        D.fullColor_inl Sm₁ hbd₁ _ _
      have hinl₂ : col₁ (.inl b) = bc₀ b := D.fullColor_inl Sm₁ hbd₁ _ _
      rw [hinl₁, hinl₂]
      simpa [applySmoothing_matching] using hbd2 b
    · rw [tildeMatch_inr]; exact hcompat2 i s
  exact D.eq_fullColor_of_invariant Sm₂ hw1 hm2 (D.fullColor_inl Sm₁ hbd₁ _)

private theorem pa_toSymMatrix_eq_of_circ {S'₁ S'₂ : Cob1 R 2} (m : S'₁ ⟶ S'₂)
    {bc₁ bc₂ : Fin 4 → Color} (_ : bc₁ = bc₂)
    {a₁ : S'₁.smoothing.ColoringAt bc₁} {a₂ : S'₁.smoothing.ColoringAt bc₂}
    {b₁ : S'₂.smoothing.ColoringAt bc₁} {b₂ : S'₂.smoothing.ColoringAt bc₂}
    (ha : a₁.circ = a₂.circ) (hb : b₁.circ = b₂.circ) :
    Cob1.toSymMatrix m bc₁ a₁ b₁ = Cob1.toSymMatrix m bc₂ a₂ b₂ := by
  subst ‹bc₁ = bc₂›
  rw [BoundarySmoothing.ColoringAt.ext ha, BoundarySmoothing.ColoringAt.ext hb]

private theorem pa_planarMap_comp_rhs_sum {S₁ S₂ S₃ : Fin n → Cob1 R 2}
    (f : ∀ i : Fin n, S₁ i ⟶ S₂ i) (g : ∀ i : Fin n, S₂ i ⟶ S₃ i)
    (bc₀ : Fin (2 * k) → Color)
    (c₁ : (D.applyObj S₁).smoothing.ColoringAt bc₀)
    (c₃ : (D.applyObj S₃).smoothing.ColoringAt bc₀)
    (h13 : D.fullColor (fun i => (S₁ i).smoothing) bc₀
            (D.splitCirc (fun i => (S₁ i).smoothing) c₁.circ).snd.snd =
          D.fullColor (fun i => (S₃ i).smoothing) bc₀
            (D.splitCirc (fun i => (S₃ i).smoothing) c₃.circ).snd.snd ∧
        (D.splitCirc (fun i => (S₁ i).smoothing) c₁.circ).snd.fst =
          (D.splitCirc (fun i => (S₃ i).smoothing) c₃.circ).snd.fst)
    (hcompat2 : ∀ i : Fin n, (S₂ i).smoothing.CompatBoundary
      (fun s => D.fullColor (fun j => (S₁ j).smoothing) bc₀
        (D.splitCirc (fun j => (S₁ j).smoothing) c₁.circ).snd.snd (.inr (i, s)))) :
    (∑ c₂ : (D.applyObj S₂).smoothing.ColoringAt bc₀,
      Cob1.toSymMatrix (D.planarMap f) bc₀ c₁ c₂ *
      Cob1.toSymMatrix (D.planarMap g) bc₀ c₂ c₃) =
    ∑ ci : ∀ i : Fin n, Fin (S₂ i).smoothing.circles → Color,
      ∏ i : Fin n,
        (Cob1.toSymMatrix (f i)
          (fun s => D.fullColor (fun j => (S₁ j).smoothing) bc₀
            (D.splitCirc (fun j => (S₁ j).smoothing) c₁.circ).snd.snd (.inr (i, s)))
          ⟨D.fullColor_compat_inner (fun j => (S₁ j).smoothing) bc₀ _ i,
            (D.splitCirc (fun j => (S₁ j).smoothing) c₁.circ).fst i⟩
          ⟨hcompat2 i, ci i⟩ *
         Cob1.toSymMatrix (g i)
          (fun s => D.fullColor (fun j => (S₁ j).smoothing) bc₀
            (D.splitCirc (fun j => (S₁ j).smoothing) c₁.circ).snd.snd (.inr (i, s)))
          ⟨hcompat2 i, ci i⟩
          ⟨D.pa_compat_of_fullColor_eq h13.left i,
            (D.splitCirc (fun j => (S₃ j).smoothing) c₃.circ).fst i⟩) := by
  classical
  let Sm₁ := fun i => (S₁ i).smoothing
  let Sm₂ := fun i => (S₂ i).smoothing
  let Sm₃ := fun i => (S₃ i).smoothing
  let col₁ := D.fullColor Sm₁ bc₀ (D.splitCirc Sm₁ c₁.circ).snd.snd
  have hbd2 := D.pa_applySmoothing_compatBoundary c₁.hbd hcompat2
  obtain ⟨c₂_new, hc₂_new, hc₂_uniq⟩ := D.pa_exists_mid_newCircle c₁.hbd hbd2 hcompat2
  let eMid : ((∀ i : Fin n, Fin (Sm₂ i).circles → Color) ×
      (Fin D.closedCircles → Color) × (D.NewCircle Sm₂ → Color)) ≃
      (D.applyObj S₂).smoothing.ColoringAt bc₀ :=
    { toFun := fun ⟨ci, cd, cn⟩ => ⟨hbd2, D.joinCirc Sm₂ ci cd cn⟩
      invFun := fun x => D.splitCirc Sm₂ x.circ
      left_inv := fun ⟨ci, cd, cn⟩ => D.splitCirc_joinCirc Sm₂ ci cd cn
      right_inv := fun x => BoundarySmoothing.ColoringAt.ext (D.joinCirc_splitCirc Sm₂ x.circ) }
  rw [← Equiv.sum_comp eMid]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ci _ => ?_
  rw [Finset.sum_eq_single (D.splitCirc Sm₁ c₁.circ).snd.fst]
  · rw [Finset.sum_eq_single c₂_new]
    · rw [D.toSymMatrix_planarMap, D.toSymMatrix_planarMap]
      have hsp : D.splitCirc Sm₂ (eMid (ci, (D.splitCirc Sm₁ c₁.circ).snd.fst, c₂_new)).circ =
          (ci, (D.splitCirc Sm₁ c₁.circ).snd.fst, c₂_new) :=
        D.splitCirc_joinCirc Sm₂ _ _ _
      have h12 : col₁ = D.fullColor Sm₂ bc₀ (D.splitCirc Sm₂
              (eMid (ci, (D.splitCirc Sm₁ c₁.circ).snd.fst, c₂_new)).circ).snd.snd ∧
          (D.splitCirc Sm₁ c₁.circ).snd.fst = (D.splitCirc Sm₂
              (eMid (ci, (D.splitCirc Sm₁ c₁.circ).snd.fst, c₂_new)).circ).snd.fst := by
        rw [hsp]; exact ⟨hc₂_new.symm, rfl⟩
      have h23 : D.fullColor Sm₂ bc₀ (D.splitCirc Sm₂
              (eMid (ci, (D.splitCirc Sm₁ c₁.circ).snd.fst, c₂_new)).circ).snd.snd =
            D.fullColor Sm₃ bc₀ (D.splitCirc Sm₃ c₃.circ).snd.snd ∧
          (D.splitCirc Sm₂
              (eMid (ci, (D.splitCirc Sm₁ c₁.circ).snd.fst, c₂_new)).circ).snd.fst =
            (D.splitCirc Sm₃ c₃.circ).snd.fst := by
        rw [hsp]; exact ⟨hc₂_new.trans h13.left, h13.right⟩
      rw [dite_eq_left h12, dite_eq_left h23, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hsp1 : (D.splitCirc Sm₂
          (eMid (ci, (D.splitCirc Sm₁ c₁.circ).snd.fst, c₂_new)).circ).fst i = ci i := by
        rw [hsp]
      have hfc2 : D.fullColor Sm₂ bc₀
          (D.splitCirc Sm₂
            (eMid (ci, (D.splitCirc Sm₁ c₁.circ).snd.fst, c₂_new)).circ).snd.snd = col₁ := by
        rw [hsp]; exact hc₂_new
      congr 1
      · exact pa_toSymMatrix_eq_of_circ (f i) rfl rfl hsp1
      · exact pa_toSymMatrix_eq_of_circ (g i) (funext fun s => congrFun hfc2 (.inr (i, s))) hsp1 rfl
    · intro cn _ hcn
      rw [D.toSymMatrix_planarMap]
      have hsp : D.splitCirc Sm₂ (eMid (ci, (D.splitCirc Sm₁ c₁.circ).snd.fst, cn)).circ =
          (ci, (D.splitCirc Sm₁ c₁.circ).snd.fst, cn) := D.splitCirc_joinCirc Sm₂ _ _ _
      have hne : ¬ (col₁ = D.fullColor Sm₂ bc₀ cn ∧
          (D.splitCirc Sm₁ c₁.circ).snd.fst = (D.splitCirc Sm₁ c₁.circ).snd.fst) :=
        fun ⟨heq, _⟩ => hcn (hc₂_uniq cn heq.symm)
      rw [dite_eq_right (by rw [hsp]; exact hne), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro cd _ hcd
    refine Finset.sum_eq_zero fun cn _ => ?_
    rw [D.toSymMatrix_planarMap]
    have hsp : D.splitCirc Sm₂ (eMid (ci, cd, cn)).circ = (ci, cd, cn) :=
      D.splitCirc_joinCirc Sm₂ _ _ _
    have hne : ¬ (col₁ = D.fullColor Sm₂ bc₀ cn ∧
        (D.splitCirc Sm₁ c₁.circ).snd.fst = cd) := fun ⟨_, heq⟩ => hcd heq.symm
    rw [dite_eq_right (by rw [hsp]; exact hne), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem pa_planarMap_comp_lhs_prod {S₁ S₂ S₃ : Fin n → Cob1 R 2}
    (f : ∀ i : Fin n, S₁ i ⟶ S₂ i) (g : ∀ i : Fin n, S₂ i ⟶ S₃ i)
    (bc₀ : Fin (2 * k) → Color)
    (c₁ : (D.applyObj S₁).smoothing.ColoringAt bc₀)
    (c₃ : (D.applyObj S₃).smoothing.ColoringAt bc₀)
    (h13 : D.fullColor (fun i => (S₁ i).smoothing) bc₀
            (D.splitCirc (fun i => (S₁ i).smoothing) c₁.circ).snd.snd =
          D.fullColor (fun i => (S₃ i).smoothing) bc₀
            (D.splitCirc (fun i => (S₃ i).smoothing) c₃.circ).snd.snd)
    (hcompat2 : ∀ i : Fin n, (S₂ i).smoothing.CompatBoundary
      (fun s => D.fullColor (fun j => (S₁ j).smoothing) bc₀
        (D.splitCirc (fun j => (S₁ j).smoothing) c₁.circ).snd.snd (.inr (i, s)))) :
    (∏ i : Fin n, Cob1.toSymMatrix (f i ≫ g i)
      (fun s => D.fullColor (fun j => (S₁ j).smoothing) bc₀
        (D.splitCirc (fun j => (S₁ j).smoothing) c₁.circ).snd.snd (.inr (i, s)))
      ⟨D.fullColor_compat_inner (fun j => (S₁ j).smoothing) bc₀ _ i,
        (D.splitCirc (fun j => (S₁ j).smoothing) c₁.circ).fst i⟩
      ⟨D.pa_compat_of_fullColor_eq h13 i,
        (D.splitCirc (fun j => (S₃ j).smoothing) c₃.circ).fst i⟩) =
    ∑ ci : ∀ i : Fin n, Fin (S₂ i).smoothing.circles → Color,
      ∏ i : Fin n,
        (Cob1.toSymMatrix (f i)
          (fun s => D.fullColor (fun j => (S₁ j).smoothing) bc₀
            (D.splitCirc (fun j => (S₁ j).smoothing) c₁.circ).snd.snd (.inr (i, s)))
          ⟨D.fullColor_compat_inner (fun j => (S₁ j).smoothing) bc₀ _ i,
            (D.splitCirc (fun j => (S₁ j).smoothing) c₁.circ).fst i⟩
          ⟨hcompat2 i, ci i⟩ *
         Cob1.toSymMatrix (g i)
          (fun s => D.fullColor (fun j => (S₁ j).smoothing) bc₀
            (D.splitCirc (fun j => (S₁ j).smoothing) c₁.circ).snd.snd (.inr (i, s)))
          ⟨hcompat2 i, ci i⟩
          ⟨D.pa_compat_of_fullColor_eq h13 i,
            (D.splitCirc (fun j => (S₃ j).smoothing) c₃.circ).fst i⟩) := by
  let Sm₁ := fun i => (S₁ i).smoothing
  let Sm₂ := fun i => (S₂ i).smoothing
  let col₁ := D.fullColor Sm₁ bc₀ (D.splitCirc Sm₁ c₁.circ).snd.snd
  have hlhs :
      (∏ i : Fin n, Cob1.toSymMatrix (f i ≫ g i) (fun s => col₁ (.inr (i, s)))
        ⟨D.fullColor_compat_inner Sm₁ bc₀ _ i, (D.splitCirc Sm₁ c₁.circ).fst i⟩
        ⟨D.pa_compat_of_fullColor_eq h13 i,
          (D.splitCirc (fun j => (S₃ j).smoothing) c₃.circ).fst i⟩) =
      ∏ i : Fin n, ∑ c₂i : Fin (Sm₂ i).circles → Color,
        (Cob1.toSymMatrix (f i) (fun s => col₁ (.inr (i, s)))
          ⟨D.fullColor_compat_inner Sm₁ bc₀ _ i, (D.splitCirc Sm₁ c₁.circ).fst i⟩
          ⟨hcompat2 i, c₂i⟩ *
         Cob1.toSymMatrix (g i) (fun s => col₁ (.inr (i, s)))
          ⟨hcompat2 i, c₂i⟩
          ⟨D.pa_compat_of_fullColor_eq h13 i,
            (D.splitCirc (fun j => (S₃ j).smoothing) c₃.circ).fst i⟩) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Cob1.toSymMatrix_comp_hom, Matrix.mul_apply]
    let ei : (Fin (Sm₂ i).circles → Color) ≃
        (Sm₂ i).ColoringAt (fun s => col₁ (.inr (i, s))) :=
      { toFun := fun c => ⟨hcompat2 i, c⟩
        invFun := fun x => x.circ
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (Equiv.sum_comp ei _).symm
  rw [hlhs, Fintype.prod_sum]

/-- Functoriality (composition):
`D.planarMap (fun i => f i ≫ g i) = D.planarMap f ≫ D.planarMap g`. -/
theorem planarMap_comp {S₁ S₂ S₃ : Fin n → Cob1 R 2}
    (f : ∀ i : Fin n, S₁ i ⟶ S₂ i) (g : ∀ i : Fin n, S₂ i ⟶ S₃ i) :
    D.planarMap (fun i => f i ≫ g i) = D.planarMap f ≫ D.planarMap g := by
  classical
  apply Cob1.toSymMatrix_injective
  funext bc₀ c₁ c₃
  rw [D.toSymMatrix_planarMap, Cob1.toSymMatrix_comp_hom, Matrix.mul_apply]
  let Sm₁ := fun i => (S₁ i).smoothing
  let Sm₂ := fun i => (S₂ i).smoothing
  let Sm₃ := fun i => (S₃ i).smoothing
  let col₁ := D.fullColor Sm₁ bc₀ (D.splitCirc Sm₁ c₁.circ).snd.snd
  let col₃ := D.fullColor Sm₃ bc₀ (D.splitCirc Sm₃ c₃.circ).snd.snd
  by_cases h13 : col₁ = col₃ ∧
      (D.splitCirc Sm₁ c₁.circ).snd.fst = (D.splitCirc Sm₃ c₃.circ).snd.fst
  · rw [dite_eq_left h13]
    by_cases hcompat2 : ∀ i : Fin n, (Sm₂ i).CompatBoundary (fun s => col₁ (.inr (i, s)))
    · rw [D.pa_planarMap_comp_rhs_sum f g bc₀ c₁ c₃ h13 hcompat2,
        D.pa_planarMap_comp_lhs_prod f g bc₀ c₁ c₃ h13.left hcompat2]
    · push Not at hcompat2
      rcases hcompat2 with ⟨i₀, hi₀⟩
      have hlhs0 :
          (∏ i : Fin n, Cob1.toSymMatrix (f i ≫ g i) (fun s => col₁ (.inr (i, s)))
            ⟨D.fullColor_compat_inner Sm₁ bc₀ _ i, (D.splitCirc Sm₁ c₁.circ).fst i⟩
            ⟨D.pa_compat_of_fullColor_eq h13.left i, (D.splitCirc Sm₃ c₃.circ).fst i⟩) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        rw [Cob1.toSymMatrix_comp_hom, Matrix.mul_apply]
        exact Finset.sum_eq_zero fun x _ => absurd x.hbd hi₀
      rw [hlhs0]
      symm
      refine Finset.sum_eq_zero fun c₂ _ => ?_
      rw [D.toSymMatrix_planarMap]
      have hne : ¬ (col₁ = D.fullColor Sm₂ bc₀ (D.splitCirc Sm₂ c₂.circ).snd.snd ∧
          (D.splitCirc Sm₁ c₁.circ).snd.fst = (D.splitCirc Sm₂ c₂.circ).snd.fst) := by
        rintro ⟨heq, _⟩
        exact hi₀ (D.pa_compat_of_fullColor_eq heq i₀)
      rw [dite_eq_right hne, zero_mul]
  · rw [dite_eq_right h13]
    symm
    refine Finset.sum_eq_zero fun c₂ _ => ?_
    rw [D.toSymMatrix_planarMap, D.toSymMatrix_planarMap]
    by_cases h12 : col₁ = D.fullColor Sm₂ bc₀ (D.splitCirc Sm₂ c₂.circ).snd.snd ∧
        (D.splitCirc Sm₁ c₁.circ).snd.fst = (D.splitCirc Sm₂ c₂.circ).snd.fst
    · have h23 : ¬ (D.fullColor Sm₂ bc₀ (D.splitCirc Sm₂ c₂.circ).snd.snd = col₃ ∧
          (D.splitCirc Sm₂ c₂.circ).snd.fst = (D.splitCirc Sm₃ c₃.circ).snd.fst) := by
        rintro ⟨h1, h2⟩
        exact h13 ⟨h12.left.trans h1, h12.right.trans h2⟩
      rw [dite_eq_right h23, mul_zero]
    · rw [dite_eq_right h12, zero_mul]

/-- Multilinearity (zero in slot `j`). -/
theorem planarMap_zero {S S' : Fin n → Cob1 R 2} (j : Fin n)
    (f : ∀ i : Fin n, S i ⟶ S' i) (hf : f j = 0) :
    D.planarMap f = 0 := by
  apply Cob1.toSymMatrix_injective
  funext bc₀ c₁ c₂
  rw [D.toSymMatrix_planarMap, Cob1.toSymMatrix_zero, Matrix.zero_apply]
  split_ifs
  · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [hf, Cob1.toSymMatrix_zero]; rfl
  · rfl

/-- Multilinearity (addition in slot `j`). -/
theorem planarMap_add_update {S S' : Fin n → Cob1 R 2} (j : Fin n)
    (f : ∀ i : Fin n, S i ⟶ S' i) (g₁ g₂ : S j ⟶ S' j) :
    D.planarMap (Function.update f j (g₁ + g₂)) =
      D.planarMap (Function.update f j g₁) + D.planarMap (Function.update f j g₂) := by
  apply Cob1.toSymMatrix_injective
  funext bc₀ c₁ c₂
  rw [Cob1.toSymMatrix_add, Matrix.add_apply, D.toSymMatrix_planarMap,
    D.toSymMatrix_planarMap, D.toSymMatrix_planarMap]
  split_ifs with h
  · have hbd' : ∀ i : Fin n, (S' i).smoothing.CompatBoundary
        (fun s => D.fullColor (fun j => (S j).smoothing) bc₀
          (D.splitCirc (fun j => (S j).smoothing) c₁.circ).snd.snd (.inr (i, s))) :=
      fun i => D.pa_compat_of_fullColor_eq h.left i
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [Function.update_self, Cob1.toSymMatrix_add, Matrix.add_apply]
    have hrest : ∀ (g : S j ⟶ S' j),
        (∏ i ∈ Finset.univ.erase j,
          Cob1.toSymMatrix (Function.update f j g i)
            (fun s => D.fullColor (fun j => (S j).smoothing) bc₀
              (D.splitCirc (fun j => (S j).smoothing) c₁.circ).snd.snd (.inr (i, s)))
            ⟨D.fullColor_compat_inner (fun j => (S j).smoothing) bc₀ _ i,
              (D.splitCirc (fun j => (S j).smoothing) c₁.circ).fst i⟩
            ⟨hbd' i, (D.splitCirc (fun j => (S' j).smoothing) c₂.circ).fst i⟩) =
        ∏ i ∈ Finset.univ.erase j,
          Cob1.toSymMatrix (f i)
            (fun s => D.fullColor (fun j => (S j).smoothing) bc₀
              (D.splitCirc (fun j => (S j).smoothing) c₁.circ).snd.snd (.inr (i, s)))
            ⟨D.fullColor_compat_inner (fun j => (S j).smoothing) bc₀ _ i,
              (D.splitCirc (fun j => (S j).smoothing) c₁.circ).fst i⟩
            ⟨hbd' i, (D.splitCirc (fun j => (S' j).smoothing) c₂.circ).fst i⟩ := fun g =>
      Finset.prod_congr rfl fun i hi => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hrest (g₁ + g₂), hrest g₁, hrest g₂, add_mul]
  · simp

/-- Multilinearity (scalar multiplication in slot `j`). -/
theorem planarMap_smul_update {S S' : Fin n → Cob1 R 2} (j : Fin n)
    (f : ∀ i : Fin n, S i ⟶ S' i) (r : R) (g : S j ⟶ S' j) :
    D.planarMap (Function.update f j (r • g)) =
      r • D.planarMap (Function.update f j g) := by
  apply Cob1.toSymMatrix_injective
  funext bc₀ c₁ c₂
  rw [Cob1.toSymMatrix_smul, Matrix.smul_apply, D.toSymMatrix_planarMap, D.toSymMatrix_planarMap]
  split_ifs with h
  · have hbd' : ∀ i : Fin n, (S' i).smoothing.CompatBoundary
        (fun s => D.fullColor (fun j => (S j).smoothing) bc₀
          (D.splitCirc (fun j => (S j).smoothing) c₁.circ).snd.snd (.inr (i, s))) :=
      fun i => D.pa_compat_of_fullColor_eq h.left i
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [Function.update_self, Cob1.toSymMatrix_smul, Matrix.smul_apply, smul_eq_mul]
    have hrest : ∀ (g' : S j ⟶ S' j),
        (∏ i ∈ Finset.univ.erase j,
          Cob1.toSymMatrix (Function.update f j g' i)
            (fun s => D.fullColor (fun j => (S j).smoothing) bc₀
              (D.splitCirc (fun j => (S j).smoothing) c₁.circ).snd.snd (.inr (i, s)))
            ⟨D.fullColor_compat_inner (fun j => (S j).smoothing) bc₀ _ i,
              (D.splitCirc (fun j => (S j).smoothing) c₁.circ).fst i⟩
            ⟨hbd' i, (D.splitCirc (fun j => (S' j).smoothing) c₂.circ).fst i⟩) =
        ∏ i ∈ Finset.univ.erase j,
          Cob1.toSymMatrix (f i)
            (fun s => D.fullColor (fun j => (S j).smoothing) bc₀
              (D.splitCirc (fun j => (S j).smoothing) c₁.circ).snd.snd (.inr (i, s)))
            ⟨D.fullColor_compat_inner (fun j => (S j).smoothing) bc₀ _ i,
              (D.splitCirc (fun j => (S j).smoothing) c₁.circ).fst i⟩
            ⟨hbd' i, (D.splitCirc (fun j => (S' j).smoothing) c₂.circ).fst i⟩ := fun g' =>
      Finset.prod_congr rfl fun i hi => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hrest (r • g), hrest g, mul_assoc]
  · simp

/-! ### Dot-Sliding Along Glued Strands and Circles in `Cob1` -/

private theorem toSymMatrix_planarMap_update_diagEnd (S : Fin n → BoundarySmoothing 2)
    (i : Fin n) (w : (S i).Coloring → R) (bc₀ : Fin (2 * k) → Color)
    (c₁ c₂ : (D.applySmoothing S).ColoringAt bc₀) :
    Cob1.toSymMatrix
      (D.planarMap (S := fun j => (⟨S j⟩ : Cob1 R 2)) (S' := fun j => ⟨S j⟩)
        (Function.update (fun j => 𝟙 (⟨S j⟩ : Cob1 R 2)) i (Cob1.diagEnd ⟨S i⟩ w)))
      bc₀ c₁ c₂ =
    if c₁ = c₂ then
      QuadExt.ofBaseHom (w
        ⟨fun s => D.fullColor S bc₀ (D.splitCirc S c₁.circ).snd.snd (.inr (i, s)),
         D.fullColor_compat_inner S bc₀ _ i,
         (D.splitCirc S c₁.circ).fst i⟩)
    else 0 := by
  classical
  rw [D.toSymMatrix_planarMap]
  by_cases heq : c₁ = c₂
  · subst heq
    have hmatch : D.fullColor S bc₀ (D.splitCirc S c₁.circ).snd.snd =
          D.fullColor S bc₀ (D.splitCirc S c₁.circ).snd.snd ∧
        (D.splitCirc S c₁.circ).snd.fst = (D.splitCirc S c₁.circ).snd.fst := ⟨rfl, rfl⟩
    rw [dite_eq_left hmatch, ite_eq_left rfl]
    rw [Finset.prod_eq_single i]
    · simp only [Function.update_self]
      rw [Cob1.toSymMatrix_diagEnd, ite_eq_left rfl]
    · intro j _ hji
      rw [Function.update_of_ne hji, Cob1.toSymMatrix_id_hom, Matrix.one_apply, ite_eq_left rfl]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right heq]
    by_cases h : D.fullColor S bc₀ (D.splitCirc S c₁.circ).snd.snd =
          D.fullColor S bc₀ (D.splitCirc S c₂.circ).snd.snd ∧
        (D.splitCirc S c₁.circ).snd.fst = (D.splitCirc S c₂.circ).snd.fst
    · rw [dite_eq_left h]
      have hnew : (D.splitCirc S c₁.circ).snd.snd = (D.splitCirc S c₂.circ).snd.snd := by
        funext c
        obtain ⟨x, hx⟩ := Quotient.exists_rep c.val
        rw [← D.fullColor_newCircle S bc₀ (D.splitCirc S c₁.circ).snd.snd x c hx, h.left,
          D.fullColor_newCircle S bc₀ (D.splitCirc S c₂.circ).snd.snd x c hx]
      have hex : ∃ j : Fin n, (D.splitCirc S c₁.circ).fst j ≠ (D.splitCirc S c₂.circ).fst j := by
        by_contra hall
        push Not at hall
        apply heq
        apply BoundarySmoothing.ColoringAt.ext
        rw [← D.joinCirc_splitCirc S c₁.circ, ← D.joinCirc_splitCirc S c₂.circ,
          funext hall, h.right, hnew]
      rcases hex with ⟨j, hj⟩
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      have hne_sub : (⟨D.fullColor_compat_inner S bc₀ (D.splitCirc S c₁.circ).snd.snd j,
              (D.splitCirc S c₁.circ).fst j⟩ :
            (S j).ColoringAt
              (fun s => D.fullColor S bc₀ (D.splitCirc S c₁.circ).snd.snd (.inr (j, s)))) ≠
          ⟨D.fullColor_compat_inner S bc₀ (D.splitCirc S c₁.circ).snd.snd j,
              (D.splitCirc S c₂.circ).fst j⟩ := fun hsub =>
        hj (congrArg BoundarySmoothing.ColoringAt.circ hsub)
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self]
        rw [Cob1.toSymMatrix_diagEnd, ite_eq_right hne_sub]
      · rw [Function.update_of_ne hji, Cob1.toSymMatrix_id_hom, Matrix.one_apply,
          ite_eq_right hne_sub]
    · rw [dite_eq_right h]

/-- Dot-sliding from input disk slot `(i, s)` to its target component in `D.applySmoothing S`
inside `Cob1 R`. -/
theorem planarMap_dotBoundary (S : Fin n → BoundarySmoothing 2) (i : Fin n) (s : Fin 4) :
    D.planarMap (S := fun j => (⟨S j⟩ : Cob1 R 2)) (S' := fun j => ⟨S j⟩)
      (Function.update (fun j => 𝟙 (⟨S j⟩ : Cob1 R 2)) i (Cob1.dotBoundary ⟨S i⟩ s)) =
    match D.dotTarget S (.inr (i, s)) with
    | .inl b => Cob1.dotBoundary ⟨D.applySmoothing S⟩ b
    | .inr r => Cob1.dotCircleAt ⟨D.applySmoothing S⟩ r := by
  apply Cob1.toSymMatrix_injective
  funext bc₀ c₁ c₂
  rw [Cob1.dotBoundary_eq_diagEnd,
    D.toSymMatrix_planarMap_update_diagEnd S i (fun c => (c.bd s).sign) bc₀ c₁ c₂]
  have hcol := D.fullColor_eq_dotTarget S ⟨bc₀, c₁.hbd, c₁.circ⟩ (.inr (i, s))
  cases ht : D.dotTarget S (.inr (i, s)) with
  | inl b =>
    dsimp only
    rw [Cob1.dotBoundary_eq_diagEnd, Cob1.toSymMatrix_diagEnd]
    by_cases heq : c₁ = c₂
    · rw [ite_eq_left heq, ite_eq_left heq]
      dsimp only
      rw [ht] at hcol
      have hsc : (D.splitCirc S c₁.circ).snd.snd =
          fun nc => c₁.circ ((D.circleIdxEquiv S).symm (.inr (.inr nc))) :=
        funext (D.splitCirc_snd_snd_eq S c₁.circ)
      rw [hsc]
      exact congrArg (fun κ : Color => QuadExt.ofBaseHom (κ.sign : R)) hcol
    · rw [ite_eq_right heq, ite_eq_right heq]
  | inr r =>
    dsimp only
    rw [Cob1.dotCircleAt_eq_diagEnd, Cob1.toSymMatrix_diagEnd]
    by_cases heq : c₁ = c₂
    · rw [ite_eq_left heq, ite_eq_left heq]
      dsimp only
      rw [ht] at hcol
      have hsc : (D.splitCirc S c₁.circ).snd.snd =
          fun nc => c₁.circ ((D.circleIdxEquiv S).symm (.inr (.inr nc))) :=
        funext (D.splitCirc_snd_snd_eq S c₁.circ)
      rw [hsc]
      exact congrArg (fun κ : Color => QuadExt.ofBaseHom (κ.sign : R)) hcol
    · rw [ite_eq_right heq, ite_eq_right heq]

/-- Dot-sliding from closed circle `(i, r)` of input disk `i` to its target circle in
`D.applySmoothing S` inside `Cob1 R`. -/
theorem planarMap_dotCircle (S : Fin n → BoundarySmoothing 2) (i : Fin n)
    (r : Fin (S i).circles) :
    D.planarMap (S := fun j => (⟨S j⟩ : Cob1 R 2)) (S' := fun j => ⟨S j⟩)
      (Function.update (fun j => 𝟙 (⟨S j⟩ : Cob1 R 2)) i (Cob1.dotCircleAt ⟨S i⟩ r)) =
    Cob1.dotCircleAt ⟨D.applySmoothing S⟩ (D.inputCircleTarget S i r) := by
  apply Cob1.toSymMatrix_injective
  funext bc₀ c₁ c₂
  rw [Cob1.dotCircleAt_eq_diagEnd, Cob1.dotCircleAt_eq_diagEnd,
    D.toSymMatrix_planarMap_update_diagEnd S i (fun c => (c.circ r).sign) bc₀ c₁ c₂,
    Cob1.toSymMatrix_diagEnd]
  by_cases heq : c₁ = c₂
  · rw [ite_eq_left heq, ite_eq_left heq]
    dsimp only
    rw [D.splitCirc_fst_eq_inputCircleTarget]
  · rw [ite_eq_right heq, ite_eq_right heq]

end PlanarMap

end PlanarDiagram

/-! ### Verified `LeePlanarAlgebra` Instance for `Cob1` -/

section Cob1Instance

universe u

/-- `Cob1 R` is a verified non-vacuous instance of `LeePlanarAlgebra R`, over any commutative ring
`R` with `2` invertible. -/
@[expose] noncomputable def cob1LeePlanarAlgebra (R : Type u) [CommRing R] [Invertible (2 : R)] :
    LeePlanarAlgebra.{u, 0, u} R where
  Cat k := Cob1 R k
  instCategory _ := inferInstance
  instPreadditive _ := inferInstance
  instLinear _ := inferInstance
  obj S := ⟨S⟩
  dotBoundary S b := Cob1.dotBoundary ⟨S⟩ b
  dotCircle S i := Cob1.dotCircleAt ⟨S⟩ i
  saddle b := Cob1.saddle b
  planarObj D X := D.applyObj X
  planarObjIso _ _ := Iso.refl _
  planarMap := fun {_ _} D {_ _} f => D.planarMap f
  dotBoundary_matching S b := Cob1.dotBoundary_matching ⟨S⟩ b
  dotBoundary_sq S b := Cob1.dotBoundary_comp_self ⟨S⟩ b
  dotCircle_sq S i := Cob1.dotCircleAt_comp_self ⟨S⟩ i
  dotBoundary_comm S b₁ b₂ := Cob1.dotBoundary_comm ⟨S⟩ b₁ b₂
  dotCircle_comm S i₁ i₂ := Cob1.dotCircleAt_comm ⟨S⟩ i₁ i₂
  dotBoundary_dotCircle_comm S b i := Cob1.dotBoundary_dotCircleAt_comm ⟨S⟩ b i
  dotBoundary_comp_saddle b s := Cob1.dotBoundary_comp_saddle b s
  saddle_neck_cutting b := Cob1.saddle_neck_cutting b
  planarMap_id D X := D.planarMap_id X
  planarMap_comp := fun {_ _} D {_ _ _} f g => D.planarMap_comp f g
  planarMap_zero := fun {_ _} D {_ _} j f hf => D.planarMap_zero j f hf
  planarMap_add_update := fun {_ _} D {_ _} j f g₁ g₂ => D.planarMap_add_update j f g₁ g₂
  planarMap_smul_update := fun {_ _} D {_ _} j f r g => D.planarMap_smul_update j f r g
  planarMap_dotBoundary D S i s := by
    simp only [Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id]
    exact D.planarMap_dotBoundary S i s
  planarMap_dotCircle D S i r := by
    simp only [Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id]
    exact D.planarMap_dotCircle S i r

private theorem dotBoundary_comp_cob1ColoringProj {R : Type u} [CommRing R] [Invertible (2 : R)]
    {k : ℕ} (S : Cob1 R k) (c : S.smoothing.Coloring) (b : Fin (2 * k)) :
    Cob1.dotBoundary S b ≫ Cob1.coloringProj S c = ((c.bd b).sign : R) • Cob1.coloringProj S c := by
  apply Cob1.toSymMatrix_injective
  funext bc c₁ c₂
  rw [Cob1.toSymMatrix_comp_hom, Matrix.mul_apply, Cob1.toSymMatrix_smul, Matrix.smul_apply,
    Cob1.dotBoundary_eq_diagEnd, Finset.sum_eq_single c₁]
  · rw [Cob1.toSymMatrix_diagEnd, Cob1.toSymMatrix_coloringProj, ite_eq_left rfl]
    by_cases h : c₁ = c₂ ∧ (⟨bc, c₁.hbd, c₁.circ⟩ : S.smoothing.Coloring) = c
    · rw [ite_eq_left h, mul_one, smul_eq_mul, mul_one]
      exact congrArg (fun κ : Color => QuadExt.ofBaseHom (κ.sign : R))
        (congrFun (congrArg BoundarySmoothing.Coloring.bd h.right) b)
    · rw [ite_eq_right h, mul_zero, smul_zero]
  · intro x _ hx
    rw [Cob1.toSymMatrix_diagEnd, ite_eq_right (Ne.symm hx), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem dotCircleAt_comp_cob1ColoringProj {R : Type u} [CommRing R] [Invertible (2 : R)]
    {k : ℕ} (S : Cob1 R k) (c : S.smoothing.Coloring) (i : Fin S.smoothing.circles) :
    Cob1.dotCircleAt S i ≫ Cob1.coloringProj S c =
      ((c.circ i).sign : R) • Cob1.coloringProj S c := by
  apply Cob1.toSymMatrix_injective
  funext bc c₁ c₂
  rw [Cob1.toSymMatrix_comp_hom, Matrix.mul_apply, Cob1.toSymMatrix_smul, Matrix.smul_apply,
    Cob1.dotCircleAt_eq_diagEnd, Finset.sum_eq_single c₁]
  · rw [Cob1.toSymMatrix_diagEnd, Cob1.toSymMatrix_coloringProj, ite_eq_left rfl]
    by_cases h : c₁ = c₂ ∧ (⟨bc, c₁.hbd, c₁.circ⟩ : S.smoothing.Coloring) = c
    · rw [ite_eq_left h, mul_one, smul_eq_mul, mul_one]
      exact congrArg (fun κ : Color => QuadExt.ofBaseHom (κ.sign : R))
        (congrFun (congrArg BoundarySmoothing.Coloring.circ h.right) i)
    · rw [ite_eq_right h, mul_zero, smul_zero]
  · intro x _ hx
    rw [Cob1.toSymMatrix_diagEnd, ite_eq_right (Ne.symm hx), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem eq_zero_of_color_sign_smul_eq {R : Type u} [CommRing R] [Invertible (2 : R)]
    {M : Type*} [AddCommGroup M] [Module R M] {κ₁ κ₂ : Color} (hne : κ₁ ≠ κ₂) {x : M}
    (h : (κ₁.sign : R) • x = (κ₂.sign : R) • x) : x = 0 := by
  have h2x : (2 : R) • x = 0 := by
    cases κ₁ <;> cases κ₂
    · exact absurd rfl hne
    · simp only [Color.sign_red, Color.sign_green, one_smul, neg_smul] at h
      rw [← one_add_one_eq_two, add_smul, one_smul]
      calc x + x = x + (-x) := congrArg (x + ·) h
        _ = 0 := add_neg_cancel x
    · simp only [Color.sign_red, Color.sign_green, one_smul, neg_smul] at h
      rw [← one_add_one_eq_two, add_smul, one_smul]
      calc x + x = x + (-x) := congrArg (x + ·) h.symm
        _ = 0 := add_neg_cancel x
    · exact absurd rfl hne
  calc x = (1 : R) • x := (one_smul R x).symm
    _ = (⅟2 * 2 : R) • x := by rw [invOf_mul_self]
    _ = (⅟2 : R) • ((2 : R) • x) := mul_smul _ _ _
    _ = 0 := by rw [h2x, smul_zero]

/-- The abstract Lemma 4.1 colouring projection `(cob1LeePlanarAlgebra R).coloringProj S c`
agrees identically with the diagonal colouring projection `Cob1.coloringProj ⟨S⟩ c` in `Cob1 R`. -/
theorem cob1LeePlanarAlgebra_coloringProj (R : Type u) [CommRing R] [Invertible (2 : R)]
    {k : ℕ} (S : BoundarySmoothing k) (c : S.Coloring) :
    ((cob1LeePlanarAlgebra R).coloringProj S c : (⟨S⟩ : Cob1 R k) ⟶ ⟨S⟩) =
      Cob1.coloringProj ⟨S⟩ c := by
  let p : S.Coloring → ((⟨S⟩ : Cob1 R k) ⟶ ⟨S⟩) := fun c' =>
    (cob1LeePlanarAlgebra R).coloringProj S c'
  have hsum_p : ∑ c' : S.Coloring, p c' = 𝟙 (⟨S⟩ : Cob1 R k) :=
    (cob1LeePlanarAlgebra R).sum_coloringProj S
  have hdot_bd : ∀ (c' : S.Coloring) (b : Fin (2 * k)),
      p c' ≫ Cob1.dotBoundary ⟨S⟩ b = ((c'.bd b).sign : R) • p c' :=
    fun c' b => (cob1LeePlanarAlgebra R).coloringProj_comp_dotBoundary S c' b
  have hdot_circ : ∀ (c' : S.Coloring) (i : Fin S.circles),
      p c' ≫ Cob1.dotCircleAt ⟨S⟩ i = ((c'.circ i).sign : R) • p c' := fun c' i => by
    have h1 : p c' = p c' ≫ colorProjOfDot R (Cob1.dotCircleAt ⟨S⟩ i) (c'.circ i) := by
      have h := (cob1LeePlanarAlgebra R).coloringProj_comp_colorProjOfDot_dotCircle
        S c' i (c'.circ i)
      rw [ite_eq_left rfl] at h
      exact h.symm
    conv_lhs => rw [h1]
    rw [Category.assoc, colorProjOfDot_comp_dot R (Cob1.dotCircleAt_comp_self ⟨S⟩ i),
      Linear.comp_smul, ← h1]
  have horth : ∀ c₁ c₂ : S.Coloring, c₁ ≠ c₂ → p c₁ ≫ Cob1.coloringProj ⟨S⟩ c₂ = 0 := by
    intro c₁ c₂ hne
    by_cases hbd : c₁.bd = c₂.bd
    · have hcirc : c₁.circ ≠ c₂.circ := fun hc => hne (BoundarySmoothing.Coloring.ext hbd hc)
      obtain ⟨i, hi⟩ : ∃ i, c₁.circ i ≠ c₂.circ i := by
        by_contra hall; push Not at hall; exact hcirc (funext hall)
      apply eq_zero_of_color_sign_smul_eq (R := R) hi
      calc ((c₁.circ i).sign : R) • (p c₁ ≫ Cob1.coloringProj ⟨S⟩ c₂)
          = (((c₁.circ i).sign : R) • p c₁) ≫ Cob1.coloringProj ⟨S⟩ c₂ :=
            (Linear.smul_comp _ _ _ _ _ _).symm
        _ = (p c₁ ≫ Cob1.dotCircleAt ⟨S⟩ i) ≫ Cob1.coloringProj ⟨S⟩ c₂ := by rw [hdot_circ]
        _ = p c₁ ≫ (Cob1.dotCircleAt ⟨S⟩ i ≫ Cob1.coloringProj ⟨S⟩ c₂) := Category.assoc _ _ _
        _ = p c₁ ≫ (((c₂.circ i).sign : R) • Cob1.coloringProj ⟨S⟩ c₂) := by
            rw [dotCircleAt_comp_cob1ColoringProj]
        _ = ((c₂.circ i).sign : R) • (p c₁ ≫ Cob1.coloringProj ⟨S⟩ c₂) :=
            Linear.comp_smul _ _ _ _ _ _
    · obtain ⟨b, hb⟩ : ∃ b, c₁.bd b ≠ c₂.bd b := by
        by_contra hall; push Not at hall; exact hbd (funext hall)
      apply eq_zero_of_color_sign_smul_eq (R := R) hb
      calc ((c₁.bd b).sign : R) • (p c₁ ≫ Cob1.coloringProj ⟨S⟩ c₂)
          = (((c₁.bd b).sign : R) • p c₁) ≫ Cob1.coloringProj ⟨S⟩ c₂ :=
            (Linear.smul_comp _ _ _ _ _ _).symm
        _ = (p c₁ ≫ Cob1.dotBoundary ⟨S⟩ b) ≫ Cob1.coloringProj ⟨S⟩ c₂ := by rw [hdot_bd]
        _ = p c₁ ≫ (Cob1.dotBoundary ⟨S⟩ b ≫ Cob1.coloringProj ⟨S⟩ c₂) := Category.assoc _ _ _
        _ = p c₁ ≫ (((c₂.bd b).sign : R) • Cob1.coloringProj ⟨S⟩ c₂) := by
            rw [dotBoundary_comp_cob1ColoringProj]
        _ = ((c₂.bd b).sign : R) • (p c₁ ≫ Cob1.coloringProj ⟨S⟩ c₂) :=
            Linear.comp_smul _ _ _ _ _ _
  have h1 : p c = p c ≫ Cob1.coloringProj ⟨S⟩ c := by
    calc p c
        = p c ≫ 𝟙 (⟨S⟩ : Cob1 R k) := (Category.comp_id _).symm
      _ = p c ≫ ∑ c' : S.Coloring, Cob1.coloringProj ⟨S⟩ c' := by rw [Cob1.sum_coloringProj]
      _ = ∑ c' : S.Coloring, p c ≫ Cob1.coloringProj ⟨S⟩ c' := Preadditive.comp_sum _ _ _
      _ = p c ≫ Cob1.coloringProj ⟨S⟩ c := by
          rw [Finset.sum_eq_single c]
          · intro c' _ hne; exact horth c c' hne.symm
          · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : Cob1.coloringProj (⟨S⟩ : Cob1 R k) c = p c ≫ Cob1.coloringProj ⟨S⟩ c := by
    calc Cob1.coloringProj (⟨S⟩ : Cob1 R k) c
        = 𝟙 (⟨S⟩ : Cob1 R k) ≫ Cob1.coloringProj ⟨S⟩ c := (Category.id_comp _).symm
      _ = (∑ c' : S.Coloring, p c') ≫ Cob1.coloringProj ⟨S⟩ c := by rw [hsum_p]
      _ = ∑ c' : S.Coloring, p c' ≫ Cob1.coloringProj ⟨S⟩ c := Preadditive.sum_comp _ _ _
      _ = p c ≫ Cob1.coloringProj ⟨S⟩ c := by
          rw [Finset.sum_eq_single c]
          · intro c' _ hne; exact horth c' c hne
          · intro h; exact absurd (Finset.mem_univ _) h
  exact h1.trans h2.symm

end Cob1Instance

end Papers.arxiv_math_0606542
