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

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Papers.arxiv_math_0606542.LeeFrobenius
public import TauCeti.Algebra.Homology.Cube.Basic
public import TauCeti.Algebra.Homology.Embedding.CochainComplex
public import TauCeti.CategoryTheory.Functor.OfCubeEdges
public import TauCeti.KnotTheory.Khovanov.Resolution.Cube
public import TauCeti.KnotTheory.PDCode.ResolvedCircle.Planar

/-!
# The Standard `{1, X}`-Basis Lee Cube and Cochain Complex

For any planar `TauCeti.PDCode n` and any commutative ring `R`, this module constructs the
standard `{1, X}`-basis Lee cube of resolutions `leeResolutionCube D R hD : Finset (Fin n) ⥤
ModuleCat.{u} R`, directly parallel to `TauCeti.PDCode.resolutionCube` (replacing `DualNumber R`
by Lee's Frobenius algebra `LeeAlgebra R ≃ₐ[R] R[X]/(X^2 - 1)`).

For any planar `TauCeti.OrientedPDCode n`, `standardLeeComplex D hD R` is the normalized cochain
complex obtained by shifting the signed cube totalization by `D.negativeCrossingCount` (parallel
to `TauCeti.OrientedPDCode.khovanovComplex`), and `standardLeeHomology D hD R d` is its
degree-`d` homology.
-/

public section

namespace Papers.arxiv_math_0606542

open CategoryTheory CategoryTheory.Limits Finset HomologicalComplex
open TauCeti TauCeti.PDCode

universe u

section LeeCube

variable {n : ℕ} (D : PDCode n) {s t : Fin n → Bool} {c : Fin n}
  (hst : ∀ j, j ≠ c → s j = t j) (hc : s c ≠ t c)
  (R : Type u) [CommRing R]

/-- Merge map along a saddle merging two circles of `s` at crossing `c`. -/
noncomputable def leeResolutionMergeMap (hs : #(D.circlesAt s c) = 2) :
    LeeAlgebra.CircleTensor R (D.ResolvedCircle s) →ₐ[R]
      LeeAlgebra.CircleTensor R (D.ResolvedCircle t) :=
  LeeAlgebra.fiberwiseMul (R := R)
    (D.saddleResolvedCircleMap hst (D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst hc hs))

theorem leeResolutionMergeMap_def (hs : #(D.circlesAt s c) = 2) :
    leeResolutionMergeMap D hst hc R hs =
      LeeAlgebra.fiberwiseMul (R := R)
        (D.saddleResolvedCircleMap hst
          (D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst hc hs)) := by rfl

/-- Split map along a saddle splitting one circle of `s` into two circles of `t` at crossing `c`. -/
noncomputable def leeResolutionSplitMap (ht : #(D.circlesAt t c) = 2) :
    LeeAlgebra.CircleTensor R (D.ResolvedCircle s) →ₗ[R]
      LeeAlgebra.CircleTensor R (D.ResolvedCircle t) :=
  LeeAlgebra.fiberwiseSplit (R := R)
    (D.saddleResolvedCircleMap (fun j hj => (hst j hj).symm)
      (D.card_circlesAt_eq_one_of_card_circlesAt_eq_two
        (fun j hj => (hst j hj).symm) hc.symm ht))

theorem leeResolutionSplitMap_def (ht : #(D.circlesAt t c) = 2) :
    leeResolutionSplitMap D hst hc R ht =
      LeeAlgebra.fiberwiseSplit (R := R)
        (D.saddleResolvedCircleMap (fun j hj => (hst j hj).symm)
          (D.card_circlesAt_eq_one_of_card_circlesAt_eq_two
            (fun j hj => (hst j hj).symm) hc.symm ht)) := by rfl

/-- Explicit value of `leeResolutionSplitMap` on `1`: `X_{c₀} + X_{c₂}`. -/
private theorem leeResolutionSplitMap_one (ht : #(D.circlesAt t c) = 2) :
    leeResolutionSplitMap D hst hc R ht 1 =
      PiTensorProduct.singleAlgHom (R := R) (A := fun _ => LeeAlgebra R)
        (.inl (⟦D.crossing c 0⟧ : D.CrossingCircle t)) (LeeAlgebra.leeX R) +
      PiTensorProduct.singleAlgHom (R := R) (A := fun _ => LeeAlgebra R)
        (.inl (⟦D.crossing c 2⟧ : D.CrossingCircle t)) (LeeAlgebra.leeX R) := by
  have hts : ∀ j, j ≠ c → t j = s j := fun j hj => (hst j hj).symm
  have hs1 := D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hts hc.symm ht
  have hab : (.inl (⟦D.crossing c 0⟧ : D.CrossingCircle t) : D.ResolvedCircle t) ≠
      .inl ⟦D.crossing c 2⟧ := fun h =>
    (D.card_circlesAt_eq_two_iff t c).mp ht (Sum.inl.inj h)
  have hfab : D.saddleResolvedCircleMap hts hs1 (.inl ⟦D.crossing c 0⟧) =
      D.saddleResolvedCircleMap hts hs1 (.inl ⟦D.crossing c 2⟧) := by
    simp only [saddleResolvedCircleMap_inl, saddleCircleMap_mk, Sum.inl.injEq]
    exact (D.card_circlesAt_eq_one_iff s c).mp hs1
  exact LeeAlgebra.fiberwiseSplit_one_of_single_pair
    (D.saddleResolvedCircleMap_surjective hts hs1) hab hfab
    (fun x y hxy => (D.saddleResolvedCircleMap_eq_iff hts hs1 x y).mp hxy)

/-- Saddle edge map on Lee circle tensors: merge when two circles of `s` meet `c`, split when two
circles of `t` meet `c`. -/
noncomputable def leeResolutionEdgeMap
    (h : #(D.circlesAt s c) = 2 ∨ #(D.circlesAt t c) = 2) :
    LeeAlgebra.CircleTensor R (D.ResolvedCircle s) →ₗ[R]
      LeeAlgebra.CircleTensor R (D.ResolvedCircle t) :=
  if hs : #(D.circlesAt s c) = 2 then (leeResolutionMergeMap D hst hc R hs).toLinearMap
  else leeResolutionSplitMap D hst hc R (h.resolve_left hs)

theorem leeResolutionEdgeMap_eq_merge
    (h : #(D.circlesAt s c) = 2 ∨ #(D.circlesAt t c) = 2) (hs : #(D.circlesAt s c) = 2) :
    leeResolutionEdgeMap D hst hc R h = (leeResolutionMergeMap D hst hc R hs).toLinearMap :=
  dite_eq_left hs

theorem leeResolutionEdgeMap_eq_split
    (h : #(D.circlesAt s c) = 2 ∨ #(D.circlesAt t c) = 2) (ht : #(D.circlesAt t c) = 2) :
    leeResolutionEdgeMap D hst hc R h = leeResolutionSplitMap D hst hc R ht := by
  have hs1 : #(D.circlesAt s c) = 1 :=
    D.card_circlesAt_eq_one_of_card_circlesAt_eq_two (fun j hj => (hst j hj).symm) hc.symm ht
  have hns : #(D.circlesAt s c) ≠ 2 := by omega
  exact dite_eq_right hns

section Faces

variable {t₁ t₂ u : Fin n → Bool} {c' : Fin n}
  (hst₁ : ∀ j, j ≠ c → s j = t₁ j) (hc₁ : s c ≠ t₁ c)
  (ht₁u : ∀ j, j ≠ c' → t₁ j = u j) (hc₁' : t₁ c' ≠ u c')
  (hst₂ : ∀ j, j ≠ c' → s j = t₂ j) (hc₂ : s c' ≠ t₂ c')
  (ht₂u : ∀ j, j ≠ c → t₂ j = u j) (hc₂' : t₂ c ≠ u c)

private theorem forall_card_one_of_two {a b : Fin n → Bool}
    (hc : #(D.circlesAt b c) = 1) (hc' : #(D.circlesAt b c') = 1)
    (h : ∀ j, j ≠ c → j ≠ c' → a j = b j) : ∀ j, a j ≠ b j → #(D.circlesAt b j) = 1 :=
  fun j hj => by
    by_cases hjc : j = c
    · exact hjc ▸ hc
    by_cases hjc' : j = c'
    · exact hjc' ▸ hc'
    exact absurd (h j hjc hjc') hj

private theorem leeResolutionMerge_comp_merge
    (hs : #(D.circlesAt s c) = 2) (ht₁ : #(D.circlesAt t₁ c') = 2)
    (hs' : #(D.circlesAt s c') = 2) (ht₂ : #(D.circlesAt t₂ c) = 2) :
    (leeResolutionMergeMap D ht₁u hc₁' R ht₁).comp (leeResolutionMergeMap D hst₁ hc₁ R hs) =
      (leeResolutionMergeMap D ht₂u hc₂' R ht₂).comp (leeResolutionMergeMap D hst₂ hc₂ R hs') := by
  simp only [leeResolutionMergeMap, PiTensorProduct.fiberwiseMul_comp]
  congr 1
  exact D.resolvedCircle_funext (by simp) (by simp) (by simp) (by simp)

private theorem leeResolutionSplit_comp_split
    (ht₁ : #(D.circlesAt t₁ c) = 2) (hu : #(D.circlesAt u c') = 2)
    (ht₂ : #(D.circlesAt t₂ c') = 2) (hu' : #(D.circlesAt u c) = 2) :
    leeResolutionSplitMap D ht₁u hc₁' R hu ∘ₗ leeResolutionSplitMap D hst₁ hc₁ R ht₁ =
      leeResolutionSplitMap D ht₂u hc₂' R hu' ∘ₗ leeResolutionSplitMap D hst₂ hc₂ R ht₂ := by
  simp only [leeResolutionSplitMap, LeeAlgebra.fiberwiseSplit_comp]
  congr 1
  exact D.resolvedCircle_funext (by simp) (by simp) (by simp) (by simp)

private theorem leeResolutionSplit_comp_merge_eq_merge_comp_split
    (hs : #(D.circlesAt s c) = 2) (hu : #(D.circlesAt u c') = 2)
    (ht₂ : #(D.circlesAt t₂ c') = 2) (ht₂' : #(D.circlesAt t₂ c) = 2) :
    leeResolutionSplitMap D ht₁u hc₁' R hu ∘ₗ (leeResolutionMergeMap D hst₁ hc₁ R hs).toLinearMap =
      (leeResolutionMergeMap D ht₂u hc₂' R ht₂').toLinearMap ∘ₗ
        leeResolutionSplitMap D hst₂ hc₂ R ht₂ := by
  have hone :
      leeResolutionMergeMap D ht₂u hc₂' R ht₂' (leeResolutionSplitMap D hst₂ hc₂ R ht₂ 1) =
        leeResolutionSplitMap D ht₁u hc₁' R hu 1 := by
    rw [leeResolutionSplitMap_one, leeResolutionSplitMap_one, map_add]
    simp only [leeResolutionMergeMap, PiTensorProduct.fiberwiseMul_singleAlgHom,
      saddleResolvedCircleMap_inl, saddleCircleMap_mk]
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, leeResolutionSplitMap,
    leeResolutionMergeMap] at hone ⊢
  refine LeeAlgebra.fiberwiseSplit_fiberwiseMul_of_comp_eq
    (D.saddleResolvedCircleMap_surjective _ _) ?_ hone x
  exact D.resolvedCircle_funext (by simp) (by simp) (by simp) (by simp)

private theorem leeResolutionSplit_comp_merge_comm
    (hs : #(D.circlesAt s c) = 2) (hu : #(D.circlesAt u c') = 2)
    (hs' : #(D.circlesAt s c') = 2) (hu' : #(D.circlesAt u c) = 2) :
    leeResolutionSplitMap D ht₁u hc₁' R hu ∘ₗ (leeResolutionMergeMap D hst₁ hc₁ R hs).toLinearMap =
      leeResolutionSplitMap D ht₂u hc₂' R hu' ∘ₗ
        (leeResolutionMergeMap D hst₂ hc₂ R hs').toLinearMap := by
  have ht₁c := D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst₁ hc₁ hs
  have ht₁c' := D.card_circlesAt_eq_one_of_card_circlesAt_eq_two
    (fun j hj => (ht₁u j hj).symm) hc₁'.symm hu
  have ht₂c' := D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst₂ hc₂ hs'
  have ht₂c := D.card_circlesAt_eq_one_of_card_circlesAt_eq_two
    (fun j hj => (ht₂u j hj).symm) hc₂'.symm hu'
  have h₁₂ := forall_card_one_of_two D (a := t₁) (b := t₂) ht₂c ht₂c'
    fun j hjc hjc' => by rw [← hst₁ j hjc, hst₂ j hjc']
  have h₂₁ := forall_card_one_of_two D (a := t₂) (b := t₁) ht₁c ht₁c'
    fun j hjc hjc' => by rw [← hst₂ j hjc', hst₁ j hjc]
  let e : D.ResolvedCircle t₁ ≃ D.ResolvedCircle t₂ :=
    { toFun := D.coarseningResolvedCircleMap h₁₂
      invFun := D.coarseningResolvedCircleMap h₂₁
      left_inv := fun C => congrFun (D.resolvedCircle_funext (φ := _ ∘ _) (ψ := id)
        (by simp) (by simp) (by simp) (by simp)) C
      right_inv := fun C => congrFun (D.resolvedCircle_funext (φ := _ ∘ _) (ψ := id)
        (by simp) (by simp) (by simp) (by simp)) C }
  simp only [leeResolutionSplitMap, leeResolutionMergeMap]
  rw [← LeeAlgebra.fiberwiseSplit_comp_fiberwiseMul_equiv_comp (R := R) e]
  congr 2
  · exact D.resolvedCircle_funext (by simp [e]) (by simp) (by simp [e]) (by simp)
  · congr 1
    exact D.resolvedCircle_funext (by simp [e]) (by simp) (by simp [e]) (by simp)

private theorem leeResolutionMerge_comp_split_comm
    (ht₁ : #(D.circlesAt t₁ c) = 2) (ht₁' : #(D.circlesAt t₁ c') = 2)
    (ht₂ : #(D.circlesAt t₂ c') = 2) (ht₂' : #(D.circlesAt t₂ c) = 2) :
    (leeResolutionMergeMap D ht₁u hc₁' R ht₁').toLinearMap ∘ₗ
        leeResolutionSplitMap D hst₁ hc₁ R ht₁ =
      (leeResolutionMergeMap D ht₂u hc₂' R ht₂').toLinearMap ∘ₗ
        leeResolutionSplitMap D hst₂ hc₂ R ht₂ := by
  have huc := D.card_circlesAt_eq_one_of_card_circlesAt_eq_two ht₂u hc₂' ht₂'
  have huc' := D.card_circlesAt_eq_one_of_card_circlesAt_eq_two ht₁u hc₁' ht₁'
  have hsu := forall_card_one_of_two D (a := s) (b := u) huc huc'
    fun j hjc hjc' => (hst₁ j hjc).trans (ht₁u j hjc')
  have hcc' : (⟦D.crossing c 0⟧ : D.CrossingCircle u) = ⟦D.crossing c' 0⟧ := by
    have h := (D.saddleResolvedCircleMap_eq_iff ht₁u huc' (.inl ⟦D.crossing c 0⟧)
      (.inl ⟦D.crossing c 2⟧)).mp (by
        simp only [saddleResolvedCircleMap_inl, saddleCircleMap_mk, Sum.inl.injEq]
        exact (D.card_circlesAt_eq_one_iff u c).mp huc)
    rcases h with h | ⟨h | h, -⟩
    · exact absurd (Sum.inl.inj h) ((D.card_circlesAt_eq_two_iff t₁ c).mp ht₁)
    · simpa only [saddleResolvedCircleMap_inl, saddleCircleMap_mk, Sum.inl.injEq] using
        congrArg (D.saddleResolvedCircleMap ht₁u huc') h
    · have h' := congrArg (D.saddleResolvedCircleMap ht₁u huc') h
      simp only [saddleResolvedCircleMap_inl, saddleCircleMap_mk, Sum.inl.injEq] at h'
      rwa [((D.card_circlesAt_eq_one_iff u c').mp huc').symm] at h'
  have h1 : leeResolutionMergeMap D ht₁u hc₁' R ht₁' (leeResolutionSplitMap D hst₁ hc₁ R ht₁ 1) =
      PiTensorProduct.singleAlgHom (R := R) (A := fun _ => LeeAlgebra R)
        (.inl (⟦D.crossing c 0⟧ : D.CrossingCircle u)) (LeeAlgebra.leeX R) +
      PiTensorProduct.singleAlgHom (R := R) (A := fun _ => LeeAlgebra R)
        (.inl (⟦D.crossing c 0⟧ : D.CrossingCircle u)) (LeeAlgebra.leeX R) := by
    rw [leeResolutionSplitMap_one, map_add]
    simp only [leeResolutionMergeMap, PiTensorProduct.fiberwiseMul_singleAlgHom,
      saddleResolvedCircleMap_inl, saddleCircleMap_mk]
    rw [← (D.card_circlesAt_eq_one_iff u c).mp huc]
  have h2 : leeResolutionMergeMap D ht₂u hc₂' R ht₂' (leeResolutionSplitMap D hst₂ hc₂ R ht₂ 1) =
      PiTensorProduct.singleAlgHom (R := R) (A := fun _ => LeeAlgebra R)
        (.inl (⟦D.crossing c 0⟧ : D.CrossingCircle u)) (LeeAlgebra.leeX R) +
      PiTensorProduct.singleAlgHom (R := R) (A := fun _ => LeeAlgebra R)
        (.inl (⟦D.crossing c 0⟧ : D.CrossingCircle u)) (LeeAlgebra.leeX R) := by
    rw [leeResolutionSplitMap_one, map_add]
    simp only [leeResolutionMergeMap, PiTensorProduct.fiberwiseMul_singleAlgHom,
      saddleResolvedCircleMap_inl, saddleCircleMap_mk]
    rw [← (D.card_circlesAt_eq_one_iff u c').mp huc', ← hcc']
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, leeResolutionSplitMap,
    leeResolutionMergeMap] at h1 h2 ⊢
  rw [LeeAlgebra.fiberwiseMul_fiberwiseSplit (D.saddleResolvedCircleMap_surjective _ _)
      (h := D.coarseningResolvedCircleMap hsu)
      (D.resolvedCircle_funext (by simp) (by simp) (by simp) (by simp)) x,
    LeeAlgebra.fiberwiseMul_fiberwiseSplit (D.saddleResolvedCircleMap_surjective _ _)
      (h := D.coarseningResolvedCircleMap hsu)
      (D.resolvedCircle_funext (by simp) (by simp) (by simp) (by simp)) x,
    h1, h2]

/-- Every square face of Lee resolution edge maps commutes when all four edges are saddles. -/
theorem leeResolutionEdgeMap_comp_comm
    (h₁ : #(D.circlesAt s c) = 2 ∨ #(D.circlesAt t₁ c) = 2)
    (h₁' : #(D.circlesAt t₁ c') = 2 ∨ #(D.circlesAt u c') = 2)
    (h₂ : #(D.circlesAt s c') = 2 ∨ #(D.circlesAt t₂ c') = 2)
    (h₂' : #(D.circlesAt t₂ c) = 2 ∨ #(D.circlesAt u c) = 2) :
    leeResolutionEdgeMap D ht₁u hc₁' R h₁' ∘ₗ leeResolutionEdgeMap D hst₁ hc₁ R h₁ =
      leeResolutionEdgeMap D ht₂u hc₂' R h₂' ∘ₗ leeResolutionEdgeMap D hst₂ hc₂ R h₂ := by
  have hcnt := D.card_resolvedCircle_of_saddle hst₁ hc₁ h₁
  have hcnt' := D.card_resolvedCircle_of_saddle ht₁u hc₁' h₁'
  have hcnt₂ := D.card_resolvedCircle_of_saddle hst₂ hc₂ h₂
  have hcnt₂' := D.card_resolvedCircle_of_saddle ht₂u hc₂' h₂'
  rcases hcnt with ⟨a₁, ha₁⟩ | ⟨a₁, ha₁⟩ <;>
    rcases hcnt' with ⟨a₁', ha₁'⟩ | ⟨a₁', ha₁'⟩ <;>
    rcases hcnt₂ with ⟨a₂, ha₂⟩ | ⟨a₂, ha₂⟩ <;>
    rcases hcnt₂' with ⟨a₂', ha₂'⟩ | ⟨a₂', ha₂'⟩
  · rw [leeResolutionEdgeMap_eq_merge D hst₁ hc₁ R h₁ a₁,
      leeResolutionEdgeMap_eq_merge D ht₁u hc₁' R h₁' a₁',
      leeResolutionEdgeMap_eq_merge D hst₂ hc₂ R h₂ a₂,
      leeResolutionEdgeMap_eq_merge D ht₂u hc₂' R h₂' a₂',
      ← AlgHom.comp_toLinearMap, ← AlgHom.comp_toLinearMap,
      leeResolutionMerge_comp_merge D R hst₁ hc₁ ht₁u hc₁' hst₂ hc₂ ht₂u hc₂' a₁ a₁' a₂ a₂']
  · omega
  · omega
  · omega
  · omega
  · rw [leeResolutionEdgeMap_eq_merge D hst₁ hc₁ R h₁ a₁,
      leeResolutionEdgeMap_eq_split D ht₁u hc₁' R h₁' a₁',
      leeResolutionEdgeMap_eq_merge D hst₂ hc₂ R h₂ a₂,
      leeResolutionEdgeMap_eq_split D ht₂u hc₂' R h₂' a₂']
    exact leeResolutionSplit_comp_merge_comm D R hst₁ hc₁ ht₁u hc₁' hst₂ hc₂ ht₂u hc₂' a₁ a₁' a₂ a₂'
  · rw [leeResolutionEdgeMap_eq_merge D hst₁ hc₁ R h₁ a₁,
      leeResolutionEdgeMap_eq_split D ht₁u hc₁' R h₁' a₁',
      leeResolutionEdgeMap_eq_split D hst₂ hc₂ R h₂ a₂,
      leeResolutionEdgeMap_eq_merge D ht₂u hc₂' R h₂' a₂']
    exact leeResolutionSplit_comp_merge_eq_merge_comp_split D R hst₁ hc₁ ht₁u hc₁' hst₂ hc₂ ht₂u
      hc₂' a₁ a₁' a₂ a₂'
  · omega
  · omega
  · rw [leeResolutionEdgeMap_eq_split D hst₁ hc₁ R h₁ a₁,
      leeResolutionEdgeMap_eq_merge D ht₁u hc₁' R h₁' a₁',
      leeResolutionEdgeMap_eq_merge D hst₂ hc₂ R h₂ a₂,
      leeResolutionEdgeMap_eq_split D ht₂u hc₂' R h₂' a₂']
    exact (leeResolutionSplit_comp_merge_eq_merge_comp_split D R hst₂ hc₂ ht₂u hc₂' hst₁ hc₁ ht₁u
      hc₁' a₂ a₂' a₁ a₁').symm
  · rw [leeResolutionEdgeMap_eq_split D hst₁ hc₁ R h₁ a₁,
      leeResolutionEdgeMap_eq_merge D ht₁u hc₁' R h₁' a₁',
      leeResolutionEdgeMap_eq_split D hst₂ hc₂ R h₂ a₂,
      leeResolutionEdgeMap_eq_merge D ht₂u hc₂' R h₂' a₂']
    exact leeResolutionMerge_comp_split_comm D R hst₁ hc₁ ht₁u hc₁' hst₂ hc₂ ht₂u hc₂' a₁ a₁' a₂ a₂'
  · omega
  · omega
  · omega
  · omega
  · rw [leeResolutionEdgeMap_eq_split D hst₁ hc₁ R h₁ a₁,
      leeResolutionEdgeMap_eq_split D ht₁u hc₁' R h₁' a₁',
      leeResolutionEdgeMap_eq_split D hst₂ hc₂ R h₂ a₂,
      leeResolutionEdgeMap_eq_split D ht₂u hc₂' R h₂' a₂']
    exact leeResolutionSplit_comp_split D R hst₁ hc₁ ht₁u hc₁' hst₂ hc₂ ht₂u hc₂' a₁ a₁' a₂ a₂'

end Faces

section StandardComplex

variable (hD : D.IsPlanar)

theorem cubeState_eq_of_insert {S T : Finset (Fin n)} {a : Fin n}
    (hins : insert a S = T) :
    ∀ j, j ≠ a → cubeState S j = cubeState T j := fun j hja => by
  simp only [cubeState_apply, ← hins, Finset.mem_insert, hja, false_or]

theorem cubeState_ne_of_insert {S T : Finset (Fin n)} {a : Fin n}
    (haS : a ∉ S) (hins : insert a S = T) :
    cubeState S a ≠ cubeState T a := by
  have haT : a ∈ T := by rw [← hins]; exact Finset.mem_insert_self a S
  simp [cubeState_apply, haS, haT]

private abbrev leeCubeVertex (S : Finset (Fin n)) : ModuleCat.{u} R :=
  ModuleCat.of R (LeeAlgebra.CircleTensor R (D.ResolvedCircle (cubeState S)))

private noncomputable def leeCubeEdgeCrossing {S T : Finset (Fin n)} (h : S ⋖ T) : Fin n :=
  (Finset.covBy_iff_exists_insert.mp h).choose

private theorem leeCubeEdgeCrossing_notMem {S T : Finset (Fin n)} (h : S ⋖ T) :
    leeCubeEdgeCrossing h ∉ S :=
  (Finset.covBy_iff_exists_insert.mp h).choose_spec.left

private theorem leeCubeEdgeCrossing_insert {S T : Finset (Fin n)} (h : S ⋖ T) :
    insert (leeCubeEdgeCrossing h) S = T :=
  (Finset.covBy_iff_exists_insert.mp h).choose_spec.right

private theorem leeCubeEdgeCrossing_mem {S T : Finset (Fin n)} (h : S ⋖ T) :
    leeCubeEdgeCrossing h ∈ T :=
  (Finset.ext_iff.mp (leeCubeEdgeCrossing_insert h) (leeCubeEdgeCrossing h)).mp
    (Finset.mem_insert_self _ _)

private noncomputable def leeCubeEdge {S T : Finset (Fin n)} (h : S ⋖ T) :
    leeCubeVertex D R S ⟶ leeCubeVertex D R T :=
  let hst := cubeState_eq_of_insert (leeCubeEdgeCrossing_insert h)
  let hc := cubeState_ne_of_insert (leeCubeEdgeCrossing_notMem h) (leeCubeEdgeCrossing_insert h)
  ModuleCat.ofHom (leeResolutionEdgeMap D hst hc R
    (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc))

private theorem leeCubeEdge_eq {S T : Finset (Fin n)} (h : S ⋖ T) {a : Fin n}
    (haS : a ∉ S) (hins : insert a S = T) :
    leeCubeEdge D R hD h =
      ModuleCat.ofHom (leeResolutionEdgeMap D
        (cubeState_eq_of_insert hins) (cubeState_ne_of_insert haS hins) R
        (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two
          (cubeState_eq_of_insert hins) (cubeState_ne_of_insert haS hins))) := by
  have ha : leeCubeEdgeCrossing h = a := by
    have hmem : leeCubeEdgeCrossing h ∈ insert a S := hins.symm ▸ leeCubeEdgeCrossing_mem h
    rcases Finset.mem_insert.mp hmem with rfl | hS
    · rfl
    · exact absurd hS (leeCubeEdgeCrossing_notMem h)
  dsimp only [leeCubeEdge]
  have hcon : ∀ (b : Fin n) (hb : b = a)
      (hst₁ : ∀ j, j ≠ b → cubeState S j = cubeState T j)
      (hc₁ : cubeState S b ≠ cubeState T b)
      (hst₂ : ∀ j, j ≠ a → cubeState S j = cubeState T j)
      (hc₂ : cubeState S a ≠ cubeState T a)
      (h1 : #(D.circlesAt (cubeState S) b) = 2 ∨ #(D.circlesAt (cubeState T) b) = 2)
      (h2 : #(D.circlesAt (cubeState S) a) = 2 ∨ #(D.circlesAt (cubeState T) a) = 2),
      leeResolutionEdgeMap D hst₁ hc₁ R h1 = leeResolutionEdgeMap D hst₂ hc₂ R h2 := by
    rintro b rfl hst₁ hc₁ hst₂ hc₂ h1 h2; rfl
  exact congrArg ModuleCat.ofHom (hcon _ ha _ _ _ _ _ _)

/-- **The standard `{1, X}`-basis Lee cube of resolutions** of a planar `TauCeti.PDCode n` over
any commutative ring `R`. Vertex `S` is `⨂_{C : D.ResolvedCircle (cubeState S)} R[X]/(X^2 - 1)`
and each edge `S → S ∪ {a}` acts by the Lee Frobenius merge or split map at crossing `a`. -/
noncomputable def leeResolutionCube : Finset (Fin n) ⥤ ModuleCat.{u} R :=
  Functor.ofCubeEdges (X := leeCubeVertex D R)
    (fun _ _ h => leeCubeEdge D R hD h)
    (fun {S T₁ T₂ U} h₁ h₁' h₂ h₂' => by
      have ha₁ : leeCubeEdgeCrossing h₁ ∉ S := leeCubeEdgeCrossing_notMem h₁
      have hT₁ : insert (leeCubeEdgeCrossing h₁) S = T₁ := leeCubeEdgeCrossing_insert h₁
      have ha₁' : leeCubeEdgeCrossing h₁' ∉ T₁ := leeCubeEdgeCrossing_notMem h₁'
      have hU₁ : insert (leeCubeEdgeCrossing h₁') T₁ = U := leeCubeEdgeCrossing_insert h₁'
      have ha₂ : leeCubeEdgeCrossing h₂ ∉ S := leeCubeEdgeCrossing_notMem h₂
      have hT₂ : insert (leeCubeEdgeCrossing h₂) S = T₂ := leeCubeEdgeCrossing_insert h₂
      have ha₂' : leeCubeEdgeCrossing h₂' ∉ T₂ := leeCubeEdgeCrossing_notMem h₂'
      have hU₂ : insert (leeCubeEdgeCrossing h₂') T₂ = U := leeCubeEdgeCrossing_insert h₂'
      by_cases hT : T₁ = T₂
      · subst hT
        have h12 : leeCubeEdge D R hD h₁ = leeCubeEdge D R hD h₂ := rfl
        have h12' : leeCubeEdge D R hD h₁' = leeCubeEdge D R hD h₂' := rfl
        rw [h12, h12']
      · have hc₁_eq : leeCubeEdgeCrossing h₁ = leeCubeEdgeCrossing h₂' := by
          have hmem : leeCubeEdgeCrossing h₁ ∈ insert (leeCubeEdgeCrossing h₂') T₂ :=
            hU₂.symm ▸ hU₁ ▸ Finset.mem_insert_of_mem (leeCubeEdgeCrossing_mem h₁)
          rcases Finset.mem_insert.mp hmem with h | h
          · exact h
          · exfalso
            have h' : leeCubeEdgeCrossing h₁ ∈ insert (leeCubeEdgeCrossing h₂) S := hT₂.symm ▸ h
            rcases Finset.mem_insert.mp h' with h12 | hS
            · exact hT (by rw [← hT₁, ← hT₂, h12])
            · exact ha₁ hS
        have hc₂_eq : leeCubeEdgeCrossing h₂ = leeCubeEdgeCrossing h₁' := by
          have hmem : leeCubeEdgeCrossing h₂ ∈ insert (leeCubeEdgeCrossing h₁') T₁ :=
            hU₁.symm ▸ hU₂ ▸ Finset.mem_insert_of_mem (leeCubeEdgeCrossing_mem h₂)
          rcases Finset.mem_insert.mp hmem with h | h
          · exact h
          · exfalso
            have h' : leeCubeEdgeCrossing h₂ ∈ insert (leeCubeEdgeCrossing h₁) S := hT₁.symm ▸ h
            rcases Finset.mem_insert.mp h' with h21 | hS
            · exact hT (by rw [← hT₁, ← hT₂, h21])
            · exact ha₂ hS
        rw [leeCubeEdge_eq D R hD h₁ ha₁ hT₁,
          leeCubeEdge_eq D R hD h₁' (hc₂_eq ▸ ha₁') (hc₂_eq ▸ hU₁),
          leeCubeEdge_eq D R hD h₂ ha₂ hT₂,
          leeCubeEdge_eq D R hD h₂' (hc₁_eq ▸ ha₂') (hc₁_eq ▸ hU₂)]
        apply ModuleCat.hom_ext
        let hst₁ := cubeState_eq_of_insert hT₁
        let hc₁ := cubeState_ne_of_insert ha₁ hT₁
        let ht₁u := cubeState_eq_of_insert (hc₂_eq ▸ hU₁)
        let hc₁' := cubeState_ne_of_insert (hc₂_eq ▸ ha₁') (hc₂_eq ▸ hU₁)
        let hst₂ := cubeState_eq_of_insert hT₂
        let hc₂ := cubeState_ne_of_insert ha₂ hT₂
        let ht₂u := cubeState_eq_of_insert (hc₁_eq ▸ hU₂)
        let hc₂' := cubeState_ne_of_insert (hc₁_eq ▸ ha₂') (hc₁_eq ▸ hU₂)
        exact leeResolutionEdgeMap_comp_comm D R hst₁ hc₁ ht₁u hc₁' hst₂ hc₂ ht₂u hc₂'
          (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst₁ hc₁)
          (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two ht₁u hc₁')
          (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst₂ hc₂)
          (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two ht₂u hc₂'))

theorem leeResolutionCube_obj (S : Finset (Fin n)) :
    (leeResolutionCube D R hD).obj S =
      ModuleCat.of R (LeeAlgebra.CircleTensor R (D.ResolvedCircle (cubeState S))) := by rfl

theorem leeResolutionCube_map_insert {S : Finset (Fin n)} {a : Fin n} (ha : a ∉ S) :
    (leeResolutionCube D R hD).map (homOfLE (S.subset_insert a)) =
      eqToHom (leeResolutionCube_obj D R hD S) ≫
        ModuleCat.ofHom (leeResolutionEdgeMap D
          (cubeState_eq_of_insert (T := insert a S) rfl) (cubeState_ne_of_insert ha rfl) R
          (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two
            (cubeState_eq_of_insert (T := insert a S) rfl) (cubeState_ne_of_insert ha rfl))) ≫
        eqToHom (leeResolutionCube_obj D R hD (insert a S)).symm := by
  have hcov : S ⋖ insert a S := Finset.covBy_iff_exists_insert.mpr ⟨a, ha, rfl⟩
  have h1 : (leeResolutionCube D R hD).map (homOfLE (S.subset_insert a)) =
      leeCubeEdge D R hD hcov :=
    Functor.ofCubeEdges_map_of_covBy _ _ (homOfLE (S.subset_insert a)) hcov
  have h2 := leeCubeEdge_eq D R hD hcov ha rfl
  have h3 : eqToHom (leeResolutionCube_obj D R hD S) ≫
      ModuleCat.ofHom (leeResolutionEdgeMap D
        (cubeState_eq_of_insert (T := insert a S) rfl) (cubeState_ne_of_insert ha rfl) R
        (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two
          (cubeState_eq_of_insert (T := insert a S) rfl) (cubeState_ne_of_insert ha rfl))) ≫
      eqToHom (leeResolutionCube_obj D R hD (insert a S)).symm =
      ModuleCat.ofHom (leeResolutionEdgeMap D
        (cubeState_eq_of_insert (T := insert a S) rfl) (cubeState_ne_of_insert ha rfl) R
        (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two
          (cubeState_eq_of_insert (T := insert a S) rfl) (cubeState_ne_of_insert ha rfl))) := by
    -- Unfold `eqToHom rfl` on `leeResolutionCube_obj` to identity morphisms.
    change 𝟙 (leeCubeVertex D R S) ≫ _ ≫ 𝟙 (leeCubeVertex D R (insert a S)) = _
    rw [Category.id_comp, Category.comp_id]
  exact (h1.trans h2).trans h3.symm

end StandardComplex

end LeeCube

section StandardLeeDef

variable {n : ℕ} (D : OrientedPDCode n) (hD : D.toPDCode.IsPlanar) (R : Type u) [CommRing R]

/-- **The standard `{1, X}`-basis Lee cochain complex** of a planar oriented PD-code `D` over
any commutative ring `R`, directly parallel to `TauCeti.OrientedPDCode.khovanovComplex`:
vertex `S` sits in cochain degree `#S - D.negativeCrossingCount` and the differential carries
the ordered cube sign `(-1) ^ #{b ∈ S | b < a}` on the Lee Frobenius saddle adding `a`. -/
noncomputable def standardLeeComplex : CochainComplex (ModuleCat.{u} R) ℤ :=
  ((ComplexShape.embeddingUp'Add (1 : ℤ) D.negativeCrossingCount).restrictionFunctor
    (ModuleCat.{u} R)).obj ((leeResolutionCube D.toPDCode R hD).cubeComplex)

/-- The degree-`d` standard Lee homology of a planar oriented PD-code `D` over `R`. -/
noncomputable abbrev standardLeeHomology (d : ℤ) : ModuleCat.{u} R :=
  (standardLeeComplex D hD R).homology d

theorem standardLeeComplex_X (d : ℤ) :
    (standardLeeComplex D hD R).X d =
      (leeResolutionCube D.toPDCode R hD).cubeComplex.X (d + D.negativeCrossingCount) := by rfl

theorem standardLeeComplex_d (d₁ d₂ : ℤ) :
    (standardLeeComplex D hD R).d d₁ d₂ =
      eqToHom (standardLeeComplex_X D hD R d₁) ≫
        (leeResolutionCube D.toPDCode R hD).cubeComplex.d
          (d₁ + D.negativeCrossingCount) (d₂ + D.negativeCrossingCount) ≫
        eqToHom (standardLeeComplex_X D hD R d₂).symm := by
  let C := (leeResolutionCube D.toPDCode R hD).cubeComplex
  -- Unfold `standardLeeComplex` restriction differential and `standardLeeComplex_X` (`rfl`).
  change C.d (d₁ + D.negativeCrossingCount) (d₂ + D.negativeCrossingCount) =
    eqToHom rfl ≫ C.d (d₁ + D.negativeCrossingCount) (d₂ + D.negativeCrossingCount) ≫ eqToHom rfl
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

end StandardLeeDef

end Papers.arxiv_math_0606542
