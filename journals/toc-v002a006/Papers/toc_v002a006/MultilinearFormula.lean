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

public import Papers.toc_v002a006.Defs

import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Syntactic Multilinearity and Partial-Derivatives Matrix Rank Bounds

This module formalizes Section 2 (Proposition 2.1) and Sections 3.1–3.2 (Propositions 3.1, 3.2
and Lemma 3.3) of Ran Raz, *Separation of Multilinear Circuit and Formula Size* (Theory of
Computing 2(6):121–135, 2006, `doi:10.4086/toc.2006.v002a006`).

## Main results

* `Papers.toc_v002a006.proposition_2_1`: every multilinear arithmetic formula over a field can
  be transformed into a syntactic multilinear formula of the exact same node count computing the
  same polynomial.
* `Papers.toc_v002a006.proposition_3_1`: additivity of the partial-derivatives matrix
  `M_{f₁ + f₂} = M_{f₁} + M_{f₂}`.
* `Papers.toc_v002a006.proposition_3_2`: rank multiplicativity
  `Rank(M_{f₁ · f₂}) = Rank(M_{f₁}) · Rank(M_{f₂})` for polynomials on disjoint variable sets.
* `Papers.toc_v002a006.exists_central_path`: every arithmetic formula has a central leaf-to-root
  path.
* `Papers.toc_v002a006.lemma_3_3`: every `k`-weak syntactic multilinear formula `Φ` satisfies
  `Rank(M_Φ) ≤ |Φ| · 2^(m - k / 2)`.
-/

public section

open scoped Kronecker

namespace Papers.toc_v002a006

open Cslib.Circuits MvPolynomial

/-! ### Section 2: Syntactic multilinear normalization (Proposition 2.1) -/

section Proposition2_1

variable {F : Type*} {n : ℕ}

/-- Replace every input leaf `input i` with `i ∉ S` by the constant `0`. -/
private def formulaReplaceZero [Zero F] (S : Finset (Fin n)) :
    Formula (arithSignature F) n → Formula (arithSignature F) n
  | .input i => if i ∈ S then .input i else .gate (.const 0) Fin.elim0
  | .gate .add args => .gate .add fun j => formulaReplaceZero S (args j)
  | .gate .mul args => .gate .mul fun j => formulaReplaceZero S (args j)
  | .gate (.const c) _ => .gate (.const c) Fin.elim0

private theorem nodeCount_formulaReplaceZero [Zero F] (S : Finset (Fin n))
    (Φ : Formula (arithSignature F) n) :
    (formulaReplaceZero S Φ).nodeCount = Φ.nodeCount := by
  induction Φ with
  | input i =>
    dsimp [formulaReplaceZero]
    split_ifs <;> simp
  | gate op args ih =>
    cases op with
    | add => simp [formulaReplaceZero, Fin.sum_univ_two, ih]
    | mul => simp [formulaReplaceZero, Fin.sum_univ_two, ih]
    | const c => simp [formulaReplaceZero]

private theorem formulaVars_formulaReplaceZero [Zero F] (S : Finset (Fin n))
    (Φ : Formula (arithSignature F) n) :
    formulaVars (formulaReplaceZero S Φ) = formulaVars Φ ∩ S := by
  classical
  induction Φ with
  | input i =>
    dsimp [formulaReplaceZero]
    split_ifs with h <;> simp [h]
  | gate op args ih =>
    cases op with
    | add => simp [formulaReplaceZero, ih, Finset.union_inter_distrib_right]
    | mul => simp [formulaReplaceZero, ih, Finset.union_inter_distrib_right]
    | const c => simp [formulaReplaceZero]

private theorem formulaIsSyntacticMultilinear_formulaReplaceZero [Zero F] (S : Finset (Fin n))
    {Φ : Formula (arithSignature F) n} (h : FormulaIsSyntacticMultilinear Φ) :
    FormulaIsSyntacticMultilinear (formulaReplaceZero S Φ) := by
  induction Φ with
  | input i =>
    dsimp [formulaReplaceZero]
    split_ifs <;> trivial
  | gate op args ih =>
    cases op with
    | const c => trivial
    | add => exact fun j => ih j (h j)
    | mul =>
      refine ⟨?_, fun j => ih j (h.2 j)⟩
      rw [formulaVars_formulaReplaceZero, formulaVars_formulaReplaceZero]
      exact h.1.mono Finset.inter_subset_left Finset.inter_subset_left

private theorem formulaPoly_formulaReplaceZero [CommSemiring F] (S : Finset (Fin n))
    (Φ : Formula (arithSignature F) n) :
    formulaPoly (formulaReplaceZero S Φ) =
      MvPolynomial.aeval (fun i => if i ∈ S then (X i : MvPolynomial (Fin n) F) else 0)
        (formulaPoly Φ) := by
  induction Φ with
  | input i =>
    dsimp [formulaReplaceZero]
    split_ifs with h <;> simp [h]
  | gate op args ih =>
    cases op with
    | add => simp [formulaReplaceZero, ih, map_add]
    | mul => simp [formulaReplaceZero, ih, map_mul]
    | const c => simp [formulaReplaceZero]

private theorem formulaPoly_formulaReplaceZero_eq [CommSemiring F] {S : Finset (Fin n)}
    {Φ : Formula (arithSignature F) n} (hsub : (formulaPoly Φ).vars ⊆ S) :
    formulaPoly (formulaReplaceZero S Φ) = formulaPoly Φ := by
  rw [formulaPoly_formulaReplaceZero]
  have hEq : aeval (fun i => if i ∈ S then (X i : MvPolynomial (Fin n) F) else 0)
      (formulaPoly Φ) = aeval (X (R := F)) (formulaPoly Φ) := by
    apply eval₂Hom_congr' rfl _ rfl
    intro i hi _
    simp [hsub hi]
  rw [hEq, aeval_X_left_apply]

/-- Strengthened structural normalization for Proposition 2.1: also guarantees
`formulaVars Φ' ⊆ (formulaPoly Φ).vars`. -/
private theorem exists_syntactic_multilinear_strong [Field F]
    (Φ : Formula (arithSignature F) n) (hΦ : FormulaIsMultilinear Φ) :
    ∃ Φ' : Formula (arithSignature F) n,
      FormulaIsSyntacticMultilinear Φ' ∧
      Φ'.nodeCount = Φ.nodeCount ∧
      formulaPoly Φ' = formulaPoly Φ ∧
      formulaVars Φ' ⊆ (formulaPoly Φ).vars := by
  classical
  induction Φ with
  | input i =>
    refine ⟨.input i, trivial, rfl, rfl, ?_⟩
    simp [vars_X]
  | gate op args ih =>
    cases op with
    | const c =>
      refine ⟨.gate (.const c) Fin.elim0, trivial, by simp, ?_, by simp⟩
      rw [formulaPoly_const, formulaPoly_const]
    | add =>
      obtain ⟨f₀, hs₀, hc₀, hp₀, hv₀⟩ := ih 0 (hΦ.2 0)
      obtain ⟨f₁, hs₁, hc₁, hp₁, hv₁⟩ := ih 1 (hΦ.2 1)
      let Ψ : Formula (arithSignature F) n := .gate .add ![f₀, f₁]
      have hΨ_syn : FormulaIsSyntacticMultilinear Ψ := fun j => by
        fin_cases j <;> assumption
      have hΨ_cnt : Ψ.nodeCount = (Formula.gate (σ := arithSignature F) .add args).nodeCount := by
        simp [Ψ, Fin.sum_univ_two, hc₀, hc₁]
      have hΨ_poly : formulaPoly Ψ = formulaPoly (.gate .add args) := by
        simp [Ψ, hp₀, hp₁]
      let Φ' := formulaReplaceZero (formulaPoly (.gate .add args)).vars Ψ
      refine ⟨Φ', formulaIsSyntacticMultilinear_formulaReplaceZero _ hΨ_syn, ?_, ?_, ?_⟩
      · rw [nodeCount_formulaReplaceZero, hΨ_cnt]
      · rw [formulaPoly_formulaReplaceZero_eq (hΨ_poly ▸ Finset.Subset.rfl), hΨ_poly]
      · rw [formulaVars_formulaReplaceZero]
        exact Finset.inter_subset_right
    | mul =>
      obtain ⟨f₀, hs₀, hc₀, hp₀, hv₀⟩ := ih 0 (hΦ.2 0)
      obtain ⟨f₁, hs₁, hc₁, hp₁, hv₁⟩ := ih 1 (hΦ.2 1)
      have hmul_ml : IsMultilinearPoly (formulaPoly (args 0) * formulaPoly (args 1)) := by
        have h1 := hΦ.1
        rwa [formulaPoly_mul] at h1
      have hdisj_poly : Disjoint (formulaPoly (args 0)).vars (formulaPoly (args 1)).vars :=
        IsMultilinearPoly.disjoint_vars_of_mul hmul_ml
      have hdisj : Disjoint (formulaVars f₀) (formulaVars f₁) := hdisj_poly.mono hv₀ hv₁
      let Ψ : Formula (arithSignature F) n := .gate .mul ![f₀, f₁]
      have hΨ_syn : FormulaIsSyntacticMultilinear Ψ := ⟨hdisj, fun j => by
        fin_cases j <;> assumption⟩
      have hΨ_cnt : Ψ.nodeCount = (Formula.gate (σ := arithSignature F) .mul args).nodeCount := by
        simp [Ψ, Fin.sum_univ_two, hc₀, hc₁]
      have hΨ_poly : formulaPoly Ψ = formulaPoly (.gate .mul args) := by
        simp [Ψ, hp₀, hp₁]
      let Φ' := formulaReplaceZero (formulaPoly (.gate .mul args)).vars Ψ
      refine ⟨Φ', formulaIsSyntacticMultilinear_formulaReplaceZero _ hΨ_syn, ?_, ?_, ?_⟩
      · rw [nodeCount_formulaReplaceZero, hΨ_cnt]
      · rw [formulaPoly_formulaReplaceZero_eq (hΨ_poly ▸ Finset.Subset.rfl), hΨ_poly]
      · rw [formulaVars_formulaReplaceZero]
        exact Finset.inter_subset_right

/-- **Proposition 2.1 ([7])**: For any multilinear arithmetic formula `Φ` over a field `F`, there
exists a syntactic multilinear formula `Φ'` of the same size (`nodeCount`) computing the same
polynomial. -/
theorem proposition_2_1 [Field F] {Φ : Formula (arithSignature F) n}
    (hΦ : FormulaIsMultilinear Φ) :
    ∃ Φ' : Formula (arithSignature F) n,
      FormulaIsSyntacticMultilinear Φ' ∧
      Φ'.nodeCount = Φ.nodeCount ∧
      formulaPoly Φ' = formulaPoly Φ := by
  obtain ⟨Φ', hsyn, hcnt, hpoly, _⟩ := exists_syntactic_multilinear_strong Φ hΦ
  exact ⟨Φ', hsyn, hcnt, hpoly⟩

end Proposition2_1

/-! ### Section 3.1: Properties of the partial-derivatives matrix -/

section PartialDerivMatrixProps

/-- **Proposition 3.1**: The partial-derivatives matrix is additive:
`M_{f₁ + f₂} = M_{f₁} + M_{f₂}`. -/
theorem proposition_3_1 {α β R : Type*} [CommSemiring R]
    (f₁ f₂ : MvPolynomial (α ⊕ β) R) :
    partialDerivMatrix (f₁ + f₂) = partialDerivMatrix f₁ + partialDerivMatrix f₂ := by
  ext S T
  simp

/-- The restricted partial-derivatives matrix indexed by subsets of `Y ⊆ α` and `Z ⊆ β`. -/
private noncomputable def restrictedPDM {α β R : Type*} [CommSemiring R]
    (Y : Finset α) (Z : Finset β) (f : MvPolynomial (α ⊕ β) R) :
    Matrix {S : Finset α // S ⊆ Y} {T : Finset β // T ⊆ Z} R :=
  Matrix.of fun S T => f.coeff (sumMonomial S.1 T.1)

/-- If `f.vars ⊆ Y.image inl ∪ Z.image inr`, then `f.coeff (sumMonomial S T) = 0` unless
`S ⊆ Y` and `T ⊆ Z`. -/
private theorem coeff_sumMonomial_eq_zero_of_not_subset {α β R : Type*}
    [DecidableEq α] [DecidableEq β] [CommSemiring R]
    {Y : Finset α} {Z : Finset β} {f : MvPolynomial (α ⊕ β) R}
    (hf : f.vars ⊆ Y.image Sum.inl ∪ Z.image Sum.inr)
    {S : Finset α} {T : Finset β} (hnot : ¬ (S ⊆ Y ∧ T ⊆ Z)) :
    f.coeff (sumMonomial S T) = 0 := by
  by_contra hne
  have hmem : sumMonomial S T ∈ f.support := mem_support_iff.mpr hne
  apply hnot
  refine ⟨fun i hi => ?_, fun j hj => ?_⟩
  · have h1 : sumMonomial S T (.inl i) ≠ 0 := by
      rw [sumMonomial_inl, ite_eq_left hi]; exact one_ne_zero
    have hv := hf (mem_vars_of_mem_support_of_ne_zero hmem h1)
    simp only [Finset.mem_union, Finset.mem_image, Sum.inl.injEq, reduceCtorEq, and_false,
      exists_false, or_false] at hv
    obtain ⟨i', hi', rfl⟩ := hv
    exact hi'
  · have h1 : sumMonomial S T (.inr j) ≠ 0 := by
      rw [sumMonomial_inr, ite_eq_left hj]; exact one_ne_zero
    have hv := hf (mem_vars_of_mem_support_of_ne_zero hmem h1)
    simp only [Finset.mem_union, Finset.mem_image, reduceCtorEq, and_false, exists_false,
      Sum.inr.injEq, false_or] at hv
    obtain ⟨j', hj', rfl⟩ := hv
    exact hj'

/-- Zero-padding rank invariance: restricting `partialDerivMatrix f` to subsets of `Y` and `Z`
preserves matrix rank whenever `f.vars ⊆ Y.image inl ∪ Z.image inr`. -/
private theorem rank_partialDerivMatrix_eq_restricted {α β F : Type*}
    [Finite α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Field F] {Y : Finset α} {Z : Finset β} {f : MvPolynomial (α ⊕ β) F}
    (hf : f.vars ⊆ Y.image Sum.inl ∪ Z.image Sum.inr) :
    (partialDerivMatrix f).rank = (restrictedPDM Y Z f).rank := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  refine le_antisymm ?_ ?_
  · let P : Matrix (Finset α) {S : Finset α // S ⊆ Y} F :=
      Matrix.of fun S S' => if S = S'.1 then 1 else 0
    let Q : Matrix {T : Finset β // T ⊆ Z} (Finset β) F :=
      Matrix.of fun T' T => if T'.1 = T then 1 else 0
    have hfac : partialDerivMatrix f = P * restrictedPDM Y Z f * Q := by
      ext S T
      rw [Matrix.mul_apply]
      by_cases hT : T ⊆ Z
      · rw [Finset.sum_eq_single (⟨T, hT⟩ : {T' : Finset β // T' ⊆ Z})]
        · simp only [Q, Matrix.of_apply, ↓reduceIte, mul_one, Matrix.mul_apply]
          by_cases hS : S ⊆ Y
          · rw [Finset.sum_eq_single (⟨S, hS⟩ : {S' : Finset α // S' ⊆ Y})]
            · simp [P, restrictedPDM]
            · intro S' _ hne
              have : S ≠ S'.1 := fun h => hne (Subtype.ext h.symm)
              simp [P, this]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Finset.sum_eq_zero]
            · exact coeff_sumMonomial_eq_zero_of_not_subset hf (fun h => hS h.1)
            · intro S' _
              have : S ≠ S'.1 := fun h => hS (h ▸ S'.2)
              simp [P, this]
        · intro T' _ hne
          have : T'.1 ≠ T := fun h => hne (Subtype.ext h)
          simp [Q, this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero]
        · exact coeff_sumMonomial_eq_zero_of_not_subset hf (fun h => hT h.2)
        · intro T' _
          have : T'.1 ≠ T := fun h => hT (h ▸ T'.2)
          simp [Q, this]
    rw [hfac]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · have hsub : restrictedPDM Y Z f = (partialDerivMatrix f).submatrix Subtype.val Subtype.val :=
      rfl
    rw [hsub]
    exact Matrix.rank_submatrix_le _ _ _

/-- Rank bound from support size: if `f.vars ⊆ Y.image inl ∪ Z.image inr`, then
`Rank(M_f) ≤ 2 ^ min |Y| |Z|`. -/
theorem rank_partialDerivMatrix_le_two_pow_min {α β F : Type*}
    [Finite α] [Fintype β] [DecidableEq α] [DecidableEq β] [Field F]
    {Y : Finset α} {Z : Finset β} {f : MvPolynomial (α ⊕ β) F}
    (hf : f.vars ⊆ Y.image Sum.inl ∪ Z.image Sum.inr) :
    (partialDerivMatrix f).rank ≤ 2 ^ min Y.card Z.card := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [rank_partialDerivMatrix_eq_restricted hf]
  have hcardY : Fintype.card {S : Finset α // S ⊆ Y} = 2 ^ Y.card := by
    rw [← Finset.card_powerset Y]
    refine Fintype.card_of_subtype Y.powerset (fun S => Finset.mem_powerset)
  have hcardZ : Fintype.card {T : Finset β // T ⊆ Z} = 2 ^ Z.card := by
    rw [← Finset.card_powerset Z]
    refine Fintype.card_of_subtype Z.powerset (fun T => Finset.mem_powerset)
  rcases le_total Y.card Z.card with h | h
  · rw [min_eq_left h, ← hcardY]
    exact Matrix.rank_le_card_height _
  · rw [min_eq_right h, ← hcardZ]
    exact Matrix.rank_le_card_width _

/-- Subset-splitting bijection `{S // S ⊆ A ∪ B} ≃ {S₁ // S₁ ⊆ A} × {S₂ // S₂ ⊆ B}` for disjoint
`A, B`. -/
private def subsetUnionEquiv {α : Type*} [DecidableEq α] {A B : Finset α} (hAB : Disjoint A B) :
    {S : Finset α // S ⊆ A ∪ B} ≃ {S₁ : Finset α // S₁ ⊆ A} × {S₂ : Finset α // S₂ ⊆ B} where
  toFun S := (⟨S.1 ∩ A, Finset.inter_subset_right⟩, ⟨S.1 ∩ B, Finset.inter_subset_right⟩)
  invFun p := ⟨p.1.1 ∪ p.2.1, Finset.union_subset_union p.1.2 p.2.2⟩
  left_inv S := by
    apply Subtype.ext
    dsimp only
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr S.2]
  right_inv p := by
    rcases p with ⟨⟨S₁, h₁⟩, ⟨S₂, h₂⟩⟩
    ext1 <;> apply Subtype.ext
    · dsimp only
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h₁,
        Finset.disjoint_iff_inter_eq_empty.mp (hAB.symm.mono_left h₂), Finset.union_empty]
    · dsimp only
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h₂,
        Finset.disjoint_iff_inter_eq_empty.mp (hAB.mono_left h₁), Finset.empty_union]

/-- **Proposition 3.2**: Let `f₁, f₂` be polynomials over `α ⊕ β` whose variable sets are disjoint.
Then `Rank(M_{f₁ · f₂}) = Rank(M_{f₁}) · Rank(M_{f₂})`. -/
theorem proposition_3_2 {α β F : Type*} [Finite α] [Fintype β] [Field F]
    {f₁ f₂ : MvPolynomial (α ⊕ β) F} (hdisj : Disjoint f₁.vars f₂.vars) :
    (partialDerivMatrix (f₁ * f₂)).rank =
      (partialDerivMatrix f₁).rank * (partialDerivMatrix f₂).rank := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let Y₁ : Finset α := Finset.univ.filter fun i => Sum.inl i ∈ f₁.vars
  let Z₁ : Finset β := Finset.univ.filter fun j => Sum.inr j ∈ f₁.vars
  let Y₂ : Finset α := Finset.univ.filter fun i => Sum.inl i ∈ f₂.vars
  let Z₂ : Finset β := Finset.univ.filter fun j => Sum.inr j ∈ f₂.vars
  have hY : Disjoint Y₁ Y₂ := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Y₁, Y₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    exact Finset.disjoint_left.mp hdisj hi1 hi2
  have hZ : Disjoint Z₁ Z₂ := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Z₁, Z₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    exact Finset.disjoint_left.mp hdisj hj1 hj2
  have hf₁ : f₁.vars ⊆ Y₁.image Sum.inl ∪ Z₁.image Sum.inr := by
    intro v hv
    cases v with
    | inl i =>
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, by simp [Y₁, hv], rfl⟩)
    | inr j =>
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, by simp [Z₁, hv], rfl⟩)
  have hf₂ : f₂.vars ⊆ Y₂.image Sum.inl ∪ Z₂.image Sum.inr := by
    intro v hv
    cases v with
    | inl i =>
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, by simp [Y₂, hv], rfl⟩)
    | inr j =>
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, by simp [Z₂, hv], rfl⟩)
  have hf₁₂ : (f₁ * f₂).vars ⊆ (Y₁ ∪ Y₂).image Sum.inl ∪ (Z₁ ∪ Z₂).image Sum.inr := by
    refine (vars_mul f₁ f₂).trans ?_
    rw [Finset.image_union, Finset.image_union]
    intro v hv
    rcases Finset.mem_union.mp hv with h1 | h2
    · rcases Finset.mem_union.mp (hf₁ h1) with hl | hr
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hl)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ hr)
    · rcases Finset.mem_union.mp (hf₂ h2) with hl | hr
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hl)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ hr)
  have hkron : restrictedPDM (Y₁ ∪ Y₂) (Z₁ ∪ Z₂) (f₁ * f₂) =
      (restrictedPDM Y₁ Z₁ f₁ ⊗ₖ restrictedPDM Y₂ Z₂ f₂).submatrix
        (subsetUnionEquiv hY) (subsetUnionEquiv hZ) := by
    ext S T
    simp only [restrictedPDM, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      subsetUnionEquiv, Equiv.coe_fn_mk]
    set S₁ := S.1 ∩ Y₁
    set S₂ := S.1 ∩ Y₂
    set T₁ := T.1 ∩ Z₁
    set T₂ := T.1 ∩ Z₂
    have hSunion : S.1 = S₁ ∪ S₂ := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr S.2]
    have hTunion : T.1 = T₁ ∪ T₂ := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr T.2]
    have hSdisj : Disjoint S₁ S₂ := hY.mono Finset.inter_subset_right Finset.inter_subset_right
    have hTdisj : Disjoint T₁ T₂ := hZ.mono Finset.inter_subset_right Finset.inter_subset_right
    have hm : sumMonomial S.1 T.1 = sumMonomial S₁ T₁ + sumMonomial S₂ T₂ := by
      rw [hSunion, hTunion, sumMonomial_union hSdisj hTdisj]
    rw [hm, coeff_mul]
    rw [Finset.sum_eq_single (sumMonomial S₁ T₁, sumMonomial S₂ T₂)]
    · intro p hp hne
      rw [Finset.mem_antidiagonal] at hp
      by_cases h1 : f₁.coeff p.1 = 0
      · simp [h1]
      · by_cases h2 : f₂.coeff p.2 = 0
        · simp [h2]
        · exfalso
          apply hne
          have hsupp1 : p.1 ∈ f₁.support := mem_support_iff.mpr h1
          have hsupp2 : p.2 ∈ f₂.support := mem_support_iff.mpr h2
          have hp1_zero : ∀ v, v ∉ Y₁.image Sum.inl ∪ Z₁.image Sum.inr → p.1 v = 0 := by
            intro v hv
            by_contra hv0
            exact hv (hf₁ (mem_vars_of_mem_support_of_ne_zero hsupp1 hv0))
          have hp2_zero : ∀ v, v ∉ Y₂.image Sum.inl ∪ Z₂.image Sum.inr → p.2 v = 0 := by
            intro v hv
            by_contra hv0
            exact hv (hf₂ (mem_vars_of_mem_support_of_ne_zero hsupp2 hv0))
          have hm1_zero : ∀ v, v ∉ Y₁.image Sum.inl ∪ Z₁.image Sum.inr →
              sumMonomial S₁ T₁ v = 0 := by
            intro v hv
            cases v with
            | inl i =>
              rw [sumMonomial_inl]
              have hi : i ∉ S₁ := fun h => hv (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨i, (Finset.mem_inter.mp h).2, rfl⟩))
              simp [hi]
            | inr j =>
              rw [sumMonomial_inr]
              have hj : j ∉ T₁ := fun h => hv (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨j, (Finset.mem_inter.mp h).2, rfl⟩))
              simp [hj]
          have hm2_zero : ∀ v, v ∉ Y₂.image Sum.inl ∪ Z₂.image Sum.inr →
              sumMonomial S₂ T₂ v = 0 := by
            intro v hv
            cases v with
            | inl i =>
              rw [sumMonomial_inl]
              have hi : i ∉ S₂ := fun h => hv (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨i, (Finset.mem_inter.mp h).2, rfl⟩))
              simp [hi]
            | inr j =>
              rw [sumMonomial_inr]
              have hj : j ∉ T₂ := fun h => hv (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨j, (Finset.mem_inter.mp h).2, rfl⟩))
              simp [hj]
          have hdisj_img : Disjoint (Y₁.image Sum.inl ∪ Z₁.image Sum.inr)
              (Y₂.image Sum.inl ∪ Z₂.image Sum.inr) := by
            rw [Finset.disjoint_left]
            intro v hv1 hv2
            cases v with
            | inl i =>
              simp only [Finset.mem_union, Finset.mem_image, Sum.inl.injEq, reduceCtorEq,
                and_false, exists_false, or_false] at hv1 hv2
              obtain ⟨i1, hi1, rfl⟩ := hv1
              obtain ⟨i2, hi2, hEq⟩ := hv2
              exact Finset.disjoint_left.mp hY hi1 (hEq ▸ hi2)
            | inr j =>
              simp only [Finset.mem_union, Finset.mem_image, reduceCtorEq, and_false,
                exists_false, Sum.inr.injEq, false_or] at hv1 hv2
              obtain ⟨j1, hj1, rfl⟩ := hv1
              obtain ⟨j2, hj2, hEq⟩ := hv2
              exact Finset.disjoint_left.mp hZ hj1 (hEq ▸ hj2)
          ext1
          · ext v
            have hv := congrArg (fun d : (α ⊕ β) →₀ ℕ => d v) hp
            simp only [Finsupp.add_apply] at hv
            by_cases h1v : v ∈ Y₁.image Sum.inl ∪ Z₁.image Sum.inr
            · have h2v : v ∉ Y₂.image Sum.inl ∪ Z₂.image Sum.inr :=
                Finset.disjoint_left.mp hdisj_img h1v
              rw [hp2_zero v h2v, hm2_zero v h2v, add_zero, add_zero] at hv
              exact hv
            · rw [hp1_zero v h1v, hm1_zero v h1v]
          · ext v
            have hv := congrArg (fun d : (α ⊕ β) →₀ ℕ => d v) hp
            simp only [Finsupp.add_apply] at hv
            by_cases h2v : v ∈ Y₂.image Sum.inl ∪ Z₂.image Sum.inr
            · have h1v : v ∉ Y₁.image Sum.inl ∪ Z₁.image Sum.inr :=
                Finset.disjoint_right.mp hdisj_img h2v
              rw [hp1_zero v h1v, hm1_zero v h1v, zero_add, zero_add] at hv
              exact hv
            · rw [hp2_zero v h2v, hm2_zero v h2v]
    · intro hnot
      rw [Finset.mem_antidiagonal] at hnot
      exact absurd rfl hnot
  have hsub_rank :
      ((restrictedPDM Y₁ Z₁ f₁ ⊗ₖ restrictedPDM Y₂ Z₂ f₂).submatrix
        (subsetUnionEquiv hY) (subsetUnionEquiv hZ)).rank =
      (restrictedPDM Y₁ Z₁ f₁ ⊗ₖ restrictedPDM Y₂ Z₂ f₂).rank := by
    refine le_antisymm (Matrix.rank_submatrix_le _ _ _) ?_
    have hback := Matrix.rank_submatrix_le
      ((restrictedPDM Y₁ Z₁ f₁ ⊗ₖ restrictedPDM Y₂ Z₂ f₂).submatrix
        (subsetUnionEquiv hY) (subsetUnionEquiv hZ))
      (subsetUnionEquiv hY).symm (subsetUnionEquiv hZ).symm
    have hcompY : (subsetUnionEquiv hY) ∘ (subsetUnionEquiv hY).symm = id :=
      funext (subsetUnionEquiv hY).apply_symm_apply
    have hcompZ : (subsetUnionEquiv hZ) ∘ (subsetUnionEquiv hZ).symm = id :=
      funext (subsetUnionEquiv hZ).apply_symm_apply
    rw [Matrix.submatrix_submatrix, hcompY, hcompZ, Matrix.submatrix_id_id] at hback
    exact hback
  rw [rank_partialDerivMatrix_eq_restricted hf₁₂, hkron, hsub_rank,
    Matrix.rank_kronecker,
    rank_partialDerivMatrix_eq_restricted hf₁,
    rank_partialDerivMatrix_eq_restricted hf₂]

end PartialDerivMatrixProps

/-! ### Section 3.2: Central paths and Lemma 3.3 -/

section Lemma3_3

variable {F : Type*}

/-- Every arithmetic formula admits at least one central path from a leaf to its root
(Section 3.2). -/
theorem exists_central_path {n : ℕ} (Φ : Formula (arithSignature F) n) :
    ∃ p : LeafPath Φ, p.IsCentral := by
  induction Φ with
  | input i => exact ⟨.leafInput i, trivial⟩
  | gate op args ih =>
    cases op with
    | const c => exact ⟨.leafConst c args, trivial⟩
    | add =>
      have hcard : (formulaVars (.gate .add args)).card ≤
          (formulaVars (args 0)).card + (formulaVars (args 1)).card := by
        rw [formulaVars_add]; exact Finset.card_union_le _ _
      by_cases h0 : (formulaVars (.gate .add args)).card ≤ 2 * (formulaVars (args 0)).card
      · obtain ⟨p, hp⟩ := ih 0
        exact ⟨.stepAdd args 0 p, h0, hp⟩
      · obtain ⟨p, hp⟩ := ih 1
        exact ⟨.stepAdd args 1 p, by omega, hp⟩
    | mul =>
      have hcard : (formulaVars (.gate .mul args)).card ≤
          (formulaVars (args 0)).card + (formulaVars (args 1)).card := by
        rw [formulaVars_mul]; exact Finset.card_union_le _ _
      by_cases h0 : (formulaVars (.gate .mul args)).card ≤ 2 * (formulaVars (args 0)).card
      · obtain ⟨p, hp⟩ := ih 0
        exact ⟨.stepMul args 0 p, h0, hp⟩
      · obtain ⟨p, hp⟩ := ih 1
        exact ⟨.stepMul args 1 p, by omega, hp⟩

/-- If a path `p : LeafPath Φ` contains a `k`-unbalanced node, then `k ≤ avgVars m Φ`. -/
private theorem le_avgVars_of_hasUnbalanced {m : ℕ} {k : ℝ}
    {Φ : Formula (arithSignature F) (2 * m)} {p : LeafPath Φ} (hp : p.HasUnbalanced m k) :
    k ≤ avgVars m Φ := by
  induction p with
  | leafInput i =>
    have h1 : k ≤ avgVars m (.input i : Formula (arithSignature F) (2 * m)) -
        (minVars m (.input i : Formula (arithSignature F) (2 * m)) : ℝ) := hp
    linarith [Nat.cast_nonneg (α := ℝ) (minVars m (.input i : Formula (arithSignature F) (2 * m)))]
  | leafConst c args =>
    have h1 : k ≤ avgVars m (.gate (.const c) args) -
        (minVars m (.gate (.const c) args) : ℝ) := hp
    linarith [Nat.cast_nonneg (α := ℝ) (minVars m (.gate (.const c) args))]
  | stepAdd args j p ih =>
    rcases hp with hunb | hp'
    · have h1 : k ≤ avgVars m (.gate .add args) - (minVars m (.gate .add args) : ℝ) := hunb
      linarith [Nat.cast_nonneg (α := ℝ) (minVars m (.gate .add args))]
    · have hsub : formulaVars (args j) ⊆ formulaVars (.gate .add args) := by
        rw [formulaVars_add]; fin_cases j
        · exact Finset.subset_union_left
        · exact Finset.subset_union_right
      have hcard : ((formulaVars (args j)).card : ℝ) ≤
          ((formulaVars (.gate .add args)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have havg : avgVars m (args j) ≤ avgVars m (.gate .add args) := by
        rw [avgVars_eq_card_div_two, avgVars_eq_card_div_two]; linarith
      exact (ih hp').trans havg
  | stepMul args j p ih =>
    rcases hp with hunb | hp'
    · have h1 : k ≤ avgVars m (.gate .mul args) - (minVars m (.gate .mul args) : ℝ) := hunb
      linarith [Nat.cast_nonneg (α := ℝ) (minVars m (.gate .mul args))]
    · have hsub : formulaVars (args j) ⊆ formulaVars (.gate .mul args) := by
        rw [formulaVars_mul]; fin_cases j
        · exact Finset.subset_union_left
        · exact Finset.subset_union_right
      have hcard : ((formulaVars (args j)).card : ℝ) ≤
          ((formulaVars (.gate .mul args)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have havg : avgVars m (args j) ≤ avgVars m (.gate .mul args) := by
        rw [avgVars_eq_card_div_two, avgVars_eq_card_div_two]; linarith
      exact (ih hp').trans havg

/-- Rank of `M_Φ` is always bounded by `2 ^ minVars m Φ`. -/
private theorem rank_formula_le_two_pow_minVars [Field F] {m : ℕ}
    (Φ : Formula (arithSignature F) (2 * m)) :
    (partialDerivMatrix (MvPolynomial.rename (sumToFin2 m).symm (formulaPoly Φ))).rank ≤
      2 ^ minVars m Φ := by
  classical
  refine rank_partialDerivMatrix_le_two_pow_min (F := F) ?_
  intro v hv
  have hsub := vars_rename (sumToFin2 m).symm (formulaPoly Φ) hv
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hsub
  have hxΦ : x ∈ formulaVars Φ := vars_formulaPoly_subset Φ hx
  cases hy : (sumToFin2 m).symm x with
  | inl i =>
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, ?_, rfl⟩)
    rw [mem_formulaYVars]
    have : sumToFin2 m (.inl i) = x := by rw [← hy, Equiv.apply_symm_apply]
    rwa [this]
  | inr j =>
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, ?_, rfl⟩)
    rw [mem_formulaZVars]
    have : sumToFin2 m (.inr j) = x := by rw [← hy, Equiv.apply_symm_apply]
    rwa [this]

/-- Strengthened inductive version of Lemma 3.3 using `b(Φ) = avgVars m Φ` in place of `m`. -/
private theorem rank_formula_le_nodeCount_mul_two_rpow_avgVars [Field F] {m : ℕ} {k : ℝ}
    (hk : 0 ≤ k) (Φ : Formula (arithSignature F) (2 * m))
    (hsyn : FormulaIsSyntacticMultilinear Φ) (hweak : FormulaIsWeak m k Φ) :
    ((partialDerivMatrix (MvPolynomial.rename (sumToFin2 m).symm (formulaPoly Φ))).rank : ℝ) ≤
      (Φ.nodeCount : ℝ) * (2 : ℝ) ^ (avgVars m Φ - k / 2) := by
  induction Φ with
  | input i =>
    have hunb : IsUnbalanced m k (.input i) := hweak (.leafInput i) trivial
    have hrank : ((partialDerivMatrix (MvPolynomial.rename (sumToFin2 m).symm
        (formulaPoly (.input i : Formula (arithSignature F) (2 * m))))).rank : ℝ) ≤
        (2 : ℝ) ^ (minVars m (.input i : Formula (arithSignature F) (2 * m)) : ℝ) := by
      have := rank_formula_le_two_pow_minVars (.input i : Formula (arithSignature F) (2 * m))
      rw [Real.rpow_natCast]
      exact_mod_cast this
    have hexp : (minVars m (.input i : Formula (arithSignature F) (2 * m)) : ℝ) ≤
        avgVars m (.input i : Formula (arithSignature F) (2 * m)) - k / 2 := by
      have : k ≤ avgVars m (.input i : Formula (arithSignature F) (2 * m)) -
          (minVars m (.input i : Formula (arithSignature F) (2 * m)) : ℝ) := hunb
      linarith
    calc _ ≤ (2 : ℝ) ^ (minVars m (.input i : Formula (arithSignature F) (2 * m)) : ℝ) := hrank
      _ ≤ (2 : ℝ) ^ (avgVars m (.input i : Formula (arithSignature F) (2 * m)) - k / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = ((Formula.input i : Formula (arithSignature F) (2 * m)).nodeCount : ℝ) *
          (2 : ℝ) ^ (avgVars m (.input i : Formula (arithSignature F) (2 * m)) - k / 2) := by
          simp
  | gate op args ih =>
    by_cases hunb : IsUnbalanced m k (.gate op args)
    · have hrank : ((partialDerivMatrix (MvPolynomial.rename (sumToFin2 m).symm
          (formulaPoly (.gate op args)))).rank : ℝ) ≤
          (2 : ℝ) ^ (minVars m (.gate op args) : ℝ) := by
        have := rank_formula_le_two_pow_minVars (.gate op args)
        rw [Real.rpow_natCast]
        exact_mod_cast this
      have hexp : (minVars m (.gate op args) : ℝ) ≤ avgVars m (.gate op args) - k / 2 := by
        have : k ≤ avgVars m (.gate op args) - (minVars m (.gate op args) : ℝ) := hunb
        linarith
      have hcnt : (1 : ℝ) ≤ ((Formula.gate op args).nodeCount : ℝ) := by
        exact_mod_cast Formula.nodeCount_pos (.gate op args)
      have hpow_pos : 0 ≤ (2 : ℝ) ^ (avgVars m (.gate op args) - k / 2) := by positivity
      calc _ ≤ (2 : ℝ) ^ (minVars m (.gate op args) : ℝ) := hrank
        _ ≤ (2 : ℝ) ^ (avgVars m (.gate op args) - k / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ ≤ ((Formula.gate op args).nodeCount : ℝ) *
            (2 : ℝ) ^ (avgVars m (.gate op args) - k / 2) :=
            le_mul_of_one_le_left hpow_pos hcnt
    · cases op with
      | const c =>
        exact absurd (hweak (.leafConst c args) trivial) hunb
      | add =>
        obtain ⟨p0, hp0⟩ := exists_central_path (.gate .add args)
        have hk_le_b : k ≤ avgVars m (.gate .add args) :=
          le_avgVars_of_hasUnbalanced (hweak p0 hp0)
        have hchild : ∀ j : Fin 2,
            ((partialDerivMatrix (MvPolynomial.rename (sumToFin2 m).symm
              (formulaPoly (args j)))).rank : ℝ) ≤
            ((args j).nodeCount : ℝ) * (2 : ℝ) ^ (avgVars m (.gate .add args) - k / 2) := by
          intro j
          by_cases hcent : (formulaVars (.gate .add args)).card ≤ 2 * (formulaVars (args j)).card
          · have hweak_j : FormulaIsWeak m k (args j) := by
              intro p hp
              have := hweak (.stepAdd args j p) ⟨hcent, hp⟩
              exact this.resolve_left hunb
            have hih := ih j (hsyn j) hweak_j
            have hsub : formulaVars (args j) ⊆ formulaVars (.gate .add args) := by
              rw [formulaVars_add]; fin_cases j
              · exact Finset.subset_union_left
              · exact Finset.subset_union_right
            have havg_le : avgVars m (args j) ≤ avgVars m (.gate .add args) := by
              rw [avgVars_eq_card_div_two, avgVars_eq_card_div_two]
              have : ((formulaVars (args j)).card : ℝ) ≤
                  ((formulaVars (.gate .add args)).card : ℝ) := by
                exact_mod_cast Finset.card_le_card hsub
              linarith
            refine hih.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (Nat.cast_nonneg _))
          · push Not at hcent
            have havg_lt : avgVars m (args j) < avgVars m (.gate .add args) / 2 := by
              rw [avgVars_eq_card_div_two, avgVars_eq_card_div_two]
              have : (2 * (formulaVars (args j)).card : ℝ) <
                  ((formulaVars (.gate .add args)).card : ℝ) := by exact_mod_cast hcent
              linarith
            have hmin_le : (minVars m (args j) : ℝ) ≤ avgVars m (args j) :=
              minVars_le_avgVars m (args j)
            have hrank : ((partialDerivMatrix (MvPolynomial.rename (sumToFin2 m).symm
                (formulaPoly (args j)))).rank : ℝ) ≤ (2 : ℝ) ^ (minVars m (args j) : ℝ) := by
              have := rank_formula_le_two_pow_minVars (args j)
              rw [Real.rpow_natCast]
              exact_mod_cast this
            have hcnt : (1 : ℝ) ≤ ((args j).nodeCount : ℝ) := by
              exact_mod_cast Formula.nodeCount_pos (args j)
            have hpow_pos : 0 ≤ (2 : ℝ) ^ (avgVars m (.gate .add args) - k / 2) := by positivity
            calc _ ≤ (2 : ℝ) ^ (minVars m (args j) : ℝ) := hrank
              _ ≤ (2 : ℝ) ^ (avgVars m (.gate .add args) - k / 2) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ ≤ ((args j).nodeCount : ℝ) *
                  (2 : ℝ) ^ (avgVars m (.gate .add args) - k / 2) :=
                  le_mul_of_one_le_left hpow_pos hcnt
        have hadd_rank :
            (partialDerivMatrix (MvPolynomial.rename (sumToFin2 m).symm
              (formulaPoly (.gate .add args)))).rank ≤
            (partialDerivMatrix (MvPolynomial.rename (sumToFin2 m).symm
              (formulaPoly (args 0)))).rank +
            (partialDerivMatrix (MvPolynomial.rename (sumToFin2 m).symm
              (formulaPoly (args 1)))).rank := by
          rw [formulaPoly_add, map_add, proposition_3_1]
          exact Matrix.rank_add_le _ _
        have hadd_R :
            ((partialDerivMatrix (MvPolynomial.rename (sumToFin2 m).symm
              (formulaPoly (.gate .add args)))).rank : ℝ) ≤
            ((partialDerivMatrix (MvPolynomial.rename (sumToFin2 m).symm
              (formulaPoly (args 0)))).rank : ℝ) +
            ((partialDerivMatrix (MvPolynomial.rename (sumToFin2 m).symm
              (formulaPoly (args 1)))).rank : ℝ) := by exact_mod_cast hadd_rank
        have hcnt_add : (((args 0).nodeCount : ℝ) + ((args 1).nodeCount : ℝ)) ≤
            ((Formula.gate (σ := arithSignature F) .add args).nodeCount : ℝ) := by
          simp only [Formula.nodeCount_gate, ArithOp.arity, Fin.sum_univ_two]
          push_cast; linarith
        have hpow_pos : 0 ≤ (2 : ℝ) ^ (avgVars m (.gate .add args) - k / 2) := by positivity
        calc _ ≤ ((args 0).nodeCount : ℝ) * (2 : ℝ) ^ (avgVars m (.gate .add args) - k / 2) +
                ((args 1).nodeCount : ℝ) * (2 : ℝ) ^ (avgVars m (.gate .add args) - k / 2) :=
              hadd_R.trans (add_le_add (hchild 0) (hchild 1))
          _ = (((args 0).nodeCount : ℝ) + ((args 1).nodeCount : ℝ)) *
                (2 : ℝ) ^ (avgVars m (.gate .add args) - k / 2) := by ring
          _ ≤ ((Formula.gate (σ := arithSignature F) .add args).nodeCount : ℝ) *
                (2 : ℝ) ^ (avgVars m (.gate .add args) - k / 2) :=
              mul_le_mul_of_nonneg_right hcnt_add hpow_pos
      | mul =>
        have hcard_eq : (formulaVars (.gate .mul args)).card =
            (formulaVars (args 0)).card + (formulaVars (args 1)).card := by
          rw [formulaVars_mul, Finset.card_union_of_disjoint hsyn.1]
        have havg_eq : avgVars m (.gate .mul args) =
            avgVars m (args 0) + avgVars m (args 1) := by
          rw [avgVars_eq_card_div_two, avgVars_eq_card_div_two, avgVars_eq_card_div_two, hcard_eq]
          push_cast; ring
        have hdisj_poly : Disjoint
            (MvPolynomial.rename (sumToFin2 m).symm (formulaPoly (args 0))).vars
            (MvPolynomial.rename (sumToFin2 m).symm (formulaPoly (args 1))).vars := by
          have hsub0 : (MvPolynomial.rename (sumToFin2 m).symm (formulaPoly (args 0))).vars ⊆
              (formulaVars (args 0)).image (sumToFin2 m).symm :=
            (vars_rename _ _).trans (Finset.image_subset_image (vars_formulaPoly_subset _))
          have hsub1 : (MvPolynomial.rename (sumToFin2 m).symm (formulaPoly (args 1))).vars ⊆
              (formulaVars (args 1)).image (sumToFin2 m).symm :=
            (vars_rename _ _).trans (Finset.image_subset_image (vars_formulaPoly_subset _))
          have hdisj_img : Disjoint ((formulaVars (args 0)).image (sumToFin2 m).symm)
              ((formulaVars (args 1)).image (sumToFin2 m).symm) := by
            rw [Finset.disjoint_left]
            intro y hy1 hy2
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy1
            obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hy2
            exact Finset.disjoint_left.mp hsyn.1 ha ((sumToFin2 m).symm.injective hab ▸ hb)
          exact hdisj_img.mono hsub0 hsub1
        have hmul_rank :
            ((partialDerivMatrix (MvPolynomial.rename (sumToFin2 m).symm
              (formulaPoly (.gate .mul args)))).rank : ℝ) =
            ((partialDerivMatrix (MvPolynomial.rename (sumToFin2 m).symm
              (formulaPoly (args 0)))).rank : ℝ) *
            ((partialDerivMatrix (MvPolynomial.rename (sumToFin2 m).symm
              (formulaPoly (args 1)))).rank : ℝ) := by
          rw [formulaPoly_mul, map_mul, proposition_3_2 hdisj_poly]
          push_cast; rfl
        have htriv : ∀ j : Fin 2,
            ((partialDerivMatrix (MvPolynomial.rename (sumToFin2 m).symm
              (formulaPoly (args j)))).rank : ℝ) ≤ (2 : ℝ) ^ (avgVars m (args j)) := by
          intro j
          have h1 : ((partialDerivMatrix (MvPolynomial.rename (sumToFin2 m).symm
              (formulaPoly (args j)))).rank : ℝ) ≤ (2 : ℝ) ^ (minVars m (args j) : ℝ) := by
            have := rank_formula_le_two_pow_minVars (args j)
            rw [Real.rpow_natCast]
            exact_mod_cast this
          have hmin : (minVars m (args j) : ℝ) ≤ avgVars m (args j) :=
            minVars_le_avgVars m (args j)
          exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hmin)
        have hstep : ∀ j j' : Fin 2, j ≠ j' →
            (formulaVars (.gate .mul args)).card ≤ 2 * (formulaVars (args j)).card →
            ((partialDerivMatrix (MvPolynomial.rename (sumToFin2 m).symm
              (formulaPoly (.gate .mul args)))).rank : ℝ) ≤
            ((Formula.gate (σ := arithSignature F) .mul args).nodeCount : ℝ) *
              (2 : ℝ) ^ (avgVars m (.gate .mul args) - k / 2) := by
          intro j j' hne hcent
          have hweak_j : FormulaIsWeak m k (args j) := by
            intro p hp
            exact (hweak (.stepMul args j p) ⟨hcent, hp⟩).resolve_left hunb
          have hih := ih j (hsyn.2 j) hweak_j
          have htr := htriv j'
          have hmul_eq :
              ((partialDerivMatrix (MvPolynomial.rename (sumToFin2 m).symm
                (formulaPoly (.gate .mul args)))).rank : ℝ) =
              ((partialDerivMatrix (MvPolynomial.rename (sumToFin2 m).symm
                (formulaPoly (args j)))).rank : ℝ) *
              ((partialDerivMatrix (MvPolynomial.rename (sumToFin2 m).symm
                (formulaPoly (args j')))).rank : ℝ) := by
            fin_cases j <;> fin_cases j'
            · exact absurd rfl hne
            · exact hmul_rank
            · exact hmul_rank.trans (mul_comm _ _)
            · exact absurd rfl hne
          have havg_sum : avgVars m (args j) + avgVars m (args j') =
            avgVars m (.gate .mul args) := by
            fin_cases j <;> fin_cases j'
            · exact absurd rfl hne
            · exact havg_eq.symm
            · exact (add_comm _ _).trans havg_eq.symm
            · exact absurd rfl hne
          have hcnt_le : ((args j).nodeCount : ℝ) ≤
              ((Formula.gate (σ := arithSignature F) .mul args).nodeCount : ℝ) := by
            simp only [Formula.nodeCount_gate, ArithOp.arity, Fin.sum_univ_two]
            fin_cases j <;> push_cast <;> linarith
          rw [hmul_eq]
          calc _ ≤ (((args j).nodeCount : ℝ) * (2 : ℝ) ^ (avgVars m (args j) - k / 2)) *
                  (2 : ℝ) ^ (avgVars m (args j')) :=
                mul_le_mul hih htr (Nat.cast_nonneg _) (by positivity)
            _ = ((args j).nodeCount : ℝ) *
                  ((2 : ℝ) ^ (avgVars m (args j) - k / 2) * (2 : ℝ) ^ (avgVars m (args j'))) := by
                ring
            _ = ((args j).nodeCount : ℝ) *
                  (2 : ℝ) ^ (avgVars m (.gate .mul args) - k / 2) := by
                rw [← Real.rpow_add (by norm_num)]
                congr 2; linarith
            _ ≤ ((Formula.gate (σ := arithSignature F) .mul args).nodeCount : ℝ) *
                  (2 : ℝ) ^ (avgVars m (.gate .mul args) - k / 2) :=
                mul_le_mul_of_nonneg_right hcnt_le (by positivity)
        by_cases h0 : (formulaVars (.gate .mul args)).card ≤ 2 * (formulaVars (args 0)).card
        · exact hstep 0 1 (by decide) h0
        · exact hstep 1 0 (by decide) (by omega)

/-- **Lemma 3.3 ([7])**: Let `Φ` be a syntactic multilinear formula over
`{y₁, ..., y_m} ⊔ {z₁, ..., z_m}` (encoded via `sumToFin2 m`), and assume `Φ` is `k`-weak
(with `0 ≤ k`). Then `Rank(M_Φ) ≤ |Φ| · 2^(m - k / 2)`. -/
theorem lemma_3_3 [Field F] {m : ℕ} {k : ℝ} (hk : 0 ≤ k)
    (Φ : Formula (arithSignature F) (2 * m))
    (hsyn : FormulaIsSyntacticMultilinear Φ) (hweak : FormulaIsWeak m k Φ) :
    ((partialDerivMatrix (MvPolynomial.rename (sumToFin2 m).symm (formulaPoly Φ))).rank : ℝ) ≤
      (Φ.nodeCount : ℝ) * (2 : ℝ) ^ ((m : ℝ) - k / 2) := by
  have h1 := rank_formula_le_nodeCount_mul_two_rpow_avgVars hk Φ hsyn hweak
  have havg_le : avgVars m Φ ≤ (m : ℝ) := by
    rw [avgVars_eq_card_div_two]
    have hcard : (formulaVars Φ).card ≤ 2 * m := by
      simpa using Finset.card_le_univ (formulaVars Φ)
    have hR : ((formulaVars Φ).card : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hcard
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (Nat.cast_nonneg _))

end Lemma3_3

end Papers.toc_v002a006
