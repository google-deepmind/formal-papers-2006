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

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Papers.toc_v002a006.CircuitUpperBound
public import Papers.toc_v002a006.Defs
public import Papers.toc_v002a006.ExplicitPoly
public import Papers.toc_v002a006.FormulaLowerBound
public import Papers.toc_v002a006.IntervalPartitions

import Cslib.Computability.Circuit.Depth
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.LinearAlgebra.Matrix.TranscendentalRank
import Papers.toc_v002a006.MultilinearFormula
import Papers.toc_v002a006.RandomPartition

/-!
# Full-Rank Lower Bound and Multilinear Circuit–Formula Separation

This module formalizes Section 5.3 (Claim 5.3 and Corollary 5.4) and Section 1.3 (Theorem 1.1)
of Ran Raz, *Separation of Multilinear Circuit and Formula Size* (Theory of Computing
2(6):121–135, 2006, `doi:10.4086/toc.2006.v002a006`), together with concrete non-vacuity
witnesses.

## Main definitions

* `Papers.toc_v002a006.signOfPartition`: the `±1` balance indicator associated with a
  variable partition `A : VarPartition m`.
* `Papers.toc_v002a006.evalAuxPoly`: evaluation of a polynomial on `Fin (2 * m) ⊕ AuxVar m`
  under a variable partition `A` and an auxiliary-variable assignment `A' : AuxVar m → G`.
* `Papers.toc_v002a006.explicitM`, `Papers.toc_v002a006.explicitPoly`: explicit multilinear
  `{0, 1}`-coefficient polynomial family indexed by arbitrary variable count `N : ℕ`.

## Main results

* `Papers.toc_v002a006.claim_5_3`: under any partition `A` and any algebraically independent
  assignment `A' : AuxVar m → G` over `F`, `Rank(M_{f_{A', A}}) = 2 ^ m`.
* `Papers.toc_v002a006.corollary_5_4_quant`, `Papers.toc_v002a006.corollary_5_4`: every
  multilinear formula for `razPolyFin m F` over any field `F` has size `n^(Ω(log n))`.
* `Papers.toc_v002a006.theorem_1_1`: for every field `F`, the explicit `{0, 1}`-coefficient
  multilinear polynomial `explicitPoly N F` has polynomial-size (`O(N^16)`), `O(log² N)`-depth
  syntactic multilinear circuits, whereas every multilinear formula for it has size `N^(Ω(log N))`.
-/

public section

namespace Papers.toc_v002a006

open Cslib.Circuits MvPolynomial

/-! ### Section 5.3: Transcendental Full-Rank Lower Bound (Claim 5.3 & Corollary 5.4) -/

section Claim5_3AndCorollary5_4

/-- The `±1` sign function `Ã : Fin (2 * m) → {1, -1}` induced by a partition `A : VarPartition m`:
`+1` on `Y`-variables (`Sum.inl`) and `-1` on `Z`-variables (`Sum.inr`). -/
@[expose] def signOfPartition {m : ℕ} (A : VarPartition m) : Fin (2 * m) → ℤ :=
  fun x => if (A x).isLeft then 1 else -1

/-- Every value of `signOfPartition A` is `1` or `-1`. -/
theorem signOfPartition_mem {m : ℕ} (A : VarPartition m) (x : Fin (2 * m)) :
    signOfPartition A x = 1 ∨ signOfPartition A x = -1 := by
  unfold signOfPartition
  split_ifs <;> simp

/-- For any `A : VarPartition m`, the full interval pair `([2m], ∅)` is `A`-balanced. -/
theorem isBalanced_full_signOfPartition {m : ℕ} (A : VarPartition m) :
    IntervalPair.IsBalanced (signOfPartition A) (IntervalPair.full (2 * m)) := by
  classical
  rw [IntervalPair.isBalanced_iff_sum_eq_zero, IntervalPair.toFinset_full]
  let L : Finset (Fin (2 * m)) := Finset.univ.filter fun x => (A x).isLeft = true
  have hL_eq : L = Finset.univ.image (fun y : Fin m => A.symm (.inl y)) := by
    ext x
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hL
      cases hAx : A x with
      | inl y => exact ⟨y, by rw [← hAx, Equiv.symm_apply_apply]⟩
      | inr _ => simp [hAx] at hL
    · rintro ⟨y, rfl⟩
      simp
  have hL_card : L.card = m := by
    rw [hL_eq, Finset.card_image_of_injective _ (fun y₁ y₂ h => Sum.inl.inj (A.symm.injective h)),
      Finset.card_univ, Fintype.card_fin]
  have hpart : ∑ x : Fin (2 * m), signOfPartition A x =
      (∑ _x ∈ L, (1 : ℤ)) + ∑ _x ∈ Lᶜ, (-1 : ℤ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => (A x).isLeft = true)]
    congr 1
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hL : (A x).isLeft = true := (Finset.mem_filter.mp hx).2
      simp [signOfPartition, hL]
    · have hcompl : (Finset.univ.filter fun x => ¬ (A x).isLeft = true) = Lᶜ := by
        ext x; simp [L]
      rw [hcompl]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hR : ¬ (A x).isLeft = true := by simpa [L] using hx
      simp [signOfPartition, hR]
  rw [hpart, Finset.sum_const, Finset.sum_const, hL_card]
  have hc : Lᶜ.card = m := by
    have := Finset.card_add_card_compl L
    rw [hL_card, Fintype.card_fin] at this
    omega
  rw [hc]
  simp

/-- In an `A`-balanced interval pair `t`, the `Y`-variables and `Z`-variables in `t.toFinset` each
have cardinality `t.length / 2`. -/
private theorem card_balanced_sides {m : ℕ} (A : VarPartition m) {t : IntervalPair (2 * m)}
    (hb : IntervalPair.IsBalanced (signOfPartition A) t) :
    (t.toFinset.filter fun x => (A x).isLeft).card = t.length / 2 ∧
    (t.toFinset.filter fun x => ¬ (A x).isLeft).card = t.length / 2 := by
  classical
  have hsum : ∑ x ∈ t.toFinset, signOfPartition A x = 0 :=
    (IntervalPair.isBalanced_iff_sum_eq_zero _ _).mp hb
  have hsplit : ∑ x ∈ t.toFinset, signOfPartition A x =
      ((t.toFinset.filter fun x => (A x).isLeft).card : ℤ) -
        ((t.toFinset.filter fun x => ¬ (A x).isLeft).card : ℤ) := by
    rw [← Finset.sum_filter_add_sum_filter_not t.toFinset (fun x => (A x).isLeft = true)]
    have h1 : ∑ x ∈ t.toFinset.filter (fun x => (A x).isLeft = true), signOfPartition A x =
        ((t.toFinset.filter fun x => (A x).isLeft = true).card : ℤ) := by
      calc _ = ∑ _x ∈ t.toFinset.filter (fun x => (A x).isLeft = true), (1 : ℤ) :=
            Finset.sum_congr rfl fun x hx => by simp [signOfPartition, (Finset.mem_filter.mp hx).2]
        _ = _ := by simp
    have h2 : ∑ x ∈ t.toFinset.filter (fun x => ¬ (A x).isLeft = true), signOfPartition A x =
        - ((t.toFinset.filter fun x => ¬ (A x).isLeft = true).card : ℤ) := by
      calc _ = ∑ _x ∈ t.toFinset.filter (fun x => ¬ (A x).isLeft = true), (-1 : ℤ) :=
            Finset.sum_congr rfl fun x hx => by simp [signOfPartition, (Finset.mem_filter.mp hx).2]
        _ = _ := by simp
    rw [h1, h2]
    ring
  have htot := Finset.card_filter_add_card_filter_not (s :=
    t.toFinset) (fun x => (A x).isLeft = true)
  rw [← IntervalPair.length_eq_card] at htot
  rw [hsplit] at hsum
  omega

/-- View a polynomial over `Fin (2 * m) ⊕ AuxVar m` as a polynomial over `Fin m ⊕ Fin m` with
coefficients in `MvPolynomial (AuxVar m) F`, sending `X (.inl x) ↦ X (A x)` and
`X (.inr a) ↦ C (X a)`. -/
private noncomputable def splitPoly {F : Type*} [CommSemiring F] {m : ℕ} (A : VarPartition m) :
    MvPolynomial (Fin (2 * m) ⊕ AuxVar m) F →ₐ[F]
      MvPolynomial (Fin m ⊕ Fin m) (MvPolynomial (AuxVar m) F) :=
  MvPolynomial.aeval (Sum.elim (fun x => MvPolynomial.X (A x))
    (fun a => MvPolynomial.C (MvPolynomial.X a)))

/-- Evaluate a polynomial over `Fin (2 * m) ⊕ AuxVar m` by permuting `X`-variables via `A` and
substituting `A' : AuxVar m → G` for auxiliary variables. -/
@[expose] noncomputable def evalAuxPoly {F G : Type*} [CommSemiring F] [CommSemiring G]
    [Algebra F G] {m : ℕ} (A : VarPartition m) (A' : AuxVar m → G) :
    MvPolynomial (Fin (2 * m) ⊕ AuxVar m) F →ₐ[F] MvPolynomial (Fin m ⊕ Fin m) G :=
  MvPolynomial.aeval (Sum.elim (fun x => MvPolynomial.X (A x)) (fun a => MvPolynomial.C (A' a)))

private theorem map_splitPoly_eq_evalAuxPoly {F G : Type*} [CommSemiring F] [CommSemiring G]
    [Algebra F G] {m : ℕ} (A : VarPartition m) (A' : AuxVar m → G)
    (p : MvPolynomial (Fin (2 * m) ⊕ AuxVar m) F) :
    MvPolynomial.map (MvPolynomial.aeval A').toRingHom (splitPoly A p) =
      evalAuxPoly A A' p := by
  let lhs : MvPolynomial (Fin (2 * m) ⊕ AuxVar m) F →ₐ[F] MvPolynomial (Fin m ⊕ Fin m) G :=
    (MvPolynomial.mapAlgHom (MvPolynomial.aeval A')).comp (splitPoly A)
  change lhs p = evalAuxPoly A A' p
  have hEq : lhs = evalAuxPoly A A' := by
    apply MvPolynomial.algHom_ext
    rintro (x | a)
    · simp [lhs, splitPoly, evalAuxPoly]
    · simp [lhs, splitPoly, evalAuxPoly]
  rw [hEq]

private theorem partialDerivMatrix_map_splitPoly {F G : Type*} [CommSemiring F] [CommSemiring G]
    [Algebra F G] {m : ℕ} (A : VarPartition m) (A' : AuxVar m → G)
    (p : MvPolynomial (Fin (2 * m) ⊕ AuxVar m) F) :
    (partialDerivMatrix (splitPoly A p)).map (MvPolynomial.aeval A') =
      partialDerivMatrix (evalAuxPoly A A' p) := by
  ext S T
  simp [← map_splitPoly_eq_evalAuxPoly, MvPolynomial.coeff_map]

/-- If `.inr a ∉ p.vars`, then variable `a` never appears in any coefficient of `splitPoly A p`. -/
private theorem notMem_vars_coeff_splitPoly {F : Type*} [CommSemiring F] {m : ℕ}
    (A : VarPartition m) (a : AuxVar m) {p : MvPolynomial (Fin (2 * m) ⊕ AuxVar m) F}
    (ha : Sum.inr a ∉ p.vars) (d : (Fin m ⊕ Fin m) →₀ ℕ) :
    a ∉ ((splitPoly A p).coeff d).vars := by
  classical
  have hmem : p ∈ MvPolynomial.supported F {w : Fin (2 * m) ⊕ AuxVar m | w ≠ Sum.inr a} := by
    rw [MvPolynomial.mem_supported]
    intro w hw hEq
    exact ha (hEq ▸ Finset.mem_coe.mp hw)
  rw [MvPolynomial.supported_eq_range_rename] at hmem
  obtain ⟨p', rfl⟩ := hmem
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  clear ha
  induction p' using MvPolynomial.induction_on generalizing d with
  | C c =>
    have hC : splitPoly A (MvPolynomial.rename Subtype.val
        (MvPolynomial.C c : MvPolynomial {x // x ∈ {w : Fin (2 * m) ⊕ AuxVar m | w ≠
          Sum.inr a}} F)) =
        MvPolynomial.C (MvPolynomial.C c) := by
      simp [splitPoly]
    rw [hC, MvPolynomial.coeff_C]
    split_ifs <;> simp
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, map_add]
    have hadd : (splitPoly A (MvPolynomial.rename Subtype.val p₁) +
        splitPoly A (MvPolynomial.rename Subtype.val p₂)).coeff d =
        (splitPoly A (MvPolynomial.rename Subtype.val p₁)).coeff d +
        (splitPoly A (MvPolynomial.rename Subtype.val p₂)).coeff d := by
      simp [AddMonoidAlgebra.coeff_add]
    rw [hadd]
    intro hmem
    rcases Finset.mem_union.mp (vars_add_subset _ _ hmem) with h1 | h2
    · exact ih₁ d h1
    · exact ih₂ d h2
  | mul_X p₁ w ih =>
    rw [map_mul, map_mul, MvPolynomial.rename_X]
    rcases w with ⟨x | b, hne⟩
    · have hX : splitPoly A (MvPolynomial.X (R := F) (Sum.inl x)) = MvPolynomial.X (A x) := by
        simp [splitPoly]
      rw [hX, mul_comm, MvPolynomial.coeff_X_mul']
      split_ifs
      · exact ih _
      · simp
    · have hX : splitPoly A (MvPolynomial.X (R := F) (Sum.inr b)) =
          MvPolynomial.C (MvPolynomial.X b) := by
        simp [splitPoly]
      rw [hX, mul_comm, MvPolynomial.coeff_C_mul]
      intro hmem
      rcases Finset.mem_union.mp (vars_mul _ _ hmem) with h1 | h2
      · have hEq : a = b := Finset.mem_singleton.mp (vars_X_subset _ h1)
        exact hne (by simp [hEq])
      · exact ih d h2

/-- Variables of `evalAuxPoly A A' p` lie in the `A`-image of the `X`-variables of `p`. -/
private theorem vars_evalAuxPoly_subset {F G : Type*} [CommSemiring F] [CommSemiring G]
    [Algebra F G] {m : ℕ} (A : VarPartition m) (A' : AuxVar m → G)
    {t : IntervalPair (2 * m)} {p : MvPolynomial (Fin (2 * m) ⊕ AuxVar m) F}
    (hp : p.vars ⊆ allowedVars m t) :
    (evalAuxPoly A A' p).vars ⊆ t.toFinset.image A := by
  classical
  have hmem : p ∈ MvPolynomial.supported F (allowedVars m t : Set (Fin (2 * m) ⊕ AuxVar m)) := by
    rw [MvPolynomial.mem_supported]
    intro w hw
    exact Finset.mem_coe.mpr (hp (Finset.mem_coe.mp hw))
  rw [MvPolynomial.supported_eq_range_rename] at hmem
  obtain ⟨p', rfl⟩ := hmem
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  clear hp
  induction p' using MvPolynomial.induction_on with
  | C c =>
    have hC : evalAuxPoly A A' (MvPolynomial.rename Subtype.val
        (MvPolynomial.C c : MvPolynomial {x // x ∈ (allowedVars m t : Set _)} F)) =
        MvPolynomial.C (algebraMap F G c) := by
      simp [evalAuxPoly]
    rw [hC]; simp
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, map_add]
    exact (vars_add_subset _ _).trans (Finset.union_subset ih₁ ih₂)
  | mul_X p₁ w ih =>
    rw [map_mul, map_mul, MvPolynomial.rename_X]
    refine (vars_mul _ _).trans (Finset.union_subset ih ?_)
    rcases w with ⟨x | a, hw⟩
    · have hx : x ∈ t.toFinset := mem_allowedVars_inl.mp (Finset.mem_coe.mp hw)
      have hX : evalAuxPoly A A' (MvPolynomial.X (R := F) (Sum.inl x)) = MvPolynomial.X (A x) := by
        simp [evalAuxPoly]
      rw [hX]
      exact (vars_X_subset _).trans (Finset.singleton_subset_iff.mpr
        (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
    · have hX : evalAuxPoly A A' (MvPolynomial.X (R := F) (Sum.inr a)) = MvPolynomial.C (A' a) := by
        simp [evalAuxPoly]
      rw [hX]; simp

/-- Helper: `evalAuxPoly A A' (razPolyPair m F t)` has variables inside `Y_t ⊔ Z_t` where
`|Y_t| = |Z_t| = t.length / 2` for `t ∈ ℬ_A`, giving the upper rank bound `≤ 2 ^ (t.length / 2)`. -/
private theorem rank_evalAuxPoly_razPolyPair_le {F G : Type*} [Field F] [Field G] [Algebra F G]
    {m : ℕ} (A : VarPartition m) (A' : AuxVar m → G) {t : IntervalPair (2 * m)}
    (hb : IntervalPair.IsBalanced (signOfPartition A) t) :
    (partialDerivMatrix (evalAuxPoly A A' (razPolyPair m F t))).rank ≤ 2 ^ (t.length / 2) := by
  classical
  let Yt : Finset (Fin m) := Finset.univ.filter fun i => A.symm (.inl i) ∈ t.toFinset
  let Zt : Finset (Fin m) := Finset.univ.filter fun j => A.symm (.inr j) ∈ t.toFinset
  have hYcard : Yt.card = (t.toFinset.filter fun x => (A x).isLeft).card := by
    refine Finset.card_bij (fun i _ => A.symm (.inl i)) ?_ ?_ ?_
    · intro i hi
      simp only [Yt, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_filter.mpr ⟨hi, by simp⟩
    · intro i₁ _ i₂ _ h; exact Sum.inl.inj (A.symm.injective h)
    · intro x hx
      obtain ⟨hxt, hxL⟩ := Finset.mem_filter.mp hx
      cases hAx : A x with
      | inr _ => simp [hAx] at hxL
      | inl i =>
        refine ⟨i, ?_, by rw [← hAx, Equiv.symm_apply_apply]⟩
        simp only [Yt, Finset.mem_filter, Finset.mem_univ, true_and]
        rwa [← hAx, Equiv.symm_apply_apply]
  have hZcard : Zt.card = (t.toFinset.filter fun x => ¬ (A x).isLeft).card := by
    refine Finset.card_bij (fun j _ => A.symm (.inr j)) ?_ ?_ ?_
    · intro j hj
      simp only [Zt, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_filter.mpr ⟨hj, by simp⟩
    · intro j₁ _ j₂ _ h; exact Sum.inr.inj (A.symm.injective h)
    · intro x hx
      obtain ⟨hxt, hxR⟩ := Finset.mem_filter.mp hx
      cases hAx : A x with
      | inl _ => simp [hAx] at hxR
      | inr j =>
        refine ⟨j, ?_, by rw [← hAx, Equiv.symm_apply_apply]⟩
        simp only [Zt, Finset.mem_filter, Finset.mem_univ, true_and]
        rwa [← hAx, Equiv.symm_apply_apply]
  have hvars : (evalAuxPoly A A' (razPolyPair m F t)).vars ⊆
      Yt.image Sum.inl ∪ Zt.image Sum.inr := by
    refine (vars_evalAuxPoly_subset A A' (vars_razPolyPair_subset t)).trans ?_
    intro v hv
    obtain ⟨x, hxt, rfl⟩ := Finset.mem_image.mp hv
    cases hAx : A x with
    | inl i =>
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, ?_, rfl⟩)
      simp only [Yt, Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [← hAx, Equiv.symm_apply_apply]
    | inr j =>
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, ?_, rfl⟩)
      simp only [Zt, Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [← hAx, Equiv.symm_apply_apply]
  have hle := rank_partialDerivMatrix_le_two_pow_min (F := G) hvars
  obtain ⟨hYc, hZc⟩ := card_balanced_sides A hb
  rw [hYcard, hZcard, hYc, hZc, min_self] at hle
  exact hle

/-- **Inductive Claim 5.3**: For any partition `A : VarPartition m`, any algebraically independent
assignment `A' : AuxVar m → G` over `F`, and any `A`-balanced interval pair `t ∈ ℬ_A`,
`Rank(M_{f_{t, A', A}}) = 2 ^ (l(t) / 2)`. -/
theorem claim_5_3_pair {F G : Type*} [Field F] [Field G] [Algebra F G] {m : ℕ}
    (A : VarPartition m) {A' : AuxVar m → G} (hInd : AlgebraicIndependent F A')
    {t : IntervalPair (2 * m)} (hb : IntervalPair.IsBalanced (signOfPartition A) t) :
    (partialDerivMatrix (evalAuxPoly A A' (razPolyPair m F t))).rank = 2 ^ (t.length / 2) := by
  classical
  have hge : ∀ S : ℕ, ∀ t : IntervalPair (2 * m), t.scaledL = S →
      IntervalPair.IsBalanced (signOfPartition A) t →
      2 ^ (t.length / 2) ≤ (partialDerivMatrix (evalAuxPoly A A' (razPolyPair m F t))).rank := by
    intro S
    induction S using Nat.strong_induction_on with
    | _ S ih =>
      intro t hS hb
      have heven : Even t.length :=
        IntervalPair.even_length_of_isBalanced (signOfPartition_mem A) hb
      by_cases h0 : t.length = 0
      · rw [h0, Nat.zero_div, pow_zero, razPolyPair_of_length_zero h0, map_one]
        let M1 : Matrix (Fin 1) (Fin 1) G :=
          (partialDerivMatrix (1 : MvPolynomial (Fin m ⊕ Fin m) G)).submatrix
            (fun _ => ∅) (fun _ => ∅)
        have hM1 : M1 = 1 := by
          ext i j
          fin_cases i; fin_cases j
          simp [M1]
        have hr1 : M1.rank = 1 := by rw [hM1, Matrix.rank_one, Fintype.card_fin]
        rw [← hr1]
        exact Matrix.rank_submatrix_le _ _ _
      · by_cases h2 : t.length = 2
        · rw [h2, razPolyPair_of_length_two h2, map_add, map_one, map_prod]
          obtain ⟨hYc, hZc⟩ := card_balanced_sides A hb
          rw [h2] at hYc hZc
          obtain ⟨xy, hxy⟩ := Finset.card_eq_one.mp hYc
          obtain ⟨xz, hxz⟩ := Finset.card_eq_one.mp hZc
          have hxy_mem : xy ∈ t.toFinset ∧ (A xy).isLeft = true :=
            Finset.mem_filter.mp (hxy ▸ Finset.mem_singleton_self xy)
          have hxz_mem : xz ∈ t.toFinset ∧ ¬ (A xz).isLeft = true :=
            Finset.mem_filter.mp (hxz ▸ Finset.mem_singleton_self xz)
          have hne : xy ≠ xz := fun h => hxz_mem.2 (h ▸ hxy_mem.2)
          have ht_eq : t.toFinset = {xy, xz} := by
            ext x
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hx
              by_cases hL : (A x).isLeft = true
              · left
                have : x ∈ t.toFinset.filter (fun x => (A x).isLeft = true) :=
                  Finset.mem_filter.mpr ⟨hx, hL⟩
                exact Finset.mem_singleton.mp (hxy ▸ this)
              · right
                have : x ∈ t.toFinset.filter (fun x => ¬ (A x).isLeft = true) :=
                  Finset.mem_filter.mpr ⟨hx, hL⟩
                exact Finset.mem_singleton.mp (hxz ▸ this)
            · rintro (rfl | rfl)
              · exact hxy_mem.1
              · exact hxz_mem.1
          cases hAy : A xy with
          | inr _ => simp [hAy] at hxy_mem
          | inl i =>
            cases hAz : A xz with
            | inl _ => simp [hAz] at hxz_mem
            | inr j =>
              have hprod : ∏ x ∈ t.toFinset, evalAuxPoly A A' (MvPolynomial.X (R := F) (.inl x)) =
                  (MvPolynomial.X (.inl i) : MvPolynomial (Fin m ⊕ Fin m) G) *
                    MvPolynomial.X (.inr j) := by
                rw [ht_eq, Finset.prod_pair hne]
                simp [evalAuxPoly, hAy, hAz]
              rw [hprod]
              let f2 : MvPolynomial (Fin m ⊕ Fin m) G :=
                1 + MvPolynomial.X (.inl i) * MvPolynomial.X (.inr j)
              let rows : Fin 2 → Finset (Fin m) := ![∅, {i}]
              let cols : Fin 2 → Finset (Fin m) := ![∅, {j}]
              have hsub : (partialDerivMatrix f2).submatrix rows cols = 1 := by
                have hm_eq : MvPolynomial.X (.inl i) * MvPolynomial.X (.inr j) =
                    MvPolynomial.monomial (sumMonomial {i} {j}) (1 : G) := by
                  simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, sumMonomial_singleton]
                ext a b
                fin_cases a <;> fin_cases b <;>
                  simp only [Matrix.submatrix_apply, partialDerivMatrix_apply, f2, rows, cols,
                    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply,
                    Fin.zero_eta, Fin.mk_one, hm_eq]
                · have hadd : (1 + MvPolynomial.monomial (sumMonomial {i} {j}) (1 : G)).coeff
                      (sumMonomial ∅ ∅) =
                      (1 : MvPolynomial (Fin m ⊕ Fin m) G).coeff (sumMonomial ∅ ∅) +
                      (MvPolynomial.monomial (sumMonomial {i} {j}) (1 : G)).coeff
                        (sumMonomial ∅ ∅) := by
                    simp [AddMonoidAlgebra.coeff_add]
                  rw [hadd, MvPolynomial.coeff_one, MvPolynomial.coeff_monomial]
                  have h00 : sumMonomial (∅ : Finset (Fin m)) (∅ : Finset (Fin m)) = 0 :=
                    sumMonomial_empty
                  have hne' : sumMonomial ({i} : Finset (Fin m)) ({j} : Finset (Fin m)) ≠ 0 := by
                    intro h0'
                    have hv := congrArg (fun f => f (.inl i)) h0'
                    simp [sumMonomial_inl] at hv
                  simp [h00, hne']
                · have hadd : (1 + MvPolynomial.monomial (sumMonomial {i} {j}) (1 : G)).coeff
                      (sumMonomial ∅ {j}) =
                      (1 : MvPolynomial (Fin m ⊕ Fin m) G).coeff (sumMonomial ∅ {j}) +
                      (MvPolynomial.monomial (sumMonomial {i} {j}) (1 : G)).coeff
                        (sumMonomial ∅ {j}) := by
                    simp [AddMonoidAlgebra.coeff_add]
                  rw [hadd, MvPolynomial.coeff_one, MvPolynomial.coeff_monomial]
                  have h1 : (0 : (Fin m ⊕ Fin m) →₀ ℕ) ≠ sumMonomial ∅ {j} := by
                    intro h0'
                    have hv := congrArg (fun f => f (.inr j)) h0'
                    simp [sumMonomial_inr] at hv
                  have h2' : sumMonomial {i} {j} ≠ sumMonomial ∅ {j} := by
                    intro hEq
                    have hv := congrArg (fun f => f (.inl i)) hEq
                    simp [sumMonomial_inl] at hv
                  simp [h1, h2']
                · have hadd : (1 + MvPolynomial.monomial (sumMonomial {i} {j}) (1 : G)).coeff
                      (sumMonomial {i} ∅) =
                      (1 : MvPolynomial (Fin m ⊕ Fin m) G).coeff (sumMonomial {i} ∅) +
                      (MvPolynomial.monomial (sumMonomial {i} {j}) (1 : G)).coeff
                        (sumMonomial {i} ∅) := by
                    simp [AddMonoidAlgebra.coeff_add]
                  rw [hadd, MvPolynomial.coeff_one, MvPolynomial.coeff_monomial]
                  have h1 : (0 : (Fin m ⊕ Fin m) →₀ ℕ) ≠ sumMonomial {i} ∅ := by
                    intro h0'
                    have hv := congrArg (fun f => f (.inl i)) h0'
                    simp [sumMonomial_inl] at hv
                  have h2' : sumMonomial {i} {j} ≠ sumMonomial {i} ∅ := by
                    intro hEq
                    have hv := congrArg (fun f => f (.inr j)) hEq
                    simp [sumMonomial_inr] at hv
                  simp [h1, h2']
                · have hadd : (1 + MvPolynomial.monomial (sumMonomial {i} {j}) (1 : G)).coeff
                      (sumMonomial {i} {j}) =
                      (1 : MvPolynomial (Fin m ⊕ Fin m) G).coeff (sumMonomial {i} {j}) +
                      (MvPolynomial.monomial (sumMonomial {i} {j}) (1 : G)).coeff
                        (sumMonomial {i} {j}) := by
                    simp [AddMonoidAlgebra.coeff_add]
                  rw [hadd, MvPolynomial.coeff_one, MvPolynomial.coeff_monomial]
                  have h1 : (0 : (Fin m ⊕ Fin m) →₀ ℕ) ≠ sumMonomial {i} {j} := by
                    intro h0'
                    have hv := congrArg (fun f => f (.inl i)) h0'
                    simp [sumMonomial_inl] at hv
                  simp [h1]
              have hr2 : ((partialDerivMatrix f2).submatrix rows cols).rank = 2 := by
                rw [hsub, Matrix.rank_one, Fintype.card_fin]
              simpa [f2, hr2] using Matrix.rank_submatrix_le (partialDerivMatrix f2) rows cols
        · have h4 : 4 ≤ t.length := by obtain ⟨k, hk⟩ := heven; omega
          obtain ⟨q, hq, hb1, hb2, hb3⟩ :=
            exists_mem_validTriples_of_isBalanced (signOfPartition_mem A) hb (by omega)
          have hlt := validTriples_scaledL_lt h4 hq
          have hdisj := validTriples_disjoint hq
          let Bpoly : MvPolynomial (Fin (2 * m) ⊕ AuxVar m) F :=
            razPolyPair m F q.1 * razPolyPair m F q.2.1 * razPolyPair m F q.2.2
          let Cpoly : MvPolynomial (Fin (2 * m) ⊕ AuxVar m) F :=
            ∑ q' ∈ t.validTriples.erase q,
              MvPolynomial.X (Sum.inr (t, q')) *
                razPolyPair m F q'.1 * razPolyPair m F q'.2.1 * razPolyPair m F q'.2.2
          have hsplit_poly : razPolyPair m F t =
              MvPolynomial.X (Sum.inr (t, q)) * Bpoly + Cpoly := by
            rw [razPolyPair_of_four_le heven h4, ← Finset.add_sum_erase _ _ hq]
            simp only [Bpoly, Cpoly, mul_assoc]
          have hB_not : Sum.inr (t, q) ∉ Bpoly.vars := by
            intro hmem
            have hsub : Bpoly.vars ⊆ allowedVars m q.1 ∪ allowedVars m q.2.1 ∪
                allowedVars m q.2.2 := by
              refine (vars_mul _ _).trans (Finset.union_subset_union ?_ (vars_razPolyPair_subset _))
              exact (vars_mul _ _).trans (Finset.union_subset_union
                (vars_razPolyPair_subset _) (vars_razPolyPair_subset _))
            rcases Finset.mem_union.mp (hsub hmem) with h12 | h3
            · rcases Finset.mem_union.mp h12 with h1 | h2
              · exact notMem_allowedVars_of_scaledL_lt hlt.1 q h1
              · exact notMem_allowedVars_of_scaledL_lt hlt.2.1 q h2
            · exact notMem_allowedVars_of_scaledL_lt hlt.2.2 q h3
          have hC_not : Sum.inr (t, q) ∉ Cpoly.vars := by
            intro hmem
            obtain ⟨q', hq', hvq'⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hmem)
            have hne : q' ≠ q := (Finset.mem_erase.mp hq').1
            have hq'_mem : q' ∈ t.validTriples := (Finset.mem_erase.mp hq').2
            have hlt' := validTriples_scaledL_lt h4 hq'_mem
            have hsub : (MvPolynomial.X (R := F) (Sum.inr (t, q')) *
                razPolyPair m F q'.1 * razPolyPair m F q'.2.1 * razPolyPair m F q'.2.2).vars ⊆
                {Sum.inr (t, q')} ∪ allowedVars m q'.1 ∪ allowedVars m q'.2.1 ∪
                  allowedVars m q'.2.2 := by
              refine (vars_mul _ _).trans (Finset.union_subset_union ?_ (vars_razPolyPair_subset _))
              refine (vars_mul _ _).trans (Finset.union_subset_union ?_ (vars_razPolyPair_subset _))
              exact (vars_mul _ _).trans (Finset.union_subset_union
                (vars_X_subset _) (vars_razPolyPair_subset _))
            have hv := hsub hvq'
            simp only [Finset.mem_union, Finset.mem_singleton, Sum.inr.injEq,
              Prod.mk.injEq, true_and] at hv
            rcases hv with ((hEq | h1) | h2) | h3
            · exact hne hEq.symm
            · exact notMem_allowedVars_of_scaledL_lt hlt'.1 q h1
            · exact notMem_allowedVars_of_scaledL_lt hlt'.2.1 q h2
            · exact notMem_allowedVars_of_scaledL_lt hlt'.2.2 q h3
          have hmat_eq : partialDerivMatrix (evalAuxPoly A A' (razPolyPair m F t)) =
              A' (t, q) • (partialDerivMatrix (splitPoly A Bpoly)).map (MvPolynomial.aeval A') +
                (partialDerivMatrix (splitPoly A Cpoly)).map (MvPolynomial.aeval A') := by
            rw [hsplit_poly, map_add, map_mul, proposition_3_1]
            have hX : evalAuxPoly A A' (MvPolynomial.X (R := F) (Sum.inr (t, q))) =
                MvPolynomial.C (A' (t, q)) := by simp [evalAuxPoly]
            rw [hX, MvPolynomial.C_mul', partialDerivMatrix_smul]
            have hB : partialDerivMatrix (evalAuxPoly A A' Bpoly) =
                (partialDerivMatrix (splitPoly A Bpoly)).map (MvPolynomial.aeval A') :=
              (partialDerivMatrix_map_splitPoly A A' Bpoly).symm
            have hC : partialDerivMatrix (evalAuxPoly A A' Cpoly) =
                (partialDerivMatrix (splitPoly A Cpoly)).map (MvPolynomial.aeval A') :=
              (partialDerivMatrix_map_splitPoly A A' Cpoly).symm
            rw [hB, hC]
          have hstep := PaperLib.Matrix.rank_add_smul_ge_of_algebraicIndependent
            hInd (t, q) (partialDerivMatrix (splitPoly A Bpoly))
            (partialDerivMatrix (splitPoly A Cpoly))
            (fun S T => notMem_vars_coeff_splitPoly A (t, q) hB_not (sumMonomial S T))
            (fun S T => notMem_vars_coeff_splitPoly A (t, q) hC_not (sumMonomial S T))
          rw [← hmat_eq] at hstep
          have hB_map : (partialDerivMatrix (splitPoly A Bpoly)).map (MvPolynomial.aeval A') =
              partialDerivMatrix (evalAuxPoly A A' Bpoly) :=
            partialDerivMatrix_map_splitPoly A A' Bpoly
          rw [hB_map] at hstep
          have himg_disj : ∀ {u v : IntervalPair (2 * m)}, Disjoint u.toFinset v.toFinset →
              Disjoint (u.toFinset.image A) (v.toFinset.image A) := by
            intro u v huv
            rw [Finset.disjoint_left]
            intro y hy1 hy2
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy1
            obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hy2
            exact Finset.disjoint_left.mp huv ha (A.injective hab ▸ hb)
          have hv1 := vars_evalAuxPoly_subset A A' (vars_razPolyPair_subset (R := F) q.1)
          have hv2 := vars_evalAuxPoly_subset A A' (vars_razPolyPair_subset (R := F) q.2.1)
          have hv3 := vars_evalAuxPoly_subset A A' (vars_razPolyPair_subset (R := F) q.2.2)
          have hd12 : Disjoint (evalAuxPoly A A' (razPolyPair m F q.1)).vars
              (evalAuxPoly A A' (razPolyPair m F q.2.1)).vars :=
            (himg_disj hdisj.1).mono hv1 hv2
          have hd12_3 : Disjoint
              (evalAuxPoly A A' (razPolyPair m F q.1) *
                evalAuxPoly A A' (razPolyPair m F q.2.1)).vars
              (evalAuxPoly A A' (razPolyPair m F q.2.2)).vars :=
            Disjoint.mono_left (vars_mul _ _) (Finset.disjoint_union_left.mpr
              ⟨(himg_disj hdisj.2.2).mono hv1 hv3, (himg_disj hdisj.2.1).mono hv2 hv3⟩)
          have hBrank : (partialDerivMatrix (evalAuxPoly A A' Bpoly)).rank =
              (partialDerivMatrix (evalAuxPoly A A' (razPolyPair m F q.1))).rank *
              (partialDerivMatrix (evalAuxPoly A A' (razPolyPair m F q.2.1))).rank *
              (partialDerivMatrix (evalAuxPoly A A' (razPolyPair m F q.2.2))).rank := by
            simp only [Bpoly, map_mul]
            rw [proposition_3_2 hd12_3, proposition_3_2 hd12]
          have hr1 := ih q.1.scaledL (hS ▸ hlt.1) q.1 rfl hb1
          have hr2 := ih q.2.1.scaledL (hS ▸ hlt.2.1) q.2.1 rfl hb2
          have hr3 := ih q.2.2.scaledL (hS ▸ hlt.2.2) q.2.2 rfl hb3
          have hlen_part : q.1.length + q.2.1.length + q.2.2.length = t.length :=
            (IntervalPair.validTriples_isPartition3 hq).length_eq
          have he1 := IntervalPair.even_length_of_isBalanced (signOfPartition_mem A) hb1
          have he2 := IntervalPair.even_length_of_isBalanced (signOfPartition_mem A) hb2
          have he3 := IntervalPair.even_length_of_isBalanced (signOfPartition_mem A) hb3
          have hdiv_add : q.1.length / 2 + q.2.1.length / 2 + q.2.2.length / 2 = t.length / 2 := by
            obtain ⟨k1, hk1⟩ := he1
            obtain ⟨k2, hk2⟩ := he2
            obtain ⟨k3, hk3⟩ := he3
            omega
          calc 2 ^ (t.length / 2)
              = 2 ^ (q.1.length / 2) * 2 ^ (q.2.1.length / 2) * 2 ^ (q.2.2.length / 2) := by
                rw [← pow_add, ← pow_add, hdiv_add]
            _ ≤ (partialDerivMatrix (evalAuxPoly A A' (razPolyPair m F q.1))).rank *
                (partialDerivMatrix (evalAuxPoly A A' (razPolyPair m F q.2.1))).rank *
                (partialDerivMatrix (evalAuxPoly A A' (razPolyPair m F q.2.2))).rank :=
                Nat.mul_le_mul (Nat.mul_le_mul hr1 hr2) hr3
            _ = (partialDerivMatrix (evalAuxPoly A A' Bpoly)).rank := hBrank.symm
            _ ≤ (partialDerivMatrix (evalAuxPoly A A' (razPolyPair m F t))).rank := hstep
  exact le_antisymm (rank_evalAuxPoly_razPolyPair_le A A' hb) (hge t.scaledL t rfl hb)

/-- **Claim 5.3**: Over any field extension `G ⊇ F`, for any partition `A : VarPartition m` and any
algebraically independent assignment `A' : AuxVar m → G` over `F`, the partial-derivatives matrix
of `f_{A', A}` has full rank `2 ^ m`. -/
theorem claim_5_3 {F G : Type*} [Field F] [Field G] [Algebra F G] {m : ℕ}
    (A : VarPartition m) {A' : AuxVar m → G} (hInd : AlgebraicIndependent F A') :
    (partialDerivMatrix (evalAuxPoly A A' (razPoly m F))).rank = 2 ^ m := by
  have h := claim_5_3_pair A hInd (isBalanced_full_signOfPartition A)
  rw [IntervalPair.length_full] at h
  rw [razPoly_eq_full]
  simpa using h

/-- Connecting `substAuxPoly` on `razPolyFin m F` with `evalAuxPoly` on `razPoly m F`. -/
private theorem applyPartitionPoly_substAuxPoly_razPolyFin {F G : Type*}
    [CommSemiring F] [CommSemiring G] [Algebra F G] {m : ℕ}
    (A : VarPartition m) (A' : AuxVar m → G) :
    applyPartitionPoly A (substAuxPoly (A' ∘ (auxVarEquiv m).symm) (razPolyFin m F)) =
      evalAuxPoly A A' (razPoly m F) := by
  let e : Fin (2 * m) ⊕ AuxVar m → Fin (2 * m + numAuxVars m) := totalVarEquiv m
  rw [razPolyFin_eq_rename]
  change applyPartitionPoly A (substAuxPoly (A' ∘ (auxVarEquiv m).symm)
      (MvPolynomial.rename e (razPoly m F))) = evalAuxPoly A A' (razPoly m F)
  rw [substAuxPoly_rename, applyPartitionPoly_aeval]
  refine AlgHom.congr_fun ?_ (razPoly m F)
  apply MvPolynomial.algHom_ext
  rintro (x | a)
  · simp only [e, MvPolynomial.aeval_X, totalVarEquiv_inl_val, x.2, ↓reduceDIte, Fin.eta,
      MvPolynomial.rename_X, evalAuxPoly, Sum.elim_inl]
  · have hnot : ¬ (2 * m + (auxVarEquiv m a).1 < 2 * m) := by omega
    simp only [e, MvPolynomial.aeval_X, totalVarEquiv_inr_val, hnot, ↓reduceDIte,
      Nat.add_sub_cancel_left, Fin.eta, Function.comp_apply, Equiv.symm_apply_apply,
      MvPolynomial.rename_C, evalAuxPoly, Sum.elim_inr]

/-- **Quantitative Corollary 5.4**: Over any field `F`, for any `m ≥ cor36Threshold`, every
multilinear formula `Φ` computing `razPolyFin m F` has
`Φ.nodeCount > (2 * m) ^ (1e-6 * log (2 * m)) / 2`. -/
theorem corollary_5_4_quant {F : Type*} [Field F] {m : ℕ} (hm : cor36Threshold ≤ m)
    {Φ : Formula (arithSignature F) (numVars m)}
    (hml : FormulaIsMultilinear Φ) (hcomp : formulaPoly Φ = razPolyFin m F) :
    ((2 * m : ℕ) : ℝ) ^ ((1e-6 : ℝ) * Real.log (2 * m : ℕ)) / 2 < (Φ.nodeCount : ℝ) := by
  classical
  let R := MvPolynomial (AuxVar m) F
  let G := FractionRing R
  let A' : AuxVar m → G := fun a => algebraMap R G (MvPolynomial.X a)
  have hInd : AlgebraicIndependent F A' := by
    rw [algebraicIndependent_iff]
    intro p hp
    have haeval : MvPolynomial.aeval A' p = algebraMap R G p := by
      let φ : R →ₐ[F] G := IsScalarTower.toAlgHom F R G
      change MvPolynomial.aeval A' p = φ p
      have hEq : MvPolynomial.aeval A' = φ := by
        apply MvPolynomial.algHom_ext
        intro a
        simp only [MvPolynomial.aeval_X, A', φ]
        rfl
      rw [hEq]
    rw [haeval] at hp
    exact IsFractionRing.injective R G (by simpa using hp)
  let A'fin : Fin (numAuxVars m) → G := A' ∘ (auxVarEquiv m).symm
  have hprob1 : probHighRank m (substAuxPoly A'fin (razPolyFin m F)) = 1 := by
    refine probHighRank_eq_one_of_forall fun A => ?_
    rw [applyPartitionPoly_substAuxPoly_razPolyFin A A', claim_5_3 A hInd]
    push_cast
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : 0 ≤ (m : ℝ) ^ ((1 : ℝ) / 8) / 2 := by positivity
    linarith
  have hhr : ((2 * m : ℕ) : ℝ) ^ (-(1 / 256 : ℝ) * Real.log (2 * m : ℕ)) <
      probHighRank m (substAuxPoly A'fin (razPolyFin m F)) := by
    rw [hprob1]
    have h2m_gt1 : (1 : ℝ) < ((2 * m : ℕ) : ℝ) := by
      have hm_pow : 2 ^ 3000000 ≤ m := cor36Threshold_eq ▸ hm
      have hm1 : 1 ≤ m := le_trans (one_le_pow₀ (by decide : 1 ≤ 2)) hm_pow
      have hgt : 1 < 2 * m := by clear hm hm_pow; omega
      exact_mod_cast hgt
    have hlog_pos : 0 < Real.log (2 * m : ℕ) := Real.log_pos h2m_gt1
    exact Real.rpow_lt_one_of_one_lt_of_neg h2m_gt1 (by nlinarith)
  exact corollary_3_8_quant hm A'fin hhr hml hcomp

/-- **Corollary 5.4**: Over any field `F`, every multilinear formula for `razPolyFin m F`
(in `n = numVars m` variables) has size at least `n ^ (1e-10 * log n)` for all
`m ≥ cor36Threshold`. -/
theorem corollary_5_4 {F : Type*} [Field F] {m : ℕ} (hm : cor36Threshold ≤ m)
    {Φ : Formula (arithSignature F) (numVars m)}
    (hml : FormulaIsMultilinear Φ) (hcomp : formulaPoly Φ = razPolyFin m F) :
    ((numVars m : ℕ) : ℝ) ^ ((1e-10 : ℝ) * Real.log (numVars m : ℕ)) ≤ (Φ.nodeCount : ℝ) := by
  have hq := corollary_5_4_quant hm hml hcomp
  have hm4 : 4 ≤ m := by
    have hm_pow : 2 ^ 3000000 ≤ m := cor36Threshold_eq ▸ hm
    have h4 : 4 = 2 ^ 2 := by norm_num
    have h2 : 2 ^ 2 ≤ 2 ^ 3000000 :=
      pow_le_pow_right₀ (by decide : 1 ≤ 2) (by decide : 2 ≤ 3000000)
    exact (h4.le.trans h2).trans hm_pow
  have hnv_le : numVars m ≤ (2 * m) ^ 32 := by
    have h1 := numVars_le m
    have h4 : 2 * m ≤ (2 * m) ^ 31 := by
      calc 2 * m = (2 * m) ^ 1 := (pow_one _).symm
        _ ≤ (2 * m) ^ 31 := Nat.pow_le_pow_right (by omega) (by omega)
    have h5 : (2 * m + 1) ^ 16 ≤ (2 * m) ^ 31 := by
      have hbase : 2 * m + 1 ≤ 3 * m := by omega
      have h3m : (3 * m) ^ 16 ≤ (2 * m) ^ 31 := by
        have h3_16 : (3 : ℕ) ^ 16 ≤ 2 ^ 31 * 4 ^ 15 := by norm_num
        have hm15 : 4 ^ 15 ≤ m ^ 15 := Nat.pow_le_pow_left hm4 15
        calc (3 * m) ^ 16 = 3 ^ 16 * m ^ 16 := mul_pow 3 m 16
          _ ≤ (2 ^ 31 * 4 ^ 15) * m ^ 16 := Nat.mul_le_mul_right _ h3_16
          _ ≤ (2 ^ 31 * m ^ 15) * m ^ 16 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm15)
          _ = (2 * m) ^ 31 := by ring
      exact (Nat.pow_le_pow_left hbase 16).trans h3m
    have h6 : (2 * m) ^ 31 + (2 * m) ^ 31 ≤ (2 * m) ^ 32 := by
      have : 2 ≤ 2 * m := by omega
      calc (2 * m) ^ 31 + (2 * m) ^ 31 = 2 * (2 * m) ^ 31 := by ring
        _ ≤ (2 * m) * (2 * m) ^ 31 := Nat.mul_le_mul_right _ this
        _ = (2 * m) ^ 32 := by ring
    omega
  have h2m_gt1 : (1 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 2 * m)
  have hnv_gt1 : (1 : ℝ) < ((numVars m : ℕ) : ℝ) := by
    have : 2 * m ≤ numVars m := Nat.le_add_right _ _
    exact_mod_cast (by omega : 1 < numVars m)
  have hlog_le : Real.log (numVars m : ℕ) ≤ 32 * Real.log (2 * m : ℕ) := by
    have hR : ((numVars m : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) ^ (32 : ℕ) := by exact_mod_cast hnv_le
    have := Real.log_le_log (by positivity) hR
    rwa [Real.log_pow] at this
  have hlog2_lo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
      have he : Real.exp 1 < 4 := by have := Real.exp_one_lt_d9; linarith only [this]
      nlinarith only [hsq, he, Real.exp_pos (1 / 2 : ℝ)]
    have := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  have hlog2m_lo : (1500000 : ℝ) ≤ Real.log (2 * m : ℕ) := by
    have hpow : (2 : ℝ) ^ (3000000 + 1 : ℕ) ≤ ((2 * m : ℕ) : ℝ) := by
      have hm_pow : 2 ^ 3000000 ≤ m := cor36Threshold_eq ▸ hm
      have hnat : 2 ^ (3000000 + 1) ≤ 2 * m := by
        rw [pow_succ']
        exact Nat.mul_le_mul_left 2 hm_pow
      exact_mod_cast hnat
    have h1 := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at h1
    simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h1
    nlinarith only [h1, hlog2_lo]
  have hcmp : ((numVars m : ℕ) : ℝ) ^ ((1e-10 : ℝ) * Real.log (numVars m : ℕ)) ≤
      ((2 * m : ℕ) : ℝ) ^ ((1e-6 : ℝ) * Real.log (2 * m : ℕ)) / 2 := by
    have hlog_nv_nn : 0 ≤ Real.log (numVars m : ℕ) := Real.log_nonneg (le_of_lt hnv_gt1)
    have hstep1 : ((numVars m : ℕ) : ℝ) ^ ((1e-10 : ℝ) * Real.log (numVars m : ℕ)) ≤
        (((2 * m : ℕ) : ℝ) ^ (32 : ℝ)) ^ ((1e-10 : ℝ) * (32 * Real.log (2 * m : ℕ))) := by
      calc ((numVars m : ℕ) : ℝ) ^ ((1e-10 : ℝ) * Real.log (numVars m : ℕ))
          ≤ (((2 * m : ℕ) : ℝ) ^ (32 : ℕ)) ^ ((1e-10 : ℝ) * Real.log (numVars m : ℕ)) :=
            Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnv_le) (by positivity)
        _ = (((2 * m : ℕ) : ℝ) ^ (32 : ℝ)) ^ ((1e-10 : ℝ) * Real.log (numVars m : ℕ)) := by
            rw [← Real.rpow_natCast ((2 * m : ℕ) : ℝ) 32]; norm_cast
        _ ≤ (((2 * m : ℕ) : ℝ) ^ (32 : ℝ)) ^ ((1e-10 : ℝ) * (32 * Real.log (2 * m : ℕ))) := by
            refine Real.rpow_le_rpow_of_exponent_le ?_ (by linarith only [hlog_le])
            exact Real.one_le_rpow (le_of_lt h2m_gt1) (by norm_num)
    rw [← Real.rpow_mul (by positivity)] at hstep1
    have h2le : (2 : ℝ) ≤ ((2 * m : ℕ) : ℝ) ^ ((8e-7 : ℝ) * Real.log (2 * m : ℕ)) := by
      have h2m_ge2 : (2 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by
        exact_mod_cast (by clear hm; omega : 2 ≤ 2 * m)
      calc (2 : ℝ) ≤ ((2 * m : ℕ) : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; exact h2m_ge2
        _ ≤ ((2 * m : ℕ) : ℝ) ^ ((8e-7 : ℝ) * Real.log (2 * m : ℕ)) :=
            Real.rpow_le_rpow_of_exponent_le (le_of_lt h2m_gt1) (by linarith only [hlog2m_lo])
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    calc ((numVars m : ℕ) : ℝ) ^ ((1e-10 : ℝ) * Real.log (numVars m : ℕ)) * 2
        ≤ ((2 * m : ℕ) : ℝ) ^ (32 * ((1e-10 : ℝ) * (32 * Real.log (2 * m : ℕ)))) *
            ((2 * m : ℕ) : ℝ) ^ ((8e-7 : ℝ) * Real.log (2 * m : ℕ)) :=
          mul_le_mul hstep1 h2le (by positivity) (by positivity)
      _ = ((2 * m : ℕ) : ℝ) ^
            ((32 * (1e-10 : ℝ) * 32 + 8e-7) * Real.log (2 * m : ℕ)) := by
          rw [← Real.rpow_add (by positivity)]; congr 1; ring
      _ ≤ ((2 * m : ℕ) : ℝ) ^ ((1e-6 : ℝ) * Real.log (2 * m : ℕ)) := by
          refine Real.rpow_le_rpow_of_exponent_le (le_of_lt h2m_gt1) ?_
          linarith only [hlog2m_lo]
  exact hcmp.trans (le_of_lt hq)

end Claim5_3AndCorollary5_4

/-! ### Section 5.4 & Section 1.3: Explicit Polynomial Family and Theorem 1.1 -/

section Theorem1_1

/-- Largest parameter `m ≤ N` with `numVars m ≤ N` (or `0` if `N = 0`). -/
@[expose] def explicitM (N : ℕ) : ℕ :=
  if h : ((Finset.range (N + 1)).filter fun m => numVars m ≤ N).Nonempty then
    ((Finset.range (N + 1)).filter fun m => numVars m ≤ N).max' h
  else 0

/-- For `1 ≤ N`, `numVars (explicitM N) ≤ N`. -/
theorem numVars_explicitM_le {N : ℕ} (hN : 1 ≤ N) : numVars (explicitM N) ≤ N := by
  have h0 : 0 ∈ (Finset.range (N + 1)).filter fun m => numVars m ≤ N := by
    rw [Finset.mem_filter, Finset.mem_range]
    have hnv0 : numVars 0 ≤ 1 := by
      have := numVars_le 0; omega
    exact ⟨by omega, by omega⟩
  have hne : ((Finset.range (N + 1)).filter fun m => numVars m ≤ N).Nonempty := ⟨0, h0⟩
  simp only [explicitM, hne, ↓reduceDIte]
  exact (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2

/-- For `1 ≤ N`, `N < numVars (explicitM N + 1)`. -/
theorem lt_numVars_explicitM_succ {N : ℕ} (hN : 1 ≤ N) : N < numVars (explicitM N + 1) := by
  have h0 : 0 ∈ (Finset.range (N + 1)).filter fun m => numVars m ≤ N := by
    rw [Finset.mem_filter, Finset.mem_range]
    have hnv0 : numVars 0 ≤ 1 := by have := numVars_le 0; omega
    exact ⟨by omega, by omega⟩
  have hne : ((Finset.range (N + 1)).filter fun m => numVars m ≤ N).Nonempty := ⟨0, h0⟩
  by_contra hle
  push Not at hle
  have hm_lt : explicitM N + 1 < N + 1 := by
    have h2 : 2 * (explicitM N + 1) ≤ numVars (explicitM N + 1) := Nat.le_add_right _ _
    omega
  have hmem : explicitM N + 1 ∈ (Finset.range (N + 1)).filter fun m => numVars m ≤ N :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt, hle⟩
  have hmax : explicitM N + 1 ≤
      ((Finset.range (N + 1)).filter fun m => numVars m ≤ N).max' hne :=
    Finset.le_max' _ _ hmem
  have hEq : explicitM N = ((Finset.range (N + 1)).filter fun m => numVars m ≤ N).max' hne := by
    simp [explicitM, hne]
  omega

/-- Explicit multilinear `{0, 1}`-coefficient polynomial `explicitPoly N F` in `N` variables,
obtained by embedding `razPolyFin (explicitM N) F` into `Fin N` via `Fin.castLE` (and `0` for
`N = 0`). -/
@[expose] noncomputable def explicitPoly (N : ℕ) (F : Type*) [CommSemiring F] :
    MvPolynomial (Fin N) F :=
  if h : numVars (explicitM N) ≤ N then
    MvPolynomial.rename (Fin.castLE h) (razPolyFin (explicitM N) F)
  else 0

/-- `explicitPoly N F` is always multilinear. -/
theorem isMultilinearPoly_explicitPoly (N : ℕ) (F : Type*) [CommSemiring F] :
    IsMultilinearPoly (explicitPoly N F) := by
  unfold explicitPoly
  split_ifs with h
  · exact isMultilinearPoly_razPolyFin.rename_of_injective (Fin.castLE_injective h)
  · exact isMultilinearPoly_zero

/-- Every coefficient of `explicitPoly N F` is `0` or `1`. -/
theorem coeff_explicitPoly_zero_or_one (N : ℕ) (F : Type*) [CommSemiring F]
    (d : Fin N →₀ ℕ) :
    (explicitPoly N F).coeff d = 0 ∨ (explicitPoly N F).coeff d = 1 := by
  unfold explicitPoly
  split_ifs with h
  · by_cases hex : ∃ d₀ : Fin (numVars (explicitM N)) →₀ ℕ,
        Finsupp.mapDomain (Fin.castLE h) d₀ = d
    · obtain ⟨d₀, rfl⟩ := hex
      rw [MvPolynomial.coeff_rename_mapDomain (Fin.castLE h) (Fin.castLE_injective h)]
      exact coeff_razPolyFin_zero_or_one d₀
    · left
      rw [MvPolynomial.coeff_rename_eq_zero]
      intro d₀ hd₀
      exact False.elim (hex ⟨d₀, hd₀⟩)
  · left; simp

/-- Helper: `Program.depths` is invariant under `Program.mapInputs`. -/
private theorem depths_mapInputs {σ : Signature} {n n' g : ℕ} (f : Fin n → Fin n')
    (p : Program σ n g) (k : Fin g) :
    (p.mapInputs f).depths k = p.depths k := by
  induction p with
  | empty => exact k.elim0
  | @gate g₀ p₀ line ih =>
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp only [Program.mapInputs_gate, Program.depths, Fin.lastCases_last, Line.depth]
      congr 1
      rcases line with ⟨op, wires⟩
      dsimp only [Line.mapInputs]
      congr 1
      funext depth arg
      congr 1
      cases harg : wires arg with
      | input i => simp only [Function.comp_apply, harg, Wire.mapInputs]; rfl
      | gate j => simp only [Function.comp_apply, harg, Wire.mapInputs, Wire.elim, ih j]
    · simp only [Program.mapInputs_gate, Program.depths, Fin.lastCases_castSucc]
      exact ih j

/-- Helper: `Program.wireDepths` is invariant under `Program.mapInputs`. -/
private theorem wireDepths_mapInputs {σ : Signature} {n n' g : ℕ} (f : Fin n → Fin n')
    (p : Program σ n g) (w : Wire n g) :
    (p.mapInputs f).wireDepths (w.mapInputs f) = p.wireDepths w := by
  cases w with
  | input i => rfl
  | gate k => exact depths_mapInputs f p k

/-- Helper: `Circuit.depth` is invariant under `Circuit.mapInputs`. -/
private theorem depth_mapInputs {σ : Signature} {n n' m : ℕ} (f : Fin n → Fin n')
    (c : Circuit σ n m) :
    (c.mapInputs f).depth = c.depth := by
  have hout (j : Fin m) : (c.mapInputs f).outputDepths j = c.outputDepths j :=
    wireDepths_mapInputs f c.program (c.outputs j)
  refine le_antisymm ?_ ?_
  · exact (c.mapInputs f).depth_le_iff.mpr fun j => (hout j).le.trans (c.outputDepths_le_depth j)
  · exact c.depth_le_iff.mpr fun j => (hout j).ge.trans ((c.mapInputs f).outputDepths_le_depth j)

/-- Helper: `Program.wireSupport` under `Program.mapInputs` is `Finset.image f`. -/
private theorem wireSupport_mapInputs {σ : Signature} {n n' g : ℕ} (f : Fin n → Fin n')
    (p : Program σ n g) (w : Wire n g) :
    (p.mapInputs f).wireSupport (w.mapInputs f) = (p.wireSupport w).image f := by
  classical
  induction p with
  | empty =>
    cases w with
    | input i => simp [Program.wireSupport_input, Wire.mapInputs]
    | gate k => exact k.elim0
  | @gate g₀ p₀ line ih =>
    induction w using Wire.lastCases with
    | last =>
      have hlast : (Wire.gate (Fin.last g₀)).mapInputs f = Wire.gate (Fin.last g₀) := rfl
      rw [Program.mapInputs_gate, hlast, Program.wireSupport_gate_last,
        Program.wireSupport_gate_last]
      ext y
      simp only [Line.mem_inputSupport, Line.mapInputs_wires, Function.comp_apply,
        Finset.mem_image]
      constructor
      · rintro ⟨arg, harg⟩
        rw [ih (line.wires arg)] at harg
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp harg
        exact ⟨x, ⟨arg, hx⟩, rfl⟩
      · rintro ⟨x, ⟨arg, hx⟩, rfl⟩
        refine ⟨arg, ?_⟩
        rw [ih (line.wires arg)]
        exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    | castSucc w₀ =>
      have hcs : w₀.castSucc.mapInputs f = (w₀.mapInputs f).castSucc := by
        cases w₀ <;> rfl
      rw [Program.mapInputs_gate, hcs, Program.wireSupport_gate_castSucc,
        Program.wireSupport_gate_castSucc]
      exact ih w₀

/-- Helper: `Program.lines` commutes with `Program.mapInputs`. -/
private theorem lines_mapInputs {σ : Signature} {n n' g : ℕ} (f : Fin n → Fin n')
    (p : Program σ n g) (k : Fin g) :
    (p.mapInputs f).lines k = (p.lines k).mapInputs f := by
  induction p with
  | empty => exact k.elim0
  | @gate g₀ p₀ line ih =>
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp only [Program.mapInputs_gate, Program.lines_gate_last]
      rcases line with ⟨op, wires⟩
      simp only [Line.mapWires, Line.mapInputs]
      congr 1
      funext arg
      simp only [Function.comp_apply, Wire.Renaming.castSucc_apply]
      cases wires arg <;> rfl
    · simp only [Program.mapInputs_gate, Program.lines_gate_castSucc, ih j]
      rcases p₀.lines j with ⟨op, wires⟩
      simp only [Line.mapWires, Line.mapInputs]
      congr 1
      funext arg
      simp only [Function.comp_apply, Wire.Renaming.castSucc_apply]
      cases wires arg <;> rfl

/-- Injective `Circuit.mapInputs` preserves syntactic multilinearity. -/
private theorem circuitIsSyntacticMultilinear_mapInputs {F : Type*} {n n' m : ℕ}
    {f : Fin n → Fin n'} (hf : Function.Injective f)
    {c : Circuit (arithSignature F) n m} (hsyn : CircuitIsSyntacticMultilinear c) :
    CircuitIsSyntacticMultilinear (c.mapInputs f) := by
  classical
  intro k
  have hk := hsyn k
  simp only [Circuit.mapInputs_program, lines_mapInputs]
  generalize c.program.lines k = line at hk ⊢
  rcases line with ⟨op, wires⟩
  cases op with
  | const _ => trivial
  | add => trivial
  | mul =>
    dsimp only [Line.mapInputs] at hk ⊢
    simp only [Function.comp_apply, wireSupport_mapInputs]
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy1
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hy2
    exact Finset.disjoint_left.mp hk ha (hf hab ▸ hb)

/-- `Circuit.polynomial` transforms by `MvPolynomial.rename f` under `Circuit.mapInputs f`. -/
private theorem polynomial_mapInputs {F : Type*} [CommSemiring F] {n n' : ℕ}
    (f : Fin n → Fin n') (c : Circuit (arithSignature F) n 1) :
    (c.mapInputs f).polynomial 0 = MvPolynomial.rename f (c.polynomial 0) := by
  let hhom : Homomorphism (arithInterpretationWith F (C (σ := Fin n)))
      (arithInterpretationWith F (C (σ := Fin n'))) :=
    { map := MvPolynomial.rename f
      homomorphic := fun op args => by
        cases op with
        | const c' => simp [arithInterpretationWith]
        | add => simp [arithInterpretationWith, map_add]
        | mul => simp [arithInterpretationWith, map_mul] }
  change (c.mapInputs f).eval (arithInterpretationWith F C) X 0 =
    MvPolynomial.rename f (c.eval (arithInterpretationWith F C) X 0)
  rw [Circuit.eval_mapInputs]
  have htrace := congrFun (c.program.map_trace hhom X) (c.outputs 0)
  have hX : hhom.map ∘ (X : Fin n → MvPolynomial (Fin n) F) = X ∘ f := by
    funext i; simp [hhom]
  rw [hX] at htrace
  exact htrace.symm

/-- Universal lower-bound threshold for Theorem 1.1: `N₀ = (2 * cor36Threshold + 4) ^ 16`. -/
def thm11Threshold : ℕ := (2 * cor36Threshold + 4) ^ 16

/-- **Theorem 1.1 (Separation of Multilinear Circuit and Formula Size)**:
Over ANY field `F`, the explicit polynomial family `explicitPoly N F` is multilinear with
coefficients in `{0, 1}`, and satisfies:
* **(a) Polynomial-size `O(log² N)`-depth multilinear circuit**: for all `N ≥ 2`, there exists a
  syntactic multilinear (hence multilinear) arithmetic circuit `c` computing `explicitPoly N F`
  with `c.size ≤ 524288 * N ^ 16` and `c.depth ≤ 1088 * (log N) ^ 2`.
* **(b) Super-polynomial multilinear formula lower bound**: for all `N ≥ thm11Threshold`, every
  multilinear arithmetic formula `Φ` computing `explicitPoly N F` has
  `Φ.nodeCount ≥ N ^ (1e-10 * log N)`. -/
theorem theorem_1_1 (F : Type*) [Field F] (N : ℕ) :
    IsMultilinearPoly (explicitPoly N F) ∧
    (∀ d, (explicitPoly N F).coeff d = 0 ∨ (explicitPoly N F).coeff d = 1) ∧
    (2 ≤ N →
      ∃ c : Circuit (arithSignature F) N 1,
        CircuitIsSyntacticMultilinear c ∧
        CircuitIsMultilinear c ∧
        c.polynomial 0 = explicitPoly N F ∧
        c.size ≤ 524288 * N ^ 16 ∧
        (c.depth : ℝ) ≤ 1088 * (Real.log (N : ℝ)) ^ 2) ∧
    (thm11Threshold ≤ N →
      ∀ Φ : Formula (arithSignature F) N,
        FormulaIsMultilinear Φ → formulaPoly Φ = explicitPoly N F →
          (N : ℝ) ^ ((1e-10 : ℝ) * Real.log (N : ℝ)) ≤ (Φ.nodeCount : ℝ)) := by
  refine ⟨isMultilinearPoly_explicitPoly N F, coeff_explicitPoly_zero_or_one N F, ?_, ?_⟩
  · -- Part (a): polynomial-size, O(log² N)-depth syntactic multilinear circuit
    intro hN2
    have hN1 : 1 ≤ N := by omega
    have hle : numVars (explicitM N) ≤ N := numVars_explicitM_le hN1
    obtain ⟨c₀, hsyn₀, _, hpoly₀, hsz₀, hdep0, hdep1⟩ := corollary_5_2 (F := F) (explicitM N)
    let c := c₀.mapInputs (Fin.castLE hle)
    have hsyn : CircuitIsSyntacticMultilinear c :=
      circuitIsSyntacticMultilinear_mapInputs (Fin.castLE_injective hle) hsyn₀
    refine ⟨c, hsyn, hsyn.isMultilinear, ?_, ?_, ?_⟩
    · rw [polynomial_mapInputs, hpoly₀, explicitPoly]
      simp only [hle, ↓reduceDIte]
    · have h2m : 2 * explicitM N ≤ N := (Nat.le_add_right _ _).trans hle
      have hbase : 2 * explicitM N + 1 ≤ 2 * N := by omega
      calc c.size = c₀.size := Circuit.mapInputs_size (Fin.castLE hle) c₀
        _ ≤ 8 * (2 * explicitM N + 1) ^ 16 := hsz₀
        _ ≤ 8 * (2 * N) ^ 16 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hbase 16)
        _ = 524288 * N ^ 16 := by ring
    · rw [depth_mapInputs]
      by_cases hm0 : explicitM N = 0
      · have hd2 : (c₀.depth : ℝ) ≤ 2 := by exact_mod_cast hdep0 hm0
        have hlog2_lo : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
            have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
            have he : Real.exp 1 < 4 := by have := Real.exp_one_lt_d9; linarith only [this]
            nlinarith only [hsq, he, Real.exp_pos (1 / 2 : ℝ)]
          have := Real.log_le_log (Real.exp_pos _) h1
          rwa [Real.log_exp] at this
        have hlogN : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) :=
          hlog2_lo.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hN2))
        nlinarith only [hd2, hlogN]
      · have hm1 : 1 ≤ explicitM N := by omega
        have h2m : 2 * explicitM N ≤ N := (Nat.le_add_right _ _).trans hle
        have hlog_le : Real.log ((2 * explicitM N : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast h2m)
        have hlog_nn : 0 ≤ Real.log ((2 * explicitM N : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * explicitM N))
        have hsq : (Real.log ((2 * explicitM N : ℕ) : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 := by
          nlinarith only [hlog_le, hlog_nn]
        exact (hdep1 hm1).trans (by nlinarith only [hsq])
  · -- Part (b): N^(Ω(log N)) multilinear formula lower bound
    intro hN_th Φ hml hcomp
    have hN1 : 1 ≤ N := le_trans (Nat.one_le_pow 16 _ (by omega)) hN_th
    have hle : numVars (explicitM N) ≤ N := numVars_explicitM_le hN1
    have hlt_succ : N < numVars (explicitM N + 1) := lt_numVars_explicitM_succ hN1
    let m := explicitM N
    have hsucc_bound : numVars (m + 1) ≤ (2 * m + 4) ^ 16 := by
      have h1 := numVars_le (m + 1)
      have h2 : (2 * m + 3) ^ 16 + 2 * (m + 1) ≤ (2 * m + 4) ^ 16 := by
        have ha : 1 ≤ 2 * m + 3 := by omega
        have hbin : (2 * m + 3) ^ 16 + (2 * m + 3) ≤ (2 * m + 4) ^ 16 := by
          have hstep : ∀ a : ℕ, 1 ≤ a → a ^ 16 + a ≤ (a + 1) ^ 16 := by
            intro a _
            have hpow : a ^ 16 + 16 * a ^ 15 ≤ (a + 1) ^ 16 := by
              have hrec : ∀ k : ℕ, a ^ k + k * a ^ (k - 1) ≤ (a + 1) ^ k := by
                intro k
                induction k with
                | zero => simp
                | succ k ih =>
                  cases k with
                  | zero => simp
                  | succ k' =>
                    have hmul : (a ^ (k' + 1) + (k' + 1) * a ^ k') * (a + 1) ≤
                        (a + 1) ^ (k' + 1) * (a + 1) :=
                      Nat.mul_le_mul_right (a + 1) ih
                    have hexp : a ^ (k' + 2) + (k' + 2) * a ^ (k' + 1) ≤
                        (a ^ (k' + 1) + (k' + 1) * a ^ k') * (a + 1) := by
                      have hcalc : (a ^ (k' + 1) + (k' + 1) * a ^ k') * (a + 1) =
                          a ^ (k' + 2) + (k' + 2) * a ^ (k' + 1) + (k' + 1) * a ^ k' := by ring
                      omega
                    exact hexp.trans (by simpa [pow_succ] using hmul)
              simpa using hrec 16
            have ha15 : a ≤ a ^ 15 := Nat.le_self_pow (by omega) a
            omega
          exact hstep (2 * m + 3) ha
        omega
      rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega] at h1
      clear hN_th
      omega
    have hm_ge : cor36Threshold ≤ m := by
      by_contra hlt
      push Not at hlt
      have h1 : 2 * m + 4 ≤ 2 * cor36Threshold + 4 := by clear hN_th; omega
      have h2 : (2 * m + 4) ^ 16 ≤ thm11Threshold := Nat.pow_le_pow_left h1 16
      have hlt_succ' : N < numVars (m + 1) := hlt_succ
      exact absurd (hN_th.trans_lt (hlt_succ'.trans_le (hsucc_bound.trans h2))) (lt_irrefl _)
    -- Substitute 0 for the extra `N - numVars m` variables of `Φ`
    let extra := N - numVars m
    have hsum_eq : numVars m + extra = N := Nat.add_sub_of_le hle
    let eCast : Fin N ≃ Fin (numVars m + extra) := finCongr hsum_eq.symm
    let Φ₁ : Formula (arithSignature F) (numVars m + extra) := Φ.rename eCast
    let Φ₀ : Formula (arithSignature F) (numVars m) := formulaSubstAux (fun _ => (0 : F)) Φ₁
    have hml₁ : FormulaIsMultilinear Φ₁ := by
      have hgen : ∀ {n₁ n₂ : ℕ} (e : Fin n₁ ≃ Fin n₂) (Ψ : Formula (arithSignature F) n₁),
          FormulaIsMultilinear Ψ → FormulaIsMultilinear (Ψ.rename e) := by
        intro n₁ n₂ e Ψ hΨ
        induction Ψ with
        | input i => exact formulaIsMultilinear_input _
        | gate op args ih =>
          cases op with
          | const c => exact formulaIsMultilinear_const c _
          | add =>
            refine ⟨?_, fun j => ih j (hΨ.2 j)⟩
            change IsMultilinearPoly (formulaPoly ((Formula.gate (σ :=
              arithSignature F) .add args).rename e))
            rw [formulaPoly_rename]
            exact hΨ.1.rename_of_injective e.injective
          | mul =>
            refine ⟨?_, fun j => ih j (hΨ.2 j)⟩
            change IsMultilinearPoly (formulaPoly ((Formula.gate (σ :=
              arithSignature F) .mul args).rename e))
            rw [formulaPoly_rename]
            exact hΨ.1.rename_of_injective e.injective
      exact hgen eCast Φ hml
    have hml₀ : FormulaIsMultilinear Φ₀ := hml₁.substAux _
    have hpoly₀ : formulaPoly Φ₀ = razPolyFin m F := by
      rw [formulaPoly_formulaSubstAux, formulaPoly_rename, hcomp, explicitPoly]
      simp only [hle, ↓reduceDIte]
      rw [MvPolynomial.rename_rename, MvPolynomial.aeval_rename]
      have hfn : ((fun idx : Fin (numVars m + extra) =>
          if h : idx.1 < numVars m then (MvPolynomial.X ⟨idx.1,
            h⟩ : MvPolynomial (Fin (numVars m)) F)
          else MvPolynomial.C 0) ∘ (⇑eCast ∘ Fin.castLE hle)) = MvPolynomial.X := by
        funext idx
        have hlt_idx : idx.1 < numVars m := idx.2
        simp only [Function.comp_apply, eCast, finCongr_apply, Fin.val_cast, Fin.val_castLE,
          hlt_idx, ↓reduceDIte, Fin.eta]
      rw [hfn, MvPolynomial.aeval_X_left, AlgHom.id_apply]
    have hcnt₀ : Φ₀.nodeCount = Φ.nodeCount := by
      rw [nodeCount_formulaSubstAux, nodeCount_rename]
    have hq := corollary_5_4_quant hm_ge hml₀ hpoly₀
    rw [hcnt₀] at hq
    -- Compare `N ^ (1e-10 * log N)` with `(2 * m) ^ (1e-6 * log (2 * m)) / 2`
    have hm4 : 4 ≤ m := by
      have hm_pow : 2 ^ 3000000 ≤ m := cor36Threshold_eq ▸ hm_ge
      have h4 : 4 = 2 ^ 2 := by norm_num
      have h2 : 2 ^ 2 ≤ 2 ^ 3000000 :=
        pow_le_pow_right₀ (by decide : 1 ≤ 2) (by decide : 2 ≤ 3000000)
      exact (h4.le.trans h2).trans hm_pow
    have hN_le_pow : N ≤ (2 * m) ^ 32 := by
      have hbase : 2 * m + 4 ≤ (2 * m) ^ 2 := by nlinarith only [hm4]
      calc N ≤ (2 * m + 4) ^ 16 := le_of_lt (lt_of_lt_of_le hlt_succ hsucc_bound)
        _ ≤ ((2 * m) ^ 2) ^ 16 := Nat.pow_le_pow_left hbase 16
        _ = (2 * m) ^ 32 := by ring
    have h2m_gt1 : (1 : ℝ) < ((2 * m : ℕ) : ℝ) := by
      exact_mod_cast (by clear hN_th hm_ge; omega : 1 < 2 * m)
    have hN_gt1 : (1 : ℝ) < (N : ℝ) := by
      have hle2m : 2 * m ≤ N := (Nat.le_add_right _ _).trans hle
      exact_mod_cast (by clear hN_th hm_ge; omega : 1 < N)
    have hlog_le : Real.log (N : ℝ) ≤ 32 * Real.log ((2 * m : ℕ) : ℝ) := by
      have hR : (N : ℝ) ≤ ((2 * m : ℕ) : ℝ) ^ (32 : ℕ) := by exact_mod_cast hN_le_pow
      have := Real.log_le_log (by positivity) hR
      rwa [Real.log_pow] at this
    have hlog2_lo : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
        have he : Real.exp 1 < 4 := by have := Real.exp_one_lt_d9; linarith only [this]
        nlinarith only [hsq, he, Real.exp_pos (1 / 2 : ℝ)]
      have := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at this
    have hlog2m_lo : (1500000 : ℝ) ≤ Real.log ((2 * m : ℕ) : ℝ) := by
      have hpow : (2 : ℝ) ^ (3000000 + 1 : ℕ) ≤ ((2 * m : ℕ) : ℝ) := by
        have hm_pow : 2 ^ 3000000 ≤ m := cor36Threshold_eq ▸ hm_ge
        have hnat : 2 ^ (3000000 + 1) ≤ 2 * m := by
          rw [pow_succ']
          exact Nat.mul_le_mul_left 2 hm_pow
        exact_mod_cast hnat
      have h1 := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at h1
      simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h1
      nlinarith only [h1, hlog2_lo]
    clear hN_th hm_ge hsucc_bound hlt_succ hle hsum_eq hml₁ hml₀ hpoly₀ hcnt₀ Φ₁ Φ₀ eCast extra
    have hcmp : (N : ℝ) ^ ((1e-10 : ℝ) * Real.log (N : ℝ)) ≤
        ((2 * m : ℕ) : ℝ) ^ ((1e-6 : ℝ) * Real.log ((2 * m : ℕ) : ℝ)) / 2 := by
      have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      have h2m_nn : (0 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := Nat.cast_nonneg (2 * m)
      have hN_leR : (N : ℝ) ≤ ((2 * m : ℕ) : ℝ) ^ (32 : ℕ) := by exact_mod_cast hN_le_pow
      have hstep1 : (N : ℝ) ^ ((1e-10 : ℝ) * Real.log (N : ℝ)) ≤
          (((2 * m : ℕ) : ℝ) ^ (32 : ℝ)) ^ ((1e-10 : ℝ) * (32 * Real.log ((2 * m : ℕ) : ℝ))) := by
        have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (le_of_lt hN_gt1)
        calc (N : ℝ) ^ ((1e-10 : ℝ) * Real.log (N : ℝ))
            ≤ (((2 * m : ℕ) : ℝ) ^ (32 : ℕ)) ^ ((1e-10 : ℝ) * Real.log (N : ℝ)) :=
              Real.rpow_le_rpow hN_nn hN_leR (by positivity)
          _ = (((2 * m : ℕ) : ℝ) ^ (32 : ℝ)) ^ ((1e-10 : ℝ) * Real.log (N : ℝ)) := by
              rw [← Real.rpow_natCast ((2 * m : ℕ) : ℝ) 32]; norm_cast
          _ ≤ (((2 * m : ℕ) : ℝ) ^ (32 : ℝ)) ^
                ((1e-10 : ℝ) * (32 * Real.log ((2 * m : ℕ) : ℝ))) := by
              refine Real.rpow_le_rpow_of_exponent_le ?_ (by linarith only [hlog_le])
              exact Real.one_le_rpow (le_of_lt h2m_gt1) (by norm_num)
      rw [← Real.rpow_mul h2m_nn] at hstep1
      have h2le : (2 : ℝ) ≤ ((2 * m : ℕ) : ℝ) ^ ((8e-7 : ℝ) * Real.log ((2 * m : ℕ) : ℝ)) := by
        have h2m_ge2 : (2 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 ≤ 2 * m)
        calc (2 : ℝ) ≤ ((2 * m : ℕ) : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; exact h2m_ge2
          _ ≤ ((2 * m : ℕ) : ℝ) ^ ((8e-7 : ℝ) * Real.log ((2 * m : ℕ) : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (le_of_lt h2m_gt1) (by linarith only [hlog2m_lo])
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      calc (N : ℝ) ^ ((1e-10 : ℝ) * Real.log (N : ℝ)) * 2
          ≤ ((2 * m : ℕ) : ℝ) ^ (32 * ((1e-10 : ℝ) * (32 * Real.log ((2 * m : ℕ) : ℝ)))) *
              ((2 * m : ℕ) : ℝ) ^ ((8e-7 : ℝ) * Real.log ((2 * m : ℕ) : ℝ)) :=
            mul_le_mul hstep1 h2le (by norm_num) (Real.rpow_nonneg h2m_nn _)
        _ = ((2 * m : ℕ) : ℝ) ^
              ((32 * (1e-10 : ℝ) * 32 + 8e-7) * Real.log ((2 * m : ℕ) : ℝ)) := by
            rw [← Real.rpow_add (lt_trans zero_lt_one h2m_gt1)]; congr 1; ring
        _ ≤ ((2 * m : ℕ) : ℝ) ^ ((1e-6 : ℝ) * Real.log ((2 * m : ℕ) : ℝ)) := by
            refine Real.rpow_le_rpow_of_exponent_le (le_of_lt h2m_gt1) ?_
            linarith only [hlog2m_lo]
    exact hcmp.trans (le_of_lt hq)

end Theorem1_1

/-! ### Non-Vacuity Witnesses -/

section NonVacuity

/-- Joint non-vacuity witness over `ℚ`: a concrete non-constant syntactic multilinear formula
computing `x₀ * x₁ + 1` in `Fin 2` variables, satisfying `FormulaIsSyntacticMultilinear`,
`FormulaIsMultilinear`, `IsMultilinearPoly`, and `FormulaIsWeak 1 0`. -/
theorem witness_multilinear_formula_rat :
    ∃ Φ : Formula (arithSignature ℚ) 2,
      FormulaIsSyntacticMultilinear Φ ∧
      FormulaIsMultilinear Φ ∧
      FormulaIsWeak 1 0 Φ ∧
      formulaPoly Φ = MvPolynomial.X 0 * MvPolynomial.X 1 + 1 ∧
      Φ.nodeCount = 5 := by
  let Φ : Formula (arithSignature ℚ) 2 :=
    .gate .add ![.gate .mul ![.input 0, .input 1], .gate (.const 1) Fin.elim0]
  have hsyn : FormulaIsSyntacticMultilinear Φ := by
    intro j
    fin_cases j
    · refine ⟨by simp [formulaVars_input], fun k => by fin_cases k <;> trivial⟩
    · trivial
  have hweak : FormulaIsWeak 1 0 Φ := by
    have hge0 : (0 : ℝ) ≤ imbalance 1 Φ := imbalance_nonneg 1 Φ
    intro p _
    dsimp only [Φ] at p
    cases p with
    | stepAdd _ _ => exact Or.inl hge0
  refine ⟨Φ, hsyn, hsyn.isMultilinear, hweak, ?_, ?_⟩
  · simp [Φ, formulaPoly_add, formulaPoly_mul, formulaPoly_input, formulaPoly_const]
  · simp [Φ, Formula.nodeCount_gate, ArithOp.arity, Fin.sum_univ_two]

/-- Joint non-vacuity witness for `explicitPoly` and `corollary_5_2` over `ℚ` at `m = 1`:
`razPolyFin 1 ℚ` is non-constant, multilinear, `{0, 1}`-valued, and computed by a syntactic
multilinear circuit of small size and depth. -/
theorem witness_explicitPoly_circuit_rat :
    ∃ c : Circuit (arithSignature ℚ) (numVars 1) 1,
      CircuitIsSyntacticMultilinear c ∧
      CircuitIsMultilinear c ∧
      c.polynomial 0 = razPolyFin 1 ℚ ∧
      IsMultilinearPoly (razPolyFin 1 ℚ) ∧
      (∀ d, (razPolyFin 1 ℚ).coeff d = 0 ∨ (razPolyFin 1 ℚ).coeff d = 1) ∧
      (razPolyFin 1 ℚ).coeff 0 = 1 := by
  obtain ⟨c, hsyn, hml, hpoly, _, _, _⟩ := corollary_5_2 (F := ℚ) 1
  refine ⟨c, hsyn, hml, hpoly, isMultilinearPoly_razPolyFin, coeff_razPolyFin_zero_or_one, ?_⟩
  rw [razPolyFin_eq_rename, razPoly_eq_full]
  have hlen : (IntervalPair.full 2).length = 2 := IntervalPair.length_full 2
  rw [razPolyPair_of_length_two hlen, map_add, map_one, map_prod]
  have hadd : (1 + ∏ i ∈ (IntervalPair.full 2).toFinset,
      MvPolynomial.rename (totalVarEquiv 1) (MvPolynomial.X (R := ℚ) (.inl i))).coeff 0 =
      (1 : MvPolynomial (Fin (numVars 1)) ℚ).coeff 0 +
      (∏ i ∈ (IntervalPair.full 2).toFinset,
        MvPolynomial.rename (totalVarEquiv 1) (MvPolynomial.X (R := ℚ) (.inl i))).coeff 0 := by
    simp [AddMonoidAlgebra.coeff_add]
  rw [hadd, MvPolynomial.coeff_one]
  have hprod : ∏ i ∈ (IntervalPair.full 2).toFinset,
      MvPolynomial.rename (totalVarEquiv 1) (MvPolynomial.X (R := ℚ) (.inl i)) =
      MvPolynomial.X (totalVarEquiv 1 (.inl 0)) * MvPolynomial.X (totalVarEquiv 1 (.inl 1)) := by
    rw [IntervalPair.toFinset_full]
    simp [Fin.prod_univ_two]
  rw [hprod, MvPolynomial.coeff_X_mul']
  simp

end NonVacuity

end Papers.toc_v002a006
