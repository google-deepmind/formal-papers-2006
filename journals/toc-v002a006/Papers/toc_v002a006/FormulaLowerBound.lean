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

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.toc_v002a006.MultilinearFormula
import Papers.toc_v002a006.RandomPartition

/-!
# Multilinear Formula Lower Bounds from High Rank

This module formalizes Section 3.4 (Corollaries 3.6, 3.7, and 3.8) of Ran Raz,
*Separation of Multilinear Circuit and Formula Size* (Theory of Computing 2(6):121–135, 2006,
`doi:10.4086/toc.2006.v002a006`), combining Proposition 2.1, Lemma 3.3, and Lemma 3.4.

## Main definitions

* `Papers.toc_v002a006.cor36Threshold`: explicit quantitative threshold `2 ^ 3000000`.
* `Papers.toc_v002a006.formulaSubstAux`: substituting constants for auxiliary variables in a
  formula.
* `Papers.toc_v002a006.substAuxPoly`: substituting elements of an extension field `G ⊇ F` for
  auxiliary variables in a polynomial.

## Main results

* `Papers.toc_v002a006.corollary_3_6_quant`, `Papers.toc_v002a006.corollary_3_6`:
  high-rank multilinear polynomials require multilinear formulas of size `n^(Ω(log n))`.
* `Papers.toc_v002a006.corollary_3_7_quant`, `Papers.toc_v002a006.corollary_3_7`:
  extension of the lower bound to auxiliary-variable substitutions over `F`.
* `Papers.toc_v002a006.corollary_3_8_quant`, `Papers.toc_v002a006.corollary_3_8`:
  extension of the lower bound to auxiliary-variable substitutions over any extension field
  `G ⊇ F`.
-/

public section

namespace Papers.toc_v002a006

open Cslib.Circuits MvPolynomial

variable {F G : Type*}

/-- Add `0 * x_i` terms for every missing variable in a list `L`, preserving syntactic
multilinearity and computed polynomial. -/
private def addMissingVarsList [Zero F] {n : ℕ} :
    List (Fin n) → Formula (arithSignature F) n → Formula (arithSignature F) n
  | [], Φ => Φ
  | i :: L, Φ =>
      Formula.gate .add ![addMissingVarsList L Φ,
        Formula.gate .mul ![Formula.gate (.const 0) Fin.elim0, Formula.input i]]

private theorem nodeCount_addMissingVarsList [Zero F] {n : ℕ} (L : List (Fin n))
    (Φ : Formula (arithSignature F) n) :
    (addMissingVarsList L Φ).nodeCount = Φ.nodeCount + 4 * L.length := by
  induction L with
  | nil => simp [addMissingVarsList]
  | cons i L ih =>
    simp only [addMissingVarsList, Formula.nodeCount_gate, ArithOp.arity, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Formula.nodeCount_input, Fin.sum_univ_zero,
      List.length_cons, ih]
    omega

private theorem formulaPoly_addMissingVarsList [CommSemiring F] {n : ℕ} (L : List (Fin n))
    (Φ : Formula (arithSignature F) n) :
    formulaPoly (addMissingVarsList L Φ) = formulaPoly Φ := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp [addMissingVarsList, ih]

private theorem formulaIsSyntacticMultilinear_addMissingVarsList [Zero F] {n : ℕ}
    (L : List (Fin n)) {Φ : Formula (arithSignature F) n}
    (h : FormulaIsSyntacticMultilinear Φ) :
    FormulaIsSyntacticMultilinear (addMissingVarsList L Φ) := by
  induction L with
  | nil => exact h
  | cons i L ih =>
    intro j
    fin_cases j
    · exact ih
    · refine ⟨by simp, fun k => ?_⟩
      fin_cases k <;> trivial

private theorem mem_formulaVars_addMissingVarsList [Zero F] {n : ℕ} (L : List (Fin n))
    (Φ : Formula (arithSignature F) n) (x : Fin n) (hx : x ∈ L) :
    x ∈ formulaVars (addMissingVarsList L Φ) := by
  induction L with
  | nil => cases hx
  | cons i L ih =>
    simp only [addMissingVarsList, formulaVars_add, Matrix.cons_val_zero, Matrix.cons_val_one,
      formulaVars_mul, formulaVars_const, formulaVars_input, Finset.empty_union,
      Finset.mem_union, Finset.mem_singleton]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Or.inr rfl
    · exact Or.inl (ih hmem)

/-- Elementary growth lemma: for all `x > 0` and `α > 0`, `Real.log x ≤ x ^ α / α`. -/
private theorem log_le_rpow_div {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ x ^ α / α := by
  have h1 : Real.log (x ^ α) ≤ x ^ α - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hα]
  linarith

/-- Quantitative threshold `m₀ = 2 ^ 3000000` for Corollaries 3.6–3.8. -/
def cor36Threshold : ℕ := 2 ^ 3000000

/-- Explicit power-of-two value of `cor36Threshold`. -/
theorem cor36Threshold_eq : cor36Threshold = 2 ^ 3000000 := by rfl

/-- For `m ≥ cor36Threshold`, `(2 * m) ^ (1e-6 * log (2 * m)) < 2 ^ (((2*m)^(1/8) - m^(1/8)) / 2)`
and `4 * (2 * m) ≤ (2 * m) ^ (1e-6 * log (2 * m)) / 2`. -/
private theorem cor36_numeric_bounds {m : ℕ} (hm : cor36Threshold ≤ m) :
    2 ^ 127 ≤ m ∧
    (4 * (2 * m : ℕ) : ℝ) ≤
      ((2 * m : ℕ) : ℝ) ^ ((1e-6 : ℝ) * Real.log (2 * m : ℕ)) / 2 ∧
    ((2 * m : ℕ) : ℝ) ^ ((1e-6 : ℝ) * Real.log (2 * m : ℕ)) <
      (2 : ℝ) ^ ((((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 8) - (m : ℝ) ^ ((1 : ℝ) / 8)) / 2) := by
  let n := 2 * m
  have hm127 : 2 ^ 127 ≤ m := le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hm
  have hn_ge : (2 : ℝ) ^ (3000001 : ℕ) ≤ (n : ℝ) := by
    have : 2 ^ 3000001 ≤ n := by
      have : 2 ^ 3000001 = 2 * 2 ^ 3000000 := by rw [pow_succ']
      rw [this]; exact Nat.mul_le_mul_left 2 hm
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < n := by positivity
  have hm_pos : (0 : ℝ) < m := by positivity
  have hlog2_lo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      have he : Real.exp 1 < 4 := by
        have := Real.exp_one_lt_d9; linarith only [this]
      nlinarith only [hsq, he, Real.exp_pos (1 / 2 : ℝ)]
    have := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  have hlogn_lo : (1500000 : ℝ) ≤ Real.log n := by
    have h1 := Real.log_le_log (by positivity) hn_ge
    rw [Real.log_pow] at h1
    push_cast at h1
    nlinarith only [h1, hlog2_lo]
  have h4n : (4 * n : ℝ) ≤ (n : ℝ) ^ ((1e-6 : ℝ) * Real.log n) / 2 := by
    have hexp : (3 / 2 : ℝ) ≤ (1e-6 : ℝ) * Real.log n := by linarith only [hlogn_lo]
    have hn8 : (8 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
      have : (64 : ℝ) ≤ n := by
        have : 64 ≤ 2 ^ 127 := by norm_num
        have : 64 ≤ n := by omega
        exact_mod_cast this
      calc (8 : ℝ) = Real.sqrt 64 := by
            rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ = ((64 : ℝ)) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow 64
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) this (by positivity)
    have hpow : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ ((1e-6 : ℝ) * Real.log n) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hexp
    have hsplit : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn_pos, Real.rpow_one]
    nlinarith only [hn8, hpow, hsplit, hn_pos]
  refine ⟨hm127, by simpa [n] using h4n, ?_⟩
  have h2_8 : (17 / 16 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 8) := by
    have hpow8 : (17 / 16 : ℝ) ^ (8 : ℝ) ≤ 2 := by
      rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    calc (17 / 16 : ℝ) = ((17 / 16 : ℝ) ^ (8 : ℝ)) ^ ((1 : ℝ) / 8) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ (2 : ℝ) ^ ((1 : ℝ) / 8) := Real.rpow_le_rpow (by positivity) hpow8 (by positivity)
  have hgap : (m : ℝ) ^ ((1 : ℝ) / 8) / 32 ≤
      (((n : ℝ) ^ ((1 : ℝ) / 8) - (m : ℝ) ^ ((1 : ℝ) / 8)) / 2) := by
    have hn_eq : (n : ℝ) ^ ((1 : ℝ) / 8) = (2 : ℝ) ^ ((1 : ℝ) / 8) * (m : ℝ) ^ ((1 : ℝ) / 8) := by
      have : (n : ℝ) = 2 * (m : ℝ) := by push_cast [n]; rfl
      rw [this, Real.mul_rpow (by positivity) (by positivity)]
    rw [hn_eq]
    have hnn : 0 ≤ (m : ℝ) ^ ((1 : ℝ) / 8) := by positivity
    nlinarith only [h2_8, hnn]
  have hlog_sq : (Real.log n) ^ 2 ≤ 1024 * (n : ℝ) ^ ((1 : ℝ) / 16) := by
    have h1 : Real.log n ≤ 32 * (n : ℝ) ^ ((1 : ℝ) / 32) := by
      have := log_le_rpow_div hn_pos (show (0 : ℝ) < 1 / 32 by norm_num)
      linarith only [this]
    have hnn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have h2 : (Real.log n) ^ 2 ≤ (32 * (n : ℝ) ^ ((1 : ℝ) / 32)) ^ 2 := by nlinarith only [h1, hnn]
    have h3 : (32 * (n : ℝ) ^ ((1 : ℝ) / 32)) ^ 2 = 1024 * (n : ℝ) ^ ((1 : ℝ) / 16) := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 32)) 2,
        ← Real.rpow_mul (by positivity)]
      norm_num
    linarith only [h2, h3]
  have hm_rpow : (n : ℝ) ^ ((1 : ℝ) / 16) * 2 ^ 16 ≤ (m : ℝ) ^ ((1 : ℝ) / 8) := by
    have hlog2_hi : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith only [this]
    have hlog_n_eq : Real.log (n : ℝ) = Real.log 2 + Real.log (m : ℝ) := by
      have h2m : (n : ℝ) = 2 * (m : ℝ) := by push_cast [n]; rfl
      rw [h2m, Real.log_mul (by norm_num) (ne_of_gt hm_pos)]
    have hlog_le : Real.log ((n : ℝ) ^ ((1 : ℝ) / 16) * 2 ^ 16) ≤
        Real.log ((m : ℝ) ^ ((1 : ℝ) / 8)) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hn_pos,
        Real.log_pow, Real.log_rpow hm_pos]
      push_cast
      linarith only [hlogn_lo, hlog2_hi, hlog_n_eq]
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_le
  have hlt_exp :
      (1e-6 : ℝ) * Real.log n * Real.log n <
        ((((n : ℝ) ^ ((1 : ℝ) / 8) - (m : ℝ) ^ ((1 : ℝ) / 8)) / 2)) * Real.log 2 := by
    have hnr_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / 16) := Real.rpow_pos_of_pos hn_pos _
    have hstep1 : (1e-6 : ℝ) * Real.log n * Real.log n ≤
        (1e-6 : ℝ) * 1024 * (n : ℝ) ^ ((1 : ℝ) / 16) := by
      have hsq : Real.log n * Real.log n = (Real.log n) ^ 2 := (sq _).symm
      nlinarith only [hlog_sq, hsq]
    have hstep2 : (1e-6 : ℝ) * 1024 * (n : ℝ) ^ ((1 : ℝ) / 16) <
        ((m : ℝ) ^ ((1 : ℝ) / 8) / 32) * (1 / 2) := by
      have hnum : (1e-6 : ℝ) * 1024 < (2 : ℝ) ^ 16 / 64 := by norm_num
      nlinarith only [hm_rpow, hnr_pos, hnum]
    have hstep3 : ((m : ℝ) ^ ((1 : ℝ) / 8) / 32) * (1 / 2) ≤
        ((((n : ℝ) ^ ((1 : ℝ) / 8) - (m : ℝ) ^ ((1 : ℝ) / 8)) / 2)) * Real.log 2 := by
      have hgm : 0 ≤ (m : ℝ) ^ ((1 : ℝ) / 8) / 32 := by positivity
      exact mul_le_mul hgap hlog2_lo (by positivity) (hgm.trans hgap)
    linarith only [hstep1, hstep2, hstep3]
  rw [Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact Real.exp_lt_exp.mpr (by linarith only [hlt_exp])

/-- **Quantitative Corollary 3.6**: If `m ≥ cor36Threshold` and `f` on `Fin (2 * m)` has
`probHighRank m f > (2 * m) ^ (-(1/256) * log (2 * m))`, then every multilinear arithmetic formula
computing `f` has `nodeCount > (2 * m) ^ (1e-6 * log (2 * m)) / 2`. -/
theorem corollary_3_6_quant [Field F] {m : ℕ} (hm : cor36Threshold ≤ m)
    {f : MvPolynomial (Fin (2 * m)) F}
    (hhr : ((2 * m : ℕ) : ℝ) ^ (-(1 / 256 : ℝ) * Real.log (2 * m : ℕ)) < probHighRank m f)
    {Φ : Formula (arithSignature F) (2 * m)}
    (hml : FormulaIsMultilinear Φ) (hcomp : formulaPoly Φ = f) :
    ((2 * m : ℕ) : ℝ) ^ ((1e-6 : ℝ) * Real.log (2 * m : ℕ)) / 2 < (Φ.nodeCount : ℝ) := by
  classical
  let n := 2 * m
  by_contra hle
  push Not at hle
  obtain ⟨hm127, h4n, hlt_pow⟩ := cor36_numeric_bounds hm
  obtain ⟨Φ₁, hsyn₁, hcnt₁, hpoly₁⟩ := proposition_2_1 hml
  let L : List (Fin (2 * m)) := List.finRange (2 * m)
  let Φ₂ := addMissingVarsList L Φ₁
  have hsyn₂ : FormulaIsSyntacticMultilinear Φ₂ :=
    formulaIsSyntacticMultilinear_addMissingVarsList L hsyn₁
  have hpoly₂ : formulaPoly Φ₂ = f := by
    rw [formulaPoly_addMissingVarsList, hpoly₁, hcomp]
  have hvars₂ : formulaVars Φ₂ = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true]
    exact mem_formulaVars_addMissingVarsList L Φ₁ x (List.mem_finRange x)
  have hcnt₂ : (Φ₂.nodeCount : ℝ) ≤ (n : ℝ) ^ ((1e-6 : ℝ) * Real.log n) := by
    rw [nodeCount_addMissingVarsList, List.length_finRange, hcnt₁]
    have hcast : ((Φ.nodeCount + 4 * (2 * m) : ℕ) : ℝ) =
        (Φ.nodeCount : ℝ) + 4 * ((2 * m : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_mul]; norm_num
    rw [hcast]
    linarith only [hle, h4n]
  have hweak_prob := lemma_3_4 hm127 hvars₂ hcnt₂
  set k : ℝ := (n : ℝ) ^ ((1 : ℝ) / 8)
  have hk_nn : 0 ≤ k := by positivity
  have hsub_ev : ∀ A : VarPartition m,
      (2 : ℝ) ^ ((m : ℝ) - (m : ℝ) ^ ((1 : ℝ) / 8) / 2) ≤
          ((partialDerivMatrix (applyPartitionPoly A f)).rank : ℝ) →
      ¬ FormulaIsWeak m k (applyPartitionFormula A Φ₂) := by
    intro A hrank hweak
    have hsynA : FormulaIsSyntacticMultilinear (applyPartitionFormula A Φ₂) :=
      hsyn₂.rename ((sumToFin2 m).injective.comp A.injective)
    have hlem := lemma_3_3 hk_nn (applyPartitionFormula A Φ₂) hsynA hweak
    rw [formulaPoly_applyPartitionFormula, hpoly₂, nodeCount_applyPartitionFormula] at hlem
    have hstrict :
        (Φ₂.nodeCount : ℝ) * (2 : ℝ) ^ ((m : ℝ) - k / 2) <
          (2 : ℝ) ^ ((m : ℝ) - (m : ℝ) ^ ((1 : ℝ) / 8) / 2) := by
      calc (Φ₂.nodeCount : ℝ) * (2 : ℝ) ^ ((m : ℝ) - k / 2)
          ≤ (n : ℝ) ^ ((1e-6 : ℝ) * Real.log n) * (2 : ℝ) ^ ((m : ℝ) - k / 2) :=
            mul_le_mul_of_nonneg_right hcnt₂ (by positivity)
        _ < (2 : ℝ) ^ ((k - (m : ℝ) ^ ((1 : ℝ) / 8)) / 2) * (2 : ℝ) ^ ((m : ℝ) - k / 2) :=
            mul_lt_mul_of_pos_right hlt_pow (by positivity)
        _ = (2 : ℝ) ^ ((m : ℝ) - (m : ℝ) ^ ((1 : ℝ) / 8) / 2) := by
            rw [← Real.rpow_add (by norm_num)]
            congr 1; ring
    linarith
  have hprob_le : probHighRank m f ≤
      probEvent m (fun A => ¬ FormulaIsWeak m k (applyPartitionFormula A Φ₂)) :=
    probHighRank_le_probEvent hsub_ev
  rw [probEvent_not] at hprob_le
  linarith

/-- **Corollary 3.6**: If `f` is a high-rank multilinear polynomial family over `F`
(Definition 3.5), then there exist `c > 0` and `m₀` such that for all `m ≥ m₀` and every
multilinear arithmetic formula `Φ` computing `f m`, `|Φ| ≥ (2m) ^ (c * log (2m))`. -/
theorem corollary_3_6 [Field F] {f : (m : ℕ) → MvPolynomial (Fin (2 * m)) F}
    (hf : IsHighRankFamily f) :
    ∃ c > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ Φ : Formula (arithSignature F) (2 * m),
      FormulaIsMultilinear Φ → formulaPoly Φ = f m →
        ((2 * m : ℕ) : ℝ) ^ (c * Real.log (2 * m : ℕ)) ≤ (Φ.nodeCount : ℝ) := by
  obtain ⟨_, δ, hδ_tend, m₁, hm₁⟩ := hf
  have hev : ∀ᶠ m in Filter.atTop, δ m < (1 / 256 : ℝ) :=
    hδ_tend.eventually (gt_mem_nhds (by norm_num))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨m₂, hm₂⟩ := hev
  refine ⟨(1e-7 : ℝ), by norm_num, max (max cor36Threshold m₁) m₂, fun m hm Φ hml hcomp => ?_⟩
  have hm_th : cor36Threshold ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hm_1 : m₁ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hm_2 : m₂ ≤ m := le_trans (le_max_right _ _) hm
  let n := 2 * m
  have hn_gt1 : (1 : ℝ) < n := by
    have : 2 ^ 127 ≤ m := (cor36_numeric_bounds hm_th).1
    exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log n := Real.log_pos hn_gt1
  have hhr_lt : (n : ℝ) ^ (-(1 / 256 : ℝ) * Real.log n) < probHighRank m (f m) := by
    have hlt_exp : -(1 / 256 : ℝ) * Real.log n < -(δ m) * Real.log n := by
      have hδ := hm₂ m hm_2
      nlinarith only [hδ, hlog_pos]
    exact lt_of_lt_of_le (Real.rpow_lt_rpow_of_exponent_lt hn_gt1 hlt_exp) (hm₁ m hm_1)
  have hq := corollary_3_6_quant hm_th hhr_lt hml hcomp
  have hlog2_lo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
      have he : Real.exp 1 < 4 := by have := Real.exp_one_lt_d9; linarith only [this]
      nlinarith only [hsq, he, Real.exp_pos (1 / 2 : ℝ)]
    have := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  have h2_le : (2 : ℝ) ≤ (n : ℝ) ^ ((9e-7 : ℝ) * Real.log n) := by
    have hn_ge2 : (2 : ℝ) ≤ n := by
      have : 2 ^ 127 ≤ m := (cor36_numeric_bounds hm_th).1
      exact_mod_cast (by omega : 2 ≤ n)
    have hlogn : (1500000 : ℝ) ≤ Real.log n := by
      have hpow : (2 : ℝ) ^ (3000001 : ℕ) ≤ n := by
        have : 2 ^ 3000001 = 2 * 2 ^ 3000000 := by rw [pow_succ']
        have h : 2 ^ 3000001 ≤ n := by rw [this]; exact Nat.mul_le_mul_left 2 hm_th
        exact_mod_cast h
      have h1 := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at h1; push_cast at h1; nlinarith only [h1, hlog2_lo]
    have hexp1 : (1 : ℝ) ≤ (9e-7 : ℝ) * Real.log n := by linarith only [hlogn]
    calc (2 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hn_ge2
      _ ≤ (n : ℝ) ^ ((9e-7 : ℝ) * Real.log n) :=
          Real.rpow_le_rpow_of_exponent_le (le_of_lt hn_gt1) hexp1
  have hhalf : (n : ℝ) ^ ((1e-7 : ℝ) * Real.log n) ≤
      (n : ℝ) ^ ((1e-6 : ℝ) * Real.log n) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    calc (n : ℝ) ^ ((1e-7 : ℝ) * Real.log n) * 2
        ≤ (n : ℝ) ^ ((1e-7 : ℝ) * Real.log n) * (n : ℝ) ^ ((9e-7 : ℝ) * Real.log n) :=
          mul_le_mul_of_nonneg_left h2_le (by positivity)
      _ = (n : ℝ) ^ ((1e-6 : ℝ) * Real.log n) := by
          rw [← Real.rpow_add (by positivity)]; congr 1; ring
  exact hhalf.trans (le_of_lt hq)

/-- Substitute constants `A' : Fin l → F` for the last `l` variables of a formula on
`Fin (n + l)`, yielding a formula on `Fin n` of the exact same `nodeCount`. -/
def formulaSubstAux {n l : ℕ} (A' : Fin l → F) (Φ : Formula (arithSignature F) (n + l)) :
    Formula (arithSignature F) n :=
  Φ.bind fun idx =>
    if h : idx.1 < n then Formula.input ⟨idx.1, h⟩
    else Formula.gate (.const (A' ⟨idx.1 - n, by omega⟩)) Fin.elim0

/-- Substituting constants preserves `nodeCount`. -/
theorem nodeCount_formulaSubstAux {n l : ℕ} (A' : Fin l → F)
    (Φ : Formula (arithSignature F) (n + l)) :
    (formulaSubstAux A' Φ).nodeCount = Φ.nodeCount := by
  induction Φ with
  | input idx =>
    dsimp [formulaSubstAux]
    split_ifs <;> simp
  | gate op args ih =>
    cases op with
    | add =>
      change (Formula.gate (σ := arithSignature F) .add
        fun j => formulaSubstAux A' (args j)).nodeCount = _
      simp only [Formula.nodeCount_gate, ArithOp.arity, Fin.sum_univ_two, ih]
    | mul =>
      change (Formula.gate (σ := arithSignature F) .mul
        fun j => formulaSubstAux A' (args j)).nodeCount = _
      simp only [Formula.nodeCount_gate, ArithOp.arity, Fin.sum_univ_two, ih]
    | const c => simp [formulaSubstAux]

/-- Substituting constants evaluates `formulaPoly` by `aeval` sending `i < n` to `X i` and
`n + j` to `C (A' j)`. -/
theorem formulaPoly_formulaSubstAux [CommSemiring F] {n l : ℕ} (A' : Fin l → F)
    (Φ : Formula (arithSignature F) (n + l)) :
    formulaPoly (formulaSubstAux A' Φ) =
      MvPolynomial.aeval (fun idx : Fin (n + l) =>
        if h : idx.1 < n then (X ⟨idx.1, h⟩ : MvPolynomial (Fin n) F)
        else C (A' ⟨idx.1 - n, by omega⟩)) (formulaPoly Φ) := by
  induction Φ with
  | input idx =>
    dsimp [formulaSubstAux]
    split_ifs with h <;> simp [h]
  | gate op args ih =>
    cases op with
    | add =>
      change formulaPoly (.gate .add fun j => formulaSubstAux A' (args j)) = _
      rw [formulaPoly_add, formulaPoly_add, map_add, ih 0, ih 1]
    | mul =>
      change formulaPoly (.gate .mul fun j => formulaSubstAux A' (args j)) = _
      rw [formulaPoly_mul, formulaPoly_mul, map_mul, ih 0, ih 1]
    | const c => simp [formulaSubstAux]

/-- Substituting constants for auxiliary variables preserves semantic multilinearity. -/
theorem FormulaIsMultilinear.substAux [CommSemiring F] {n l : ℕ} (A' : Fin l → F)
    {Φ : Formula (arithSignature F) (n + l)} (h : FormulaIsMultilinear Φ) :
    FormulaIsMultilinear (formulaSubstAux A' Φ) := by
  have hml_sub : ∀ p : MvPolynomial (Fin (n + l)) F, IsMultilinearPoly p →
      IsMultilinearPoly (MvPolynomial.aeval (fun idx : Fin (n + l) =>
        if h : idx.1 < n then (X ⟨idx.1, h⟩ : MvPolynomial (Fin n) F)
        else C (A' ⟨idx.1 - n, by omega⟩)) p) := by
    intro p hp
    let e : Fin (n + l) ≃ Fin n ⊕ Fin l := finSumFinEquiv.symm
    have hp' : IsMultilinearPoly (MvPolynomial.rename e p) :=
      hp.rename_of_injective e.injective
    have hEq :
        MvPolynomial.aeval (fun idx : Fin (n + l) =>
          if h : idx.1 < n then (X ⟨idx.1, h⟩ : MvPolynomial (Fin n) F)
          else C (A' ⟨idx.1 - n, by omega⟩)) p =
        MvPolynomial.aeval (Sum.elim (fun i => (X i : MvPolynomial (Fin n) F))
          (fun j => C (A' j))) (MvPolynomial.rename e p) := by
      rw [MvPolynomial.aeval_rename]
      have hfn : (fun idx : Fin (n + l) =>
          if h : idx.1 < n then (X ⟨idx.1, h⟩ : MvPolynomial (Fin n) F)
          else C (A' ⟨idx.1 - n, by omega⟩)) =
          (Sum.elim (fun i => (X i : MvPolynomial (Fin n) F)) (fun j => C (A' j))) ∘ e := by
        funext idx
        dsimp [Function.comp_def, e]
        cases he : finSumFinEquiv.symm idx with
        | inl i =>
          have hidx : idx = finSumFinEquiv (.inl i) := by rw [← he, Equiv.apply_symm_apply]
          subst hidx
          simp [finSumFinEquiv, i.2]
        | inr j =>
          have hidx : idx = finSumFinEquiv (.inr j) := by rw [← he, Equiv.apply_symm_apply]
          subst hidx
          have hnot : ¬ (n + j.1 < n) := by omega
          simp [finSumFinEquiv, hnot]
      rw [hfn]
    rw [hEq]
    exact hp'.aeval_elim_X_C Function.injective_id A'
  induction Φ with
  | input idx =>
    dsimp [formulaSubstAux]
    split_ifs <;> simp
  | gate op args ih =>
    cases op with
    | const c => exact formulaIsMultilinear_const c _
    | add =>
      refine ⟨?_, fun j => ih j (h.2 j)⟩
      change IsMultilinearPoly (formulaPoly (formulaSubstAux A' (.gate .add args)))
      rw [formulaPoly_formulaSubstAux]
      exact hml_sub _ h.1
    | mul =>
      refine ⟨?_, fun j => ih j (h.2 j)⟩
      change IsMultilinearPoly (formulaPoly (formulaSubstAux A' (.gate .mul args)))
      rw [formulaPoly_formulaSubstAux]
      exact hml_sub _ h.1

/-- Substitute `A' : Fin l → G` for the last `l` variables of a polynomial `f` over `F`,
returning a polynomial `f_{A'}` over `G` in `Fin n` variables. -/
@[expose] noncomputable def substAuxPoly [CommSemiring F] [CommSemiring G] [Algebra F G]
    {n l : ℕ} (A' : Fin l → G) (f : MvPolynomial (Fin (n + l)) F) :
    MvPolynomial (Fin n) G :=
  MvPolynomial.aeval (fun idx : Fin (n + l) =>
    if h : idx.1 < n then (X ⟨idx.1, h⟩ : MvPolynomial (Fin n) G)
    else C (A' ⟨idx.1 - n, by omega⟩)) f

/-- Composing `substAuxPoly A'` with `MvPolynomial.rename e` yields `MvPolynomial.aeval`. -/
theorem substAuxPoly_rename [CommSemiring F] [CommSemiring G] [Algebra F G]
    {n l : ℕ} {σ : Type*} (A' : Fin l → G) (e : σ → Fin (n + l)) (p : MvPolynomial σ F) :
    substAuxPoly A' (MvPolynomial.rename e p) =
      MvPolynomial.aeval (fun s =>
        if h : (e s).1 < n then (X ⟨(e s).1, h⟩ : MvPolynomial (Fin n) G)
        else C (A' ⟨(e s).1 - n, by omega⟩)) p := by
  rw [substAuxPoly, MvPolynomial.aeval_rename]
  rfl

/-- **Corollary 3.7 (quantitative)**: If substituting `A' : Fin l → F` for the auxiliary variables
of `f` yields high rank at `m ≥ cor36Threshold`, then every multilinear formula for `f` has
`nodeCount > (2m) ^ (1e-6 * log (2m)) / 2`. -/
theorem corollary_3_7_quant [Field F] {m l : ℕ} (hm : cor36Threshold ≤ m)
    {f : MvPolynomial (Fin (2 * m + l)) F} (A' : Fin l → F)
    (hhr : ((2 * m : ℕ) : ℝ) ^ (-(1 / 256 : ℝ) * Real.log (2 * m : ℕ)) <
      probHighRank m (substAuxPoly A' f))
    {Φ : Formula (arithSignature F) (2 * m + l)}
    (hml : FormulaIsMultilinear Φ) (hcomp : formulaPoly Φ = f) :
    ((2 * m : ℕ) : ℝ) ^ ((1e-6 : ℝ) * Real.log (2 * m : ℕ)) / 2 < (Φ.nodeCount : ℝ) := by
  have h1 := corollary_3_6_quant hm hhr (hml.substAux A')
    (by rw [formulaPoly_formulaSubstAux, hcomp]; rfl)
  rwa [nodeCount_formulaSubstAux] at h1

/-- **Corollary 3.7**: If `f_m` has an auxiliary assignment `A'_m : Fin (l m) → F` making
`substAuxPoly (A' m) (f m)` a high-rank family over `F`, then every multilinear formula for `f m`
has size `≥ (2m) ^ (c * log (2m))` for all sufficiently large `m`. -/
theorem corollary_3_7 [Field F] {l : ℕ → ℕ}
    {f : (m : ℕ) → MvPolynomial (Fin (2 * m + l m)) F}
    (A' : (m : ℕ) → Fin (l m) → F)
    (hf : IsHighRankFamily (fun m => substAuxPoly (A' m) (f m))) :
    ∃ c > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ Φ : Formula (arithSignature F) (2 * m + l m),
      FormulaIsMultilinear Φ → formulaPoly Φ = f m →
        ((2 * m : ℕ) : ℝ) ^ (c * Real.log (2 * m : ℕ)) ≤ (Φ.nodeCount : ℝ) := by
  obtain ⟨c, hc, m₀, hm₀⟩ := corollary_3_6 hf
  refine ⟨c, hc, m₀, fun m hm Φ hml hcomp => ?_⟩
  have h1 := hm₀ m hm (formulaSubstAux (A' m) Φ) (hml.substAux (A' m))
    (by rw [formulaPoly_formulaSubstAux, hcomp]; rfl)
  rwa [nodeCount_formulaSubstAux] at h1

/-- `substAuxPoly` commutes with extending base scalars `F → G`. -/
private theorem substAuxPoly_map_algebraMap [CommSemiring F] [CommSemiring G] [Algebra F G]
    {n l : ℕ} (A' : Fin l → G) (f : MvPolynomial (Fin (n + l)) F) :
    substAuxPoly A' (MvPolynomial.map (algebraMap F G) f) = substAuxPoly A' f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [substAuxPoly, MvPolynomial.map_C, MvPolynomial.aeval_C]
    rfl
  | add p q hp hq => simp only [substAuxPoly, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp => simp only [substAuxPoly, map_mul, MvPolynomial.map_X,
    MvPolynomial.aeval_X] at hp ⊢; rw [hp]

/-- **Corollary 3.8 (quantitative)**: If over some field extension `G ⊇ F` there exists an
assignment `A' : Fin l → G` giving `probHighRank m (substAuxPoly A' f) > (2m)^(-log(2m)/256)`
for `m ≥ cor36Threshold`, then every multilinear formula for `f` over `F` has
`nodeCount > (2m) ^ (1e-6 * log (2m)) / 2`. -/
theorem corollary_3_8_quant [Field F] [Field G] [Algebra F G] {m l : ℕ}
    (hm : cor36Threshold ≤ m)
    {f : MvPolynomial (Fin (2 * m + l)) F} (A' : Fin l → G)
    (hhr : ((2 * m : ℕ) : ℝ) ^ (-(1 / 256 : ℝ) * Real.log (2 * m : ℕ)) <
      probHighRank m (substAuxPoly A' f))
    {Φ : Formula (arithSignature F) (2 * m + l)}
    (hml : FormulaIsMultilinear Φ) (hcomp : formulaPoly Φ = f) :
    ((2 * m : ℕ) : ℝ) ^ ((1e-6 : ℝ) * Real.log (2 * m : ℕ)) / 2 < (Φ.nodeCount : ℝ) := by
  let ΦG : Formula (arithSignature G) (2 * m + l) := formulaMapConst (algebraMap F G) Φ
  have hmlG : FormulaIsMultilinear ΦG := hml.mapConst (algebraMap F G)
  have hpolyG : formulaPoly ΦG = MvPolynomial.map (algebraMap F G) f := by
    rw [formulaPoly_formulaMapConst, hcomp]
  have hsubst_eq : substAuxPoly A' (MvPolynomial.map (algebraMap F G) f) = substAuxPoly A' f :=
    substAuxPoly_map_algebraMap A' f
  have h1 := corollary_3_7_quant hm A' (hsubst_eq.symm ▸ hhr) hmlG hpolyG
  simpa [ΦG] using h1

/-- **Corollary 3.8**: If for some field extension `G ⊇ F` there exists an assignment
`A'_m : Fin (l m) → G` making `substAuxPoly A' (f m)` high-rank over `G`, then every multilinear
formula for `f m` over `F` has size `≥ (2m) ^ (c * log (2m))`. -/
theorem corollary_3_8 [Field F] [Field G] [Algebra F G] {l : ℕ → ℕ}
    {f : (m : ℕ) → MvPolynomial (Fin (2 * m + l m)) F}
    (A' : (m : ℕ) → Fin (l m) → G)
    (hf : IsHighRankFamily (fun m => substAuxPoly (A' m) (f m))) :
    ∃ c > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ Φ : Formula (arithSignature F) (2 * m + l m),
      FormulaIsMultilinear Φ → formulaPoly Φ = f m →
        ((2 * m : ℕ) : ℝ) ^ (c * Real.log (2 * m : ℕ)) ≤ (Φ.nodeCount : ℝ) := by
  have hfG : IsHighRankFamily (fun m =>
      substAuxPoly (A' m) (MvPolynomial.map (algebraMap F G) (f m))) := by
    convert hf using 2 with m
    exact substAuxPoly_map_algebraMap (A' m) (f m)
  obtain ⟨c, hc, m₀, hm₀⟩ := corollary_3_7 A' hfG
  refine ⟨c, hc, m₀, fun m hm Φ hml hcomp => ?_⟩
  let ΦG : Formula (arithSignature G) (2 * m + l m) := formulaMapConst (algebraMap F G) Φ
  have h1 := hm₀ m hm ΦG (hml.mapConst (algebraMap F G))
    (by rw [formulaPoly_formulaMapConst, hcomp])
  simpa [ΦG] using h1

end Papers.toc_v002a006
