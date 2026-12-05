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

public import Cslib.Computability.Circuit.Basic
public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Arithmetic.VP
public import CslibFrontier.Computability.Circuit.Formula
public import CslibFrontier.Computability.Circuit.Formula.NodeCount
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Instances.Real.Lemmas

import CslibFrontier.Computability.Circuit.Program
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Multilinear Circuits, Formulas, and Partial-Derivatives Matrices

This module defines the objects of Sections 1–3 of Ran Raz,
*Separation of Multilinear Circuit and Formula Size* (Theory of Computing 2(6):121–135, 2006,
`doi:10.4086/toc.2006.v002a006`), built on the canonical `Cslib.Circuits.Circuit`,
`Cslib.Circuits.Formula`, `Cslib.Circuits.arithSignature`, and `MvPolynomial` carriers.

## Main definitions

* `Papers.toc_v002a006.IsMultilinearPoly`: multilinear polynomials (every exponent `≤ 1`).
* `Papers.toc_v002a006.formulaPoly`, `Papers.toc_v002a006.formulaVars`: formal polynomial and
  syntactic variable set of an arithmetic formula.
* `Papers.toc_v002a006.FormulaIsMultilinear`,
  `Papers.toc_v002a006.FormulaIsSyntacticMultilinear`: semantic and syntactic multilinearity
  for arithmetic formulas (Sections 1.1 and 2).
* `Papers.toc_v002a006.CircuitIsMultilinear`,
  `Papers.toc_v002a006.CircuitIsSyntacticMultilinear`: semantic and syntactic multilinearity
  for arithmetic circuits (Sections 1.1 and 2).
* `Papers.toc_v002a006.partialDerivMatrix`: the partial-derivatives matrix `M_f` (Section 3.1).
* `Papers.toc_v002a006.LeafPath`, `Papers.toc_v002a006.IsUnbalanced`,
  `Papers.toc_v002a006.FormulaIsWeak`: central paths, `k`-unbalanced nodes, and `k`-weakness
  (Section 3.2).
* `Papers.toc_v002a006.VarPartition`, `Papers.toc_v002a006.probEvent`,
  `Papers.toc_v002a006.IsHighRankFamily`: random partitions and high-rank polynomial families
  (Sections 3.3–3.4, Definition 3.5).
-/

public section

namespace Papers.toc_v002a006

open Cslib.Circuits MvPolynomial

/-! ### Section 1.1: Multilinear polynomials -/

section MultilinearPoly

variable {σ τ R S : Type*}

/-- A multivariate polynomial is **multilinear** if every variable has exponent at most `1` in
every monomial of its support. -/
@[expose] def IsMultilinearPoly [CommSemiring R] (f : MvPolynomial σ R) : Prop :=
  ∀ d ∈ f.support, ∀ i : σ, d i ≤ 1

/-- The zero polynomial is multilinear. -/
@[simp] theorem isMultilinearPoly_zero [CommSemiring R] :
    IsMultilinearPoly (0 : MvPolynomial σ R) := by
  intro d hd
  simp at hd

/-- Constant polynomials are multilinear. -/
@[simp] theorem isMultilinearPoly_C [CommSemiring R] (c : R) :
    IsMultilinearPoly (C c : MvPolynomial σ R) := by
  classical
  intro d hd i
  have h0 : d = 0 := by
    rw [mem_support_iff, coeff_C] at hd
    by_contra hne
    exact hd (by simp [Ne.symm hne])
  simp [h0]

/-- The polynomial `1` is multilinear. -/
@[simp] theorem isMultilinearPoly_one [CommSemiring R] :
    IsMultilinearPoly (1 : MvPolynomial σ R) := by
  simpa using isMultilinearPoly_C (σ := σ) (1 : R)

/-- Every single variable `X i` is multilinear. -/
@[simp] theorem isMultilinearPoly_X [CommSemiring R] (i : σ) :
    IsMultilinearPoly (X i : MvPolynomial σ R) := by
  classical
  intro d hd j
  rw [mem_support_iff, coeff_X] at hd
  have hEq : Finsupp.single i 1 = d := by
    by_contra hne
    exact hd (by simp [hne])
  subst hEq
  by_cases hji : i = j
  · subst hji; simp
  · simp [Finsupp.single_eq_of_ne (Ne.symm hji)]

/-- Sums of multilinear polynomials are multilinear. -/
theorem IsMultilinearPoly.add [CommSemiring R] {f g : MvPolynomial σ R}
    (hf : IsMultilinearPoly f) (hg : IsMultilinearPoly g) :
    IsMultilinearPoly (f + g) := by
  classical
  intro d hd i
  rcases Finset.mem_union.mp (support_add hd) with h | h
  · exact hf d h i
  · exact hg d h i

/-- Scalar multiples of multilinear polynomials are multilinear. -/
theorem IsMultilinearPoly.smul [CommSemiring R] (c : R) {f : MvPolynomial σ R}
    (hf : IsMultilinearPoly f) : IsMultilinearPoly (c • f) := by
  intro d hd i
  exact hf d (support_smul hd) i

/-- Finite sums of multilinear polynomials are multilinear. -/
theorem IsMultilinearPoly.sum [CommSemiring R] {ι : Type*} (s : Finset ι)
    {f : ι → MvPolynomial σ R} (hf : ∀ x ∈ s, IsMultilinearPoly (f x)) :
    IsMultilinearPoly (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

/-- Every variable of `X i` is `i` (holds over any commutative semiring). -/
theorem vars_X_subset [CommSemiring R] (i : σ) :
    (X i : MvPolynomial σ R).vars ⊆ {i} := by
  classical
  intro x hx
  rw [vars_def, Multiset.mem_toFinset] at hx
  exact Finset.mem_singleton.mpr
    (Multiset.mem_singleton.mp (Multiset.subset_of_le (degrees_X' i) hx))

/-- If `d ∈ f.support` and `d i ≠ 0`, then `i ∈ f.vars`. -/
theorem mem_vars_of_mem_support_of_ne_zero [CommSemiring R] {f : MvPolynomial σ R}
    {d : σ →₀ ℕ} (hd : d ∈ f.support) {i : σ} (hi : d i ≠ 0) : i ∈ f.vars :=
  (mem_vars_iff_mem_support i).mpr ⟨d, hd, Finsupp.mem_support_iff.mpr hi⟩

/-- The product of two multilinear polynomials on disjoint variable sets is multilinear. -/
theorem IsMultilinearPoly.mul_of_disjoint_vars [CommSemiring R] {f g : MvPolynomial σ R}
    (hf : IsMultilinearPoly f) (hg : IsMultilinearPoly g) (hdisj : Disjoint f.vars g.vars) :
    IsMultilinearPoly (f * g) := by
  classical
  intro d hd i
  rw [mem_support_iff, coeff_mul] at hd
  obtain ⟨⟨df, dg⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hadd : df + dg = d := Finset.mem_antidiagonal.mp hmem
  have hdf : df ∈ f.support := mem_support_iff.mpr (left_ne_zero_of_mul hne)
  have hdg : dg ∈ g.support := mem_support_iff.mpr (right_ne_zero_of_mul hne)
  rw [← hadd, Finsupp.add_apply]
  have hfi : df i ≤ 1 := hf df hdf i
  have hgi : dg i ≤ 1 := hg dg hdg i
  by_cases h1 : df i = 0
  · omega
  · have h2 : dg i = 0 := by
      by_contra hne2
      exact Finset.disjoint_left.mp hdisj
        (mem_vars_of_mem_support_of_ne_zero hdf h1)
        (mem_vars_of_mem_support_of_ne_zero hdg hne2)
    omega

/-- Mapping coefficients along a ring homomorphism preserves multilinearity. -/
theorem IsMultilinearPoly.map [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    {f : MvPolynomial σ R} (hf : IsMultilinearPoly f) :
    IsMultilinearPoly (MvPolynomial.map φ f) := by
  intro d hd i
  rw [mem_support_iff, coeff_map] at hd
  exact hf d (mem_support_iff.mpr fun h0 => hd (by rw [h0, map_zero])) i

/-- Injective variable renaming preserves multilinearity. -/
theorem IsMultilinearPoly.rename_of_injective [CommSemiring R] {e : σ → τ}
    (he : Function.Injective e) {f : MvPolynomial σ R} (hf : IsMultilinearPoly f) :
    IsMultilinearPoly (rename e f) := by
  classical
  have hsum : rename e f = ∑ d₀ ∈ f.support, monomial (Finsupp.mapDomain e d₀) (f.coeff d₀) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d₀ _ => ?_
    rw [rename_monomial]
  rw [hsum]
  refine IsMultilinearPoly.sum _ fun d₀ hd₀ => ?_
  intro d hd i
  rw [mem_support_iff, coeff_monomial] at hd
  have hEq : Finsupp.mapDomain e d₀ = d := by
    by_contra hne
    exact hd (by simp [hne])
  subst hEq
  by_cases hi : ∃ j : σ, e j = i
  · obtain ⟨j, rfl⟩ := hi
    rw [Finsupp.mapDomain_apply_of_injective he d₀ j]
    exact hf d₀ hd₀ j
  · have h0 : Finsupp.mapDomain e d₀ i = 0 := Finsupp.mapDomain_of_notMem_range d₀ i hi
    omega

/-- Substituting constants or distinct variables (via `Sum.elim`) preserves multilinearity. -/
theorem IsMultilinearPoly.aeval_elim_X_C [CommSemiring R] [CommSemiring S] [Algebra R S]
    {α β γ : Type*} {e : α → γ} (he : Function.Injective e) (a : β → S)
    {f : MvPolynomial (α ⊕ β) R} (hf : IsMultilinearPoly f) :
    IsMultilinearPoly (aeval (Sum.elim (fun i => (X (e i) : MvPolynomial γ S))
      (fun j => C (a j))) f) := by
  classical
  have hsum : f = ∑ d ∈ f.support, monomial d (f.coeff d) := f.as_sum
  rw [hsum, map_sum]
  refine IsMultilinearPoly.sum _ fun d hd => ?_
  rw [aeval_monomial, IsScalarTower.algebraMap_apply R S (MvPolynomial γ S), algebraMap_eq]
  let sL := d.support.filterMap (fun x => match x with | Sum.inl i => some i | _ => none)
    (by
      rintro (i₁ | j₁) (i₂ | j₂) b h1 h2
      · cases h1; cases h2; rfl
      · cases h2
      · cases h1
      · cases h1)
  let sR := d.support.filterMap (fun x => match x with | Sum.inr j => some j | _ => none)
    (by
      rintro (i₁ | j₁) (i₂ | j₂) b h1 h2
      · cases h1
      · cases h1
      · cases h2
      · cases h1; cases h2; rfl)
  have hprod : (Finsupp.prod d fun x k =>
      Sum.elim (fun i => (X (e i) : MvPolynomial γ S)) (fun j => C (a j)) x ^ k) =
      C (∏ j ∈ sR, a j ^ d (Sum.inr j)) * ∏ i ∈ sL, X (e i) ^ d (Sum.inl i) := by
    rw [Finsupp.prod]
    have hpart : d.support = sL.image Sum.inl ∪ sR.image Sum.inr := by
      ext x
      cases x with
      | inl i => simp [sL, sR]
      | inr j => simp [sL, sR]
    have hdisj : Disjoint (sL.image Sum.inl) (sR.image Sum.inr) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp hx2
      cases h
    rw [hpart, Finset.prod_union hdisj, Finset.prod_image (fun _ _ _ _ h => Sum.inl.inj h),
      Finset.prod_image (fun _ _ _ _ h => Sum.inr.inj h), mul_comm, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [map_pow]
  rw [hprod, ← mul_assoc, ← C_mul]
  rw [C_mul']
  refine IsMultilinearPoly.smul _ ?_
  have hpow : ∀ i ∈ sL, (X (e i) : MvPolynomial γ S) ^ d (Sum.inl i) = X (e i) := by
    intro i hi
    have hmem : Sum.inl i ∈ d.support := by
      simpa [sL] using hi
    have hpos : 0 < d (Sum.inl i) := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
    have hle : d (Sum.inl i) ≤ 1 := hf d hd (Sum.inl i)
    have h1 : d (Sum.inl i) = 1 := by omega
    rw [h1, pow_one]
  rw [Finset.prod_congr rfl hpow]
  clear hpow hprod hsum
  induction sL using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    refine (isMultilinearPoly_X (e i)).mul_of_disjoint_vars ih ?_
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hve : v = e i := by
      have := vars_X_subset (R := S) (e i) hv1
      exact Finset.mem_singleton.mp this
    subst hve
    have hsub : (∏ j ∈ s, (X (e j) : MvPolynomial γ S)).vars ⊆ s.image e := by
      refine (vars_prod (s := s) fun j => (X (e j) : MvPolynomial γ S)).trans ?_
      intro w hw
      obtain ⟨j, hj, hwj⟩ := Finset.mem_biUnion.mp hw
      have hwe : w = e j := Finset.mem_singleton.mp (vars_X_subset (R := S) (e j) hwj)
      exact Finset.mem_image.mpr ⟨j, hj, hwe.symm⟩
    obtain ⟨j, hj, hje⟩ := Finset.mem_image.mp (hsub hv2)
    exact hi (he hje ▸ hj)

/-- Over an integral domain, if `f * g` is multilinear then `f` and `g` have disjoint variable
sets. -/
theorem IsMultilinearPoly.disjoint_vars_of_mul [CommRing R] [IsDomain R] {f g : MvPolynomial σ R}
    (hfg : IsMultilinearPoly (f * g)) : Disjoint f.vars g.vars := by
  classical
  rw [Finset.disjoint_left]
  intro i hif hig
  let e : MvPolynomial σ R ≃ₐ[R] Polynomial (MvPolynomial {j : σ // j ≠ i} R) :=
    (renameEquiv R (Equiv.optionSubtypeNe i).symm).trans
      (optionEquivLeft R {j : σ // j ≠ i})
  have hnotmem_val : i ∉ Set.range (Subtype.val : {j : σ // j ≠ i} → σ) := by
    rintro ⟨⟨y, hy⟩, h⟩; exact hy h
  have hcoeff_e (p : MvPolynomial σ R) (k : ℕ) (d' : {j : σ // j ≠ i} →₀ ℕ) :
      ((e p).coeff k).coeff d' =
        p.coeff (Finsupp.single i k + Finsupp.mapDomain Subtype.val d') := by
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq =>
      simp [map_add, hp, hq]
    | monomial d c =>
      have hm : e (monomial d c) =
          Polynomial.monomial ((Finsupp.mapDomain (Equiv.optionSubtypeNe i).symm d) none)
            (monomial (Finsupp.mapDomain (Equiv.optionSubtypeNe i).symm d).some c) := by
        simp only [e, AlgEquiv.trans_apply, renameEquiv_apply, rename_monomial,
          optionEquivLeft_monomial]
      rw [hm, Polynomial.coeff_monomial]
      have hnone : (Finsupp.mapDomain (Equiv.optionSubtypeNe i).symm d) none = d i := by
        have hsym : (Equiv.optionSubtypeNe i).symm i = none := Equiv.optionSubtypeNe_symm_self i
        rw [← hsym, Finsupp.mapDomain_apply_of_injective (Equiv.optionSubtypeNe i).symm.injective]
      rw [hnone]
      have heq_iff : d = Finsupp.single i k + Finsupp.mapDomain Subtype.val d' ↔
          d i = k ∧ (Finsupp.mapDomain (Equiv.optionSubtypeNe i).symm d).some = d' := by
        constructor
        · intro h
          subst h
          refine ⟨?_, ?_⟩
          · rw [Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.mapDomain_of_notMem_range _ _ hnotmem_val, add_zero]
          · ext ⟨x, hx⟩
            simp only [Finsupp.some_apply]
            have hsym : (Equiv.optionSubtypeNe i).symm x = some ⟨x, hx⟩ :=
              Equiv.optionSubtypeNe_symm_of_ne hx
            rw [← hsym, Finsupp.mapDomain_apply_of_injective
              (Equiv.optionSubtypeNe i).symm.injective, Finsupp.add_apply,
              Finsupp.single_eq_of_ne hx, zero_add,
              Finsupp.mapDomain_apply_of_injective Subtype.val_injective d' ⟨x, hx⟩]
        · rintro ⟨hk, hsome⟩
          ext x
          by_cases hx : x = i
          · subst hx
            rw [hk, Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.mapDomain_of_notMem_range _ _ hnotmem_val, add_zero]
          · have hsym : (Equiv.optionSubtypeNe i).symm x = some ⟨x, hx⟩ :=
              Equiv.optionSubtypeNe_symm_of_ne hx
            have h1 : d' ⟨x, hx⟩ = d x := by
              rw [← hsome, Finsupp.some_apply, ← hsym,
                Finsupp.mapDomain_apply_of_injective (Equiv.optionSubtypeNe i).symm.injective]
            rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hx, zero_add,
              Finsupp.mapDomain_apply_of_injective Subtype.val_injective d' ⟨x, hx⟩, h1]
      rw [Finsupp.single_apply]
      split_ifs with hk
      · rw [coeff_monomial, coeff_monomial]
        split_ifs with hs hd hd
        · rfl
        · exact absurd (heq_iff.mpr ⟨hk, hs⟩) hd
        · exact absurd (heq_iff.mp hd).2 hs
        · rfl
      · rw [coeff_monomial]
        split_ifs with hd
        · exact absurd (heq_iff.mp hd).1 hk
        · simp
  have hdeg_pos (p : MvPolynomial σ R) (hp : i ∈ p.vars) : 1 ≤ (e p).natDegree := by
    rw [mem_vars_iff_mem_support] at hp
    obtain ⟨d, hd, hdi⟩ := hp
    have hd_pos : 1 ≤ d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hdi)
    let d' : {j : σ // j ≠ i} →₀ ℕ := (Finsupp.mapDomain (Equiv.optionSubtypeNe i).symm d).some
    have hdecomp : Finsupp.single i (d i) + Finsupp.mapDomain Subtype.val d' = d := by
      ext x
      by_cases hx : x = i
      · subst hx
        rw [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.mapDomain_of_notMem_range _ _ hnotmem_val, add_zero]
      · have hsym : (Equiv.optionSubtypeNe i).symm x = some ⟨x, hx⟩ :=
          Equiv.optionSubtypeNe_symm_of_ne hx
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hx, zero_add,
          Finsupp.mapDomain_apply_of_injective Subtype.val_injective d' ⟨x, hx⟩]
        simp only [d', Finsupp.some_apply, ← hsym,
          Finsupp.mapDomain_apply_of_injective (Equiv.optionSubtypeNe i).symm.injective]
    have hne : (e p).coeff (d i) ≠ 0 := by
      intro h0
      have hc := hcoeff_e p (d i) d'
      rw [h0, hdecomp] at hc
      have hcz : ((0 : MvPolynomial {j : σ // j ≠ i} R).coeff d') = 0 := by simp
      rw [hcz] at hc
      exact (mem_support_iff.mp hd) hc.symm
    exact le_trans hd_pos (Polynomial.le_natDegree_of_ne_zero hne)
  have hf0 : e f ≠ 0 := by
    intro h0; have := hdeg_pos f hif; simp [h0] at this
  have hg0 : e g ≠ 0 := by
    intro h0; have := hdeg_pos g hig; simp [h0] at this
  have hdeg_mul : 2 ≤ (e (f * g)).natDegree := by
    rw [map_mul, Polynomial.natDegree_mul hf0 hg0]
    have := hdeg_pos f hif
    have := hdeg_pos g hig
    omega
  have hcoeff_ne : (e (f * g)).coeff (e (f * g)).natDegree ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (by rw [map_mul]; exact mul_ne_zero hf0 hg0)
  obtain ⟨d', hd'⟩ := MvPolynomial.support_nonempty.mpr hcoeff_ne
  set k := (e (f * g)).natDegree
  set d : σ →₀ ℕ := Finsupp.single i k + Finsupp.mapDomain Subtype.val d'
  have hd_mem : d ∈ (f * g).support := by
    rw [mem_support_iff, ← hcoeff_e (f * g) k d']
    exact mem_support_iff.mp hd'
  have hdi : d i = k := by
    rw [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.mapDomain_of_notMem_range _ _ hnotmem_val, add_zero]
  have hle1 : d i ≤ 1 := hfg d hd_mem i
  omega

end MultilinearPoly

/-! ### Sections 1.1 & 2: Multilinear Arithmetic Formulas and Circuits -/

section FormulaAndCircuit

variable {F G : Type*} {n m : ℕ}

/-- The formal polynomial computed by an arithmetic formula. -/
noncomputable def formulaPoly [CommSemiring F] (Φ : Formula (arithSignature F) n) :
    MvPolynomial (Fin n) F :=
  Φ.eval (arithInterpretationWith F C) X

/-- An input leaf computes `X i`. -/
@[simp] theorem formulaPoly_input [CommSemiring F] (i : Fin n) :
    formulaPoly (.input i : Formula (arithSignature F) n) = X i := by rfl

/-- A constant leaf computes `C c`. -/
@[simp] theorem formulaPoly_const [CommSemiring F] (c : F)
    (args : Fin 0 → Formula (arithSignature F) n) :
    formulaPoly (.gate (.const c) args) = C c := by rfl

/-- A sum gate computes the sum of its children's polynomials. -/
@[simp] theorem formulaPoly_add [CommSemiring F]
    (args : Fin 2 → Formula (arithSignature F) n) :
    formulaPoly (.gate .add args) = formulaPoly (args 0) + formulaPoly (args 1) := by rfl

/-- A product gate computes the product of its children's polynomials. -/
@[simp] theorem formulaPoly_mul [CommSemiring F]
    (args : Fin 2 → Formula (arithSignature F) n) :
    formulaPoly (.gate .mul args) = formulaPoly (args 0) * formulaPoly (args 1) := by rfl

/-- The set of input variables occurring syntactically in an arithmetic formula (`X_v`). -/
def formulaVars : Formula (arithSignature F) n → Finset (Fin n)
  | .input i => {i}
  | .gate _ args => Finset.univ.biUnion fun j => formulaVars (args j)

/-- An input leaf contains only variable `i`. -/
@[simp] theorem formulaVars_input (i : Fin n) :
    formulaVars (.input i : Formula (arithSignature F) n) = {i} := by rfl

/-- A constant leaf contains no variables. -/
@[simp] theorem formulaVars_const (c : F) (args : Fin 0 → Formula (arithSignature F) n) :
    formulaVars (.gate (.const c) args) = ∅ := by
  simp [formulaVars]

/-- The variables of a sum gate are the union of its children's variables. -/
@[simp] theorem formulaVars_add (args : Fin 2 → Formula (arithSignature F) n) :
    formulaVars (.gate .add args) = formulaVars (args 0) ∪ formulaVars (args 1) := by
  simp [formulaVars, Fin.exists_fin_two, Finset.ext_iff]

/-- The variables of a product gate are the union of its children's variables. -/
@[simp] theorem formulaVars_mul (args : Fin 2 → Formula (arithSignature F) n) :
    formulaVars (.gate .mul args) = formulaVars (args 0) ∪ formulaVars (args 1) := by
  simp [formulaVars, Fin.exists_fin_two, Finset.ext_iff]

/-- Every variable occurring in `formulaPoly Φ` occurs syntactically in `formulaVars Φ`. -/
theorem vars_formulaPoly_subset [CommSemiring F] (Φ : Formula (arithSignature F) n) :
    (formulaPoly Φ).vars ⊆ formulaVars Φ := by
  classical
  induction Φ with
  | input i => exact vars_X_subset i
  | gate op args ih =>
    cases op with
    | const c => simp [vars_C]
    | add =>
      rw [formulaPoly_add, formulaVars_add]
      exact (vars_add_subset _ _).trans (Finset.union_subset_union (ih 0) (ih 1))
    | mul =>
      rw [formulaPoly_mul, formulaVars_mul]
      exact (vars_mul _ _).trans (Finset.union_subset_union (ih 0) (ih 1))

/-- Semantic multilinearity of an arithmetic formula (Section 1.1): every subformula computes a
multilinear polynomial. -/
@[expose] def FormulaIsMultilinear [CommSemiring F] : Formula (arithSignature F) n → Prop
  | .input _ => True
  | .gate op args =>
      IsMultilinearPoly (formulaPoly (.gate op args)) ∧ ∀ j, FormulaIsMultilinear (args j)

/-- An input leaf is multilinear. -/
@[simp] theorem formulaIsMultilinear_input [CommSemiring F] (i : Fin n) :
    FormulaIsMultilinear (.input i : Formula (arithSignature F) n) := trivial

/-- A constant leaf is multilinear. -/
@[simp] theorem formulaIsMultilinear_const [CommSemiring F] (c : F)
    (args : Fin 0 → Formula (arithSignature F) n) :
    FormulaIsMultilinear (.gate (.const c) args) :=
  ⟨isMultilinearPoly_C c, fun j => j.elim0⟩

/-- The polynomial computed by a multilinear formula is multilinear. -/
theorem FormulaIsMultilinear.isMultilinearPoly [CommSemiring F]
    {Φ : Formula (arithSignature F) n} (h : FormulaIsMultilinear Φ) :
    IsMultilinearPoly (formulaPoly Φ) := by
  cases Φ with
  | input i => exact isMultilinearPoly_X i
  | gate op args => exact h.1

/-- Syntactic multilinearity of an arithmetic formula (Section 2): at every product gate, the
syntactic variable sets of its two children are disjoint. -/
@[expose] def FormulaIsSyntacticMultilinear : Formula (arithSignature F) n → Prop
  | .input _ => True
  | .gate .mul args =>
      Disjoint (formulaVars (args 0)) (formulaVars (args 1)) ∧
        ∀ j, FormulaIsSyntacticMultilinear (args j)
  | .gate .add args => ∀ j, FormulaIsSyntacticMultilinear (args j)
  | .gate (.const _) _ => True

/-- Every syntactic multilinear formula is semantically multilinear. -/
theorem FormulaIsSyntacticMultilinear.isMultilinear [CommSemiring F]
    {Φ : Formula (arithSignature F) n} (h : FormulaIsSyntacticMultilinear Φ) :
    FormulaIsMultilinear Φ := by
  induction Φ with
  | input i => trivial
  | gate op args ih =>
    cases op with
    | const c => exact formulaIsMultilinear_const c args
    | add =>
      have hch : ∀ j, FormulaIsMultilinear (args j) := fun j => ih j (h j)
      exact ⟨(hch 0).isMultilinearPoly.add (hch 1).isMultilinearPoly, hch⟩
    | mul =>
      have hch : ∀ j, FormulaIsMultilinear (args j) := fun j => ih j (h.2 j)
      have hdisj : Disjoint (formulaPoly (args 0)).vars (formulaPoly (args 1)).vars :=
        h.1.mono (vars_formulaPoly_subset (args 0)) (vars_formulaPoly_subset (args 1))
      exact ⟨(hch 0).isMultilinearPoly.mul_of_disjoint_vars (hch 1).isMultilinearPoly hdisj, hch⟩

/-- Map the constant symbols of an arithmetic formula along `φ : F → G`. -/
def formulaMapConst (φ : F → G) : Formula (arithSignature F) n → Formula (arithSignature G) n
  | .input i => .input i
  | .gate .add args => .gate .add fun j => formulaMapConst φ (args j)
  | .gate .mul args => .gate .mul fun j => formulaMapConst φ (args j)
  | .gate (.const c) _ => .gate (.const (φ c)) Fin.elim0

/-- Mapping constants preserves `nodeCount`. -/
@[simp] theorem nodeCount_formulaMapConst (φ : F → G) (Φ : Formula (arithSignature F) n) :
    (formulaMapConst φ Φ).nodeCount = Φ.nodeCount := by
  induction Φ with
  | input i => rfl
  | gate op args ih =>
    cases op with
    | add => simp [formulaMapConst, Fin.sum_univ_two, ih]
    | mul => simp [formulaMapConst, Fin.sum_univ_two, ih]
    | const c => simp [formulaMapConst]

/-- Mapping constants preserves `formulaVars`. -/
@[simp] theorem formulaVars_formulaMapConst (φ : F → G) (Φ : Formula (arithSignature F) n) :
    formulaVars (formulaMapConst φ Φ) = formulaVars Φ := by
  induction Φ with
  | input i => rfl
  | gate op args ih =>
    cases op with
    | add => simp [formulaMapConst, ih]
    | mul => simp [formulaMapConst, ih]
    | const c => simp [formulaMapConst]

/-- Mapping constants along a ring homomorphism maps `formulaPoly` by `MvPolynomial.map`. -/
theorem formulaPoly_formulaMapConst [CommSemiring F] [CommSemiring G] (φ : F →+* G)
    (Φ : Formula (arithSignature F) n) :
    formulaPoly (formulaMapConst φ Φ) = MvPolynomial.map φ (formulaPoly Φ) := by
  induction Φ with
  | input i => simp [formulaMapConst]
  | gate op args ih =>
    cases op with
    | add => simp [formulaMapConst, ih, map_add]
    | mul => simp [formulaMapConst, ih, map_mul]
    | const c => simp [formulaMapConst, map_C]

/-- Mapping constants along a ring homomorphism preserves semantic multilinearity. -/
theorem FormulaIsMultilinear.mapConst [CommSemiring F] [CommSemiring G] (φ : F →+* G)
    {Φ : Formula (arithSignature F) n} (h : FormulaIsMultilinear Φ) :
    FormulaIsMultilinear (formulaMapConst φ Φ) := by
  induction Φ with
  | input i => trivial
  | gate op args ih =>
    cases op with
    | add =>
      refine ⟨?_, fun j => ih j (h.2 j)⟩
      rw [formulaPoly_add, formulaPoly_formulaMapConst, formulaPoly_formulaMapConst, ← map_add]
      exact h.1.map φ
    | mul =>
      refine ⟨?_, fun j => ih j (h.2 j)⟩
      rw [formulaPoly_mul, formulaPoly_formulaMapConst, formulaPoly_formulaMapConst, ← map_mul]
      exact h.1.map φ
    | const c => exact formulaIsMultilinear_const (φ c) _

/-- Renaming the inputs of an arithmetic formula renames its polynomial. -/
theorem formulaPoly_rename [CommSemiring F] (f : Fin n → Fin m) (Φ : Formula (arithSignature F) n) :
    formulaPoly (Φ.rename f) = MvPolynomial.rename f (formulaPoly Φ) := by
  induction Φ with
  | input i => simp [Formula.rename]
  | gate op args ih =>
    cases op with
    | add =>
      change formulaPoly (.gate .add fun j => (args j).rename f) = _
      rw [formulaPoly_add, formulaPoly_add, ih 0, ih 1, map_add]
    | mul =>
      change formulaPoly (.gate .mul fun j => (args j).rename f) = _
      rw [formulaPoly_mul, formulaPoly_mul, ih 0, ih 1, map_mul]
    | const c => simp [Formula.rename]

/-- Renaming the inputs maps `formulaVars` by `Finset.image f`. -/
theorem formulaVars_rename (f : Fin n → Fin m) (Φ : Formula (arithSignature F) n) :
    formulaVars (Φ.rename f) = (formulaVars Φ).image f := by
  classical
  induction Φ with
  | input i => simp [Formula.rename]
  | gate op args ih =>
    cases op with
    | add =>
      change formulaVars (.gate .add fun j => (args j).rename f) = _
      rw [formulaVars_add, formulaVars_add, ih 0, ih 1, Finset.image_union]
    | mul =>
      change formulaVars (.gate .mul fun j => (args j).rename f) = _
      rw [formulaVars_mul, formulaVars_mul, ih 0, ih 1, Finset.image_union]
    | const c => simp [Formula.rename]

/-- Renaming preserves `nodeCount`. -/
@[simp] theorem nodeCount_rename (f : Fin n → Fin m) (Φ : Formula (arithSignature F) n) :
    (Φ.rename f).nodeCount = Φ.nodeCount := by
  rw [Formula.nodeCount, Formula.nodeCount, Formula.leafSize_rename,
    ← Formula.cost_one, ← Formula.cost_one, Formula.cost_rename]

/-- Injective renaming preserves syntactic multilinearity. -/
theorem FormulaIsSyntacticMultilinear.rename {f : Fin n → Fin m} (hf : Function.Injective f)
    {Φ : Formula (arithSignature F) n} (h : FormulaIsSyntacticMultilinear Φ) :
    FormulaIsSyntacticMultilinear (Φ.rename f) := by
  induction Φ with
  | input i => trivial
  | gate op args ih =>
    cases op with
    | const c => trivial
    | add => exact fun j => ih j (h j)
    | mul =>
      change Disjoint (formulaVars ((args 0).rename f)) (formulaVars ((args 1).rename f)) ∧
        ∀ j, FormulaIsSyntacticMultilinear ((args j).rename f)
      refine ⟨?_, fun j => ih j (h.2 j)⟩
      rw [formulaVars_rename, formulaVars_rename]
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy1
      obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hy2
      exact Finset.disjoint_left.mp h.1 ha (hf hab ▸ hb)

/-- Semantic multilinearity of an arithmetic circuit (Section 1.1): every wire computes a
multilinear polynomial. -/
@[expose] def CircuitIsMultilinear [CommSemiring F] (c : Circuit (arithSignature F) n m) : Prop :=
  ∀ w : Wire n c.size,
    IsMultilinearPoly (c.program.trace (arithInterpretationWith F C) X w)

/-- Syntactic multilinearity of an arithmetic circuit (Section 2): at every product gate, the
input-variable supports of its two input wires are disjoint. -/
@[expose] def CircuitIsSyntacticMultilinear (c : Circuit (arithSignature F) n m) : Prop :=
  ∀ k : Fin c.size,
    match c.program.lines k with
    | ⟨.mul, wires⟩ =>
        Disjoint (c.program.wireSupport (wires 0)) (c.program.wireSupport (wires 1))
    | _ => True

/-- Every variable in the polynomial carried by wire `w` lies in `p.wireSupport w`. -/
theorem vars_trace_subset_wireSupport [CommSemiring F] {g : ℕ}
    (p : Program (arithSignature F) n g) (w : Wire n g) :
    (p.trace (arithInterpretationWith F C) X w).vars ⊆ p.wireSupport w := by
  classical
  refine p.wire_induction (P := fun w =>
      (p.trace (arithInterpretationWith F C) X w).vars ⊆ p.wireSupport w)
    (input := fun i => ?_) (gate := fun k ih => ?_) w
  · rw [Program.trace_input, Program.wireSupport_input]
    exact vars_X_subset i
  · rw [Program.trace_gate]
    have hsup : p.wireSupport (.gate k) =
        Finset.univ.biUnion fun a => p.wireSupport ((p.lines k).wires a) := by
      have := p.trace_gate (supportInterpretation (arithSignature F) n) (fun i => {i}) k
      exact this
    rw [hsup]
    generalize p.lines k = line at ih ⊢
    rcases line with ⟨op, wires⟩
    cases op with
    | const c =>
      simp [arithInterpretationWith]
    | add =>
      simp only [arithInterpretationWith]
      have h0 : (p.trace (arithInterpretationWith F C) X (wires 0)).vars ⊆
          p.wireSupport (wires 0) := ih 0
      have h1 : (p.trace (arithInterpretationWith F C) X (wires 1)).vars ⊆
          p.wireSupport (wires 1) := ih 1
      refine (vars_add_subset _ _).trans (Finset.union_subset ?_ ?_)
      · exact h0.trans (Finset.subset_biUnion_of_mem (fun a => p.wireSupport (wires a))
          (Finset.mem_univ (0 : Fin 2)))
      · exact h1.trans (Finset.subset_biUnion_of_mem (fun a => p.wireSupport (wires a))
          (Finset.mem_univ (1 : Fin 2)))
    | mul =>
      simp only [arithInterpretationWith]
      have h0 : (p.trace (arithInterpretationWith F C) X (wires 0)).vars ⊆
          p.wireSupport (wires 0) := ih 0
      have h1 : (p.trace (arithInterpretationWith F C) X (wires 1)).vars ⊆
          p.wireSupport (wires 1) := ih 1
      refine (vars_mul _ _).trans (Finset.union_subset ?_ ?_)
      · exact h0.trans (Finset.subset_biUnion_of_mem (fun a => p.wireSupport (wires a))
          (Finset.mem_univ (0 : Fin 2)))
      · exact h1.trans (Finset.subset_biUnion_of_mem (fun a => p.wireSupport (wires a))
          (Finset.mem_univ (1 : Fin 2)))

/-- Every syntactic multilinear circuit is semantically multilinear. -/
theorem CircuitIsSyntacticMultilinear.isMultilinear [CommSemiring F]
    {c : Circuit (arithSignature F) n m} (h : CircuitIsSyntacticMultilinear c) :
    CircuitIsMultilinear c := by
  intro w
  refine c.program.wire_induction (P := fun w =>
      IsMultilinearPoly (c.program.trace (arithInterpretationWith F C) X w))
    (input := fun i => isMultilinearPoly_X i) (gate := fun k ih => ?_) w
  rw [Program.trace_gate]
  have hk := h k
  generalize c.program.lines k = line at ih hk ⊢
  rcases line with ⟨op, wires⟩
  cases op with
  | const c' => exact isMultilinearPoly_C c'
  | add =>
    simp only [arithInterpretationWith]
    exact (ih 0).add (ih 1)
  | mul =>
    simp only [arithInterpretationWith]
    have hdisj : Disjoint
        (c.program.trace (arithInterpretationWith F C) X (wires 0)).vars
        (c.program.trace (arithInterpretationWith F C) X (wires 1)).vars :=
      hk.mono (vars_trace_subset_wireSupport c.program (wires 0))
        (vars_trace_subset_wireSupport c.program (wires 1))
    exact (ih 0).mul_of_disjoint_vars (ih 1) hdisj

end FormulaAndCircuit

/-! ### Section 3.1: Partial-derivatives matrix -/

section PartialDerivMatrix

/-- The multilinear monomial in `α ⊕ β` corresponding to subsets `S ⊆ α` and `T ⊆ β`. -/
@[expose] noncomputable def sumMonomial {α β : Type*} (S : Finset α) (T : Finset β) :
    (α ⊕ β) →₀ ℕ :=
  S.sum (fun i => Finsupp.single (Sum.inl i) 1) + T.sum (fun j => Finsupp.single (Sum.inr j) 1)

/-- Pointwise evaluation of a finite sum of `Finsupp`s. -/
private theorem finsupp_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finsupp.add_apply, ih, Finset.sum_insert hx]

/-- `sumMonomial` on empty sets is `0`. -/
@[simp] theorem sumMonomial_empty {α β : Type*} :
    sumMonomial (∅ : Finset α) (∅ : Finset β) = 0 := by
  simp [sumMonomial]

/-- `sumMonomial` on singletons `{i}` and `{j}`. -/
theorem sumMonomial_singleton {α β : Type*} (i : α) (j : β) :
    sumMonomial ({i} : Finset α) ({j} : Finset β) =
      Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1 := by
  simp [sumMonomial]

/-- Evaluation of `sumMonomial S T` at `Sum.inl i`. -/
theorem sumMonomial_inl {α β : Type*} [DecidableEq α] (S : Finset α) (T : Finset β)
    (i : α) : sumMonomial S T (.inl i) = if i ∈ S then 1 else 0 := by
  classical
  rw [sumMonomial, Finsupp.add_apply, finsupp_sum_apply, finsupp_sum_apply]
  have hT : ∑ j ∈ T, Finsupp.single (Sum.inr j : α ⊕ β) 1 (.inl i) = 0 :=
    Finset.sum_eq_zero fun j _ => Finsupp.single_eq_of_ne (by simp)
  rw [hT, add_zero]
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp
    · intro a _ hai; exact Finsupp.single_eq_of_ne (fun h => hai (Sum.inl.inj h).symm)
    · intro h; exact absurd hi h
  · simp only [hi, ↓reduceIte]
    exact Finset.sum_eq_zero fun a ha =>
      Finsupp.single_eq_of_ne (fun h => hi (Sum.inl.inj h ▸ ha))

/-- Evaluation of `sumMonomial S T` at `Sum.inr j`. -/
theorem sumMonomial_inr {α β : Type*} [DecidableEq β] (S : Finset α) (T : Finset β)
    (j : β) : sumMonomial S T (.inr j) = if j ∈ T then 1 else 0 := by
  classical
  rw [sumMonomial, Finsupp.add_apply, finsupp_sum_apply, finsupp_sum_apply]
  have hS : ∑ i ∈ S, Finsupp.single (Sum.inl i : α ⊕ β) 1 (.inr j) = 0 :=
    Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (by simp)
  rw [hS, zero_add]
  by_cases hj : j ∈ T
  · simp only [hj, ↓reduceIte]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; exact Finsupp.single_eq_of_ne (fun h => hbj (Sum.inr.inj h).symm)
    · intro h; exact absurd hj h
  · simp only [hj, ↓reduceIte]
    exact Finset.sum_eq_zero fun b hb =>
      Finsupp.single_eq_of_ne (fun h => hj (Sum.inr.inj h ▸ hb))

/-- `sumMonomial` is additive over disjoint unions. -/
theorem sumMonomial_union {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S₁ S₂ : Finset α} {T₁ T₂ : Finset β} (hS : Disjoint S₁ S₂) (hT : Disjoint T₁ T₂) :
    sumMonomial (S₁ ∪ S₂) (T₁ ∪ T₂) = sumMonomial S₁ T₁ + sumMonomial S₂ T₂ := by
  simp only [sumMonomial, Finset.sum_union hS, Finset.sum_union hT]
  ac_rfl

/-- The **partial-derivatives matrix** `M_f` of a polynomial `f` over `α ⊕ β` (Section 3.1): rows
are indexed by subsets of `α`, columns by subsets of `β`, and the `(S, T)` entry is the
coefficient of the multilinear monomial `∏_{i ∈ S} y_i · ∏_{j ∈ T} z_j` in `f`. -/
@[expose] noncomputable def partialDerivMatrix {α β R : Type*} [CommSemiring R]
    (f : MvPolynomial (α ⊕ β) R) : Matrix (Finset α) (Finset β) R :=
  Matrix.of fun S T => f.coeff (sumMonomial S T)

/-- Entry evaluation for `partialDerivMatrix`. -/
@[simp] theorem partialDerivMatrix_apply {α β R : Type*} [CommSemiring R]
    (f : MvPolynomial (α ⊕ β) R) (S : Finset α) (T : Finset β) :
    partialDerivMatrix f S T = f.coeff (sumMonomial S T) := by rfl

/-- The partial-derivatives matrix of `0` is `0`. -/
@[simp] theorem partialDerivMatrix_zero {α β R : Type*} [CommSemiring R] :
    partialDerivMatrix (0 : MvPolynomial (α ⊕ β) R) = 0 := by
  ext S T; simp

/-- The partial-derivatives matrix scales linearly. -/
theorem partialDerivMatrix_smul {α β R : Type*} [CommSemiring R] (c : R)
    (f : MvPolynomial (α ⊕ β) R) :
    partialDerivMatrix (c • f) = c • partialDerivMatrix f := by
  ext S T; simp

end PartialDerivMatrix

/-! ### Section 3.2: Unbalanced nodes, central paths, and `k`-weakness -/

section WeakFormulas

/-- Canonical bijection `Fin m ⊕ Fin m ≃ Fin (2 * m)` splitting `2 * m` variables into `Y`
(indices `< m`) and `Z` (indices `≥ m`). -/
@[expose] def sumToFin2 (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) where
  toFun
    | .inl i => ⟨i.1, by omega⟩
    | .inr j => ⟨m + j.1, by omega⟩
  invFun k :=
    if h : k.1 < m then .inl ⟨k.1, h⟩ else .inr ⟨k.1 - m, by omega⟩
  left_inv x := by
    cases x with
    | inl i => simp [i.2]
    | inr j =>
      have h : ¬ (m + j.1 < m) := by omega
      simp [h]
  right_inv k := by
    by_cases h : k.1 < m
    · simp [h]
    · ext; simp [h]; omega

/-- The `Y`-variables occurring in a formula over `Fin (2 * m)`. -/
@[expose] def formulaYVars {F : Type*} (m : ℕ) (Φ : Formula (arithSignature F) (2 * m)) :
    Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m => sumToFin2 m (.inl i) ∈ formulaVars Φ

/-- The `Z`-variables occurring in a formula over `Fin (2 * m)`. -/
@[expose] def formulaZVars {F : Type*} (m : ℕ) (Φ : Formula (arithSignature F) (2 * m)) :
    Finset (Fin m) :=
  Finset.univ.filter fun j : Fin m => sumToFin2 m (.inr j) ∈ formulaVars Φ

/-- Membership characterization for `formulaYVars`. -/
@[simp] theorem mem_formulaYVars {F : Type*} {m : ℕ} {Φ : Formula (arithSignature F) (2 * m)}
    {i : Fin m} :
    i ∈ formulaYVars m Φ ↔ sumToFin2 m (.inl i) ∈ formulaVars Φ := by
  simp [formulaYVars]

/-- Membership characterization for `formulaZVars`. -/
@[simp] theorem mem_formulaZVars {F : Type*} {m : ℕ} {Φ : Formula (arithSignature F) (2 * m)}
    {j : Fin m} :
    j ∈ formulaZVars m Φ ↔ sumToFin2 m (.inr j) ∈ formulaVars Φ := by
  simp [formulaZVars]

/-- `|Y_v| + |Z_v| = |X_v|`. -/
theorem card_formulaYVars_add_card_formulaZVars {F : Type*} (m : ℕ)
    (Φ : Formula (arithSignature F) (2 * m)) :
    (formulaYVars m Φ).card + (formulaZVars m Φ).card = (formulaVars Φ).card := by
  classical
  have h1 : (formulaYVars m Φ).card =
      ((formulaVars Φ).filter fun k : Fin (2 * m) => k.1 < m).card := by
    refine Finset.card_bij (fun i _ => sumToFin2 m (.inl i)) ?_ ?_ ?_
    · intro i hi
      simp only [formulaYVars, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_filter.mpr ⟨hi, i.2⟩
    · intro i₁ _ i₂ _ h
      exact Sum.inl.inj ((sumToFin2 m).injective h)
    · intro k hk
      obtain ⟨hkΦ, hkm⟩ := Finset.mem_filter.mp hk
      refine ⟨⟨k.1, hkm⟩, ?_, by ext; rfl⟩
      simp only [formulaYVars, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hkΦ
  have h2 : (formulaZVars m Φ).card =
      ((formulaVars Φ).filter fun k : Fin (2 * m) => ¬ k.1 < m).card := by
    refine Finset.card_bij (fun j _ => sumToFin2 m (.inr j)) ?_ ?_ ?_
    · intro j hj
      simp only [formulaZVars, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_filter.mpr ⟨hj, by simp [sumToFin2]⟩
    · intro j₁ _ j₂ _ h
      exact Sum.inr.inj ((sumToFin2 m).injective h)
    · intro k hk
      obtain ⟨hkΦ, hkm⟩ := Finset.mem_filter.mp hk
      refine ⟨⟨k.1 - m, by omega⟩, ?_, by ext; simp [sumToFin2]; omega⟩
      simp only [formulaZVars, Finset.mem_filter, Finset.mem_univ, true_and]
      have hEq : sumToFin2 m (.inr ⟨k.1 - m, by omega⟩) = k := by
        ext; simp [sumToFin2]; omega
      rwa [hEq]
  rw [h1, h2, Finset.card_filter_add_card_filter_not]

/-- Average `b(v) = (|Y_v| + |Z_v|) / 2` (Section 3.2). -/
@[expose] noncomputable def avgVars {F : Type*} (m : ℕ) (Φ : Formula (arithSignature F) (2 * m)) :
    ℝ :=
  (((formulaYVars m Φ).card + (formulaZVars m Φ).card : ℕ) : ℝ) / 2

/-- Minimum `a(v) = min (|Y_v|, |Z_v|)` (Section 3.2). -/
@[expose] def minVars {F : Type*} (m : ℕ) (Φ : Formula (arithSignature F) (2 * m)) : ℕ :=
  min (formulaYVars m Φ).card (formulaZVars m Φ).card

/-- Imbalance `d(v) = b(v) - a(v)` (Section 3.2). -/
@[expose] noncomputable def imbalance {F : Type*} (m : ℕ) (Φ : Formula (arithSignature F) (2 * m)) :
    ℝ :=
  avgVars m Φ - (minVars m Φ : ℝ)

/-- `b(v) = |X_v| / 2`. -/
theorem avgVars_eq_card_div_two {F : Type*} (m : ℕ) (Φ : Formula (arithSignature F) (2 * m)) :
    avgVars m Φ = ((formulaVars Φ).card : ℝ) / 2 := by
  rw [avgVars, card_formulaYVars_add_card_formulaZVars]

/-- The minimum `a(v)` never exceeds the average `b(v)`. -/
theorem minVars_le_avgVars {F : Type*} (m : ℕ) (Φ : Formula (arithSignature F) (2 * m)) :
    (minVars m Φ : ℝ) ≤ avgVars m Φ := by
  have h1 : (minVars m Φ : ℝ) ≤ ((formulaYVars m Φ).card : ℝ) := by
    exact_mod_cast min_le_left (formulaYVars m Φ).card (formulaZVars m Φ).card
  have h2 : (minVars m Φ : ℝ) ≤ ((formulaZVars m Φ).card : ℝ) := by
    exact_mod_cast min_le_right (formulaYVars m Φ).card (formulaZVars m Φ).card
  rw [avgVars]; push_cast; linarith

/-- Imbalance `d(v) = b(v) - a(v)` is always nonnegative. -/
theorem imbalance_nonneg {F : Type*} (m : ℕ) (Φ : Formula (arithSignature F) (2 * m)) :
    0 ≤ imbalance m Φ := by
  rw [imbalance]
  linarith [minVars_le_avgVars m Φ]

/-- `2 * d(v) = |2 * |Y_v| - |X_v||`. -/
theorem two_mul_imbalance_eq_abs {F : Type*} (m : ℕ) (Φ : Formula (arithSignature F) (2 * m)) :
    2 * imbalance m Φ =
      |2 * ((formulaYVars m Φ).card : ℝ) - ((formulaVars Φ).card : ℝ)| := by
  have hsum : ((formulaYVars m Φ).card : ℝ) + ((formulaZVars m Φ).card : ℝ) =
      ((formulaVars Φ).card : ℝ) := by
    exact_mod_cast card_formulaYVars_add_card_formulaZVars m Φ
  rw [imbalance, avgVars, minVars]
  push_cast
  rcases le_total (formulaYVars m Φ).card (formulaZVars m Φ).card with h | h
  · have hR : ((formulaYVars m Φ).card : ℝ) ≤ ((formulaZVars m Φ).card : ℝ) := by exact_mod_cast h
    rw [min_eq_left hR, abs_of_nonpos (by linarith)]
    linarith
  · have hR : ((formulaZVars m Φ).card : ℝ) ≤ ((formulaYVars m Φ).card : ℝ) := by exact_mod_cast h
    rw [min_eq_right hR, abs_of_nonneg (by linarith)]
    linarith

/-- A node `v` is **`k`-unbalanced** if `d(v) ≥ k` (Section 3.2). -/
@[expose] def IsUnbalanced {F : Type*} (m : ℕ) (k : ℝ) (Φ : Formula (arithSignature F) (2 * m)) :
    Prop :=
  k ≤ imbalance m Φ

/-- A simple path from a leaf of an arithmetic formula `Φ` to its root (Section 3.2). -/
inductive LeafPath {F : Type*} {n : ℕ} : Formula (arithSignature F) n → Type _
  /-- Path starting and ending at an input leaf. -/
  | leafInput (i : Fin n) : LeafPath (.input i)
  /-- Path starting and ending at a constant leaf. -/
  | leafConst (c : F) (args : Fin 0 → Formula (arithSignature F) n) :
      LeafPath (.gate (.const c) args)
  /-- Step from child `j` into a sum gate. -/
  | stepAdd (args : Fin 2 → Formula (arithSignature F) n) (j : Fin 2)
      (p : LeafPath (args j)) : LeafPath (.gate .add args)
  /-- Step from child `j` into a product gate. -/
  | stepMul (args : Fin 2 → Formula (arithSignature F) n) (j : Fin 2)
      (p : LeafPath (args j)) : LeafPath (.gate .mul args)

/-- A leaf-to-root path is **central** if for every parent `u` and child `u₁` on the path,
`b(u) ≤ 2 * b(u₁)` (equivalently `|X_u| ≤ 2 * |X_{u₁}|`). -/
@[expose] def LeafPath.IsCentral {F : Type*} {n : ℕ} :
    {Φ : Formula (arithSignature F) n} → LeafPath Φ → Prop
  | _, .leafInput _ => True
  | _, .leafConst _ _ => True
  | _, .stepAdd args j p =>
      (formulaVars (.gate .add args)).card ≤ 2 * (formulaVars (args j)).card ∧ p.IsCentral
  | _, .stepMul args j p =>
      (formulaVars (.gate .mul args)).card ≤ 2 * (formulaVars (args j)).card ∧ p.IsCentral

/-- A leaf-to-root path is **`k`-unbalanced** if it contains at least one `k`-unbalanced node. -/
@[expose] def LeafPath.HasUnbalanced {F : Type*} (m : ℕ) (k : ℝ) :
    {Φ : Formula (arithSignature F) (2 * m)} → LeafPath Φ → Prop
  | _, .leafInput i => IsUnbalanced m k (.input i : Formula (arithSignature F) (2 * m))
  | _, .leafConst c args => IsUnbalanced m k (.gate (.const c) args)
  | _, .stepAdd args _ p => IsUnbalanced m k (.gate .add args) ∨ p.HasUnbalanced m k
  | _, .stepMul args _ p => IsUnbalanced m k (.gate .mul args) ∨ p.HasUnbalanced m k

/-- A formula over `Fin (2 * m)` is **`k`-weak** if every central leaf-to-root path contains a
`k`-unbalanced node (Section 3.2). -/
@[expose] def FormulaIsWeak {F : Type*} (m : ℕ) (k : ℝ) (Φ : Formula (arithSignature F) (2 * m)) :
    Prop :=
  ∀ p : LeafPath Φ, p.IsCentral → p.HasUnbalanced m k

/-- Centrality of a path ending at a sum gate. -/
theorem LeafPath.isCentral_stepAdd_iff {F : Type*} {n : ℕ}
    (args : Fin 2 → Formula (arithSignature F) n) (j : Fin 2) (p : LeafPath (args j)) :
    (LeafPath.stepAdd args j p).IsCentral ↔
      (formulaVars (.gate .add args)).card ≤ 2 * (formulaVars (args j)).card ∧ p.IsCentral :=
  Iff.rfl

/-- Centrality of a path ending at a product gate. -/
theorem LeafPath.isCentral_stepMul_iff {F : Type*} {n : ℕ}
    (args : Fin 2 → Formula (arithSignature F) n) (j : Fin 2) (p : LeafPath (args j)) :
    (LeafPath.stepMul args j p).IsCentral ↔
      (formulaVars (.gate .mul args)).card ≤ 2 * (formulaVars (args j)).card ∧ p.IsCentral :=
  Iff.rfl

/-- `k`-unbalancedness of a path ending at a sum gate. -/
theorem LeafPath.hasUnbalanced_stepAdd_iff {F : Type*} {m : ℕ} {k : ℝ}
    (args : Fin 2 → Formula (arithSignature F) (2 * m)) (j : Fin 2) (p : LeafPath (args j)) :
    (LeafPath.stepAdd args j p).HasUnbalanced m k ↔
      IsUnbalanced m k (.gate .add args) ∨ p.HasUnbalanced m k :=
  Iff.rfl

/-- `k`-unbalancedness of a path ending at a product gate. -/
theorem LeafPath.hasUnbalanced_stepMul_iff {F : Type*} {m : ℕ} {k : ℝ}
    (args : Fin 2 → Formula (arithSignature F) (2 * m)) (j : Fin 2) (p : LeafPath (args j)) :
    (LeafPath.stepMul args j p).HasUnbalanced m k ↔
      IsUnbalanced m k (.gate .mul args) ∨ p.HasUnbalanced m k :=
  Iff.rfl

/-- A formula that is not `k`-weak admits a central path with no `k`-unbalanced node. -/
theorem exists_central_not_hasUnbalanced_of_not_weak {F : Type*} {m : ℕ} {k : ℝ}
    {Φ : Formula (arithSignature F) (2 * m)} (h : ¬ FormulaIsWeak m k Φ) :
    ∃ p : LeafPath Φ, p.IsCentral ∧ ¬ p.HasUnbalanced m k := by
  simpa [FormulaIsWeak] using h

end WeakFormulas

/-! ### Sections 3.3–3.4: Random partitions and high-rank families -/

section RandomPartitionDefs

/-- A partition `A` of `{x₁, ..., x_{2m}}` into `{y₁, ..., y_m} ⊔ {z₁, ..., z_m}` is a bijection
`Fin (2 * m) ≃ Fin m ⊕ Fin m` (Section 3.3). -/
abbrev VarPartition (m : ℕ) := Fin (2 * m) ≃ Fin m ⊕ Fin m

/-- Apply partition `A` to a polynomial `f` over `Fin (2 * m)`, yielding a polynomial `f_A` over
`Fin m ⊕ Fin m`. -/
@[expose] noncomputable def applyPartitionPoly {F : Type*} [CommSemiring F] {m : ℕ}
    (A : VarPartition m) (f : MvPolynomial (Fin (2 * m)) F) : MvPolynomial (Fin m ⊕ Fin m) F :=
  MvPolynomial.rename A f

/-- Applying a partition to an `aeval` polynomial composes `rename A` with the variable map. -/
theorem applyPartitionPoly_aeval {F G : Type*} [CommSemiring F] [CommSemiring G] [Algebra F G]
    {m : ℕ} {σ : Type*} (A : VarPartition m) (g : σ → MvPolynomial (Fin (2 * m)) G)
    (f : MvPolynomial σ F) :
    applyPartitionPoly A (MvPolynomial.aeval g f) =
      MvPolynomial.aeval (fun s => MvPolynomial.rename A (g s)) f := by
  let lhs : MvPolynomial σ F →ₐ[F] MvPolynomial (Fin m ⊕ Fin m) G :=
    ((MvPolynomial.rename (R := G) A).restrictScalars F).comp (MvPolynomial.aeval g)
  change lhs f = MvPolynomial.aeval (fun s => MvPolynomial.rename A (g s)) f
  have hEq : lhs = MvPolynomial.aeval (fun s => MvPolynomial.rename A (g s)) := by
    apply MvPolynomial.algHom_ext
    intro s
    simp [lhs]
  rw [hEq]

/-- Apply partition `A` to an arithmetic formula `Φ` over `Fin (2 * m)`, relabeling inputs into
`Fin (2 * m)` via `sumToFin2 m ∘ A` so `Y` occupies `< m` and `Z` occupies `≥ m`. -/
@[expose] def applyPartitionFormula {F : Type*} {m : ℕ} (A : VarPartition m)
    (Φ : Formula (arithSignature F) (2 * m)) : Formula (arithSignature F) (2 * m) :=
  Φ.rename (sumToFin2 m ∘ A)

/-- Applying a partition preserves `nodeCount`. -/
@[simp] theorem nodeCount_applyPartitionFormula {F : Type*} {m : ℕ} (A : VarPartition m)
    (Φ : Formula (arithSignature F) (2 * m)) :
    (applyPartitionFormula A Φ).nodeCount = Φ.nodeCount := by
  rw [applyPartitionFormula, nodeCount_rename]

/-- Applying a partition maps `formulaVars` by `Finset.image (sumToFin2 m ∘ A)`. -/
theorem formulaVars_applyPartitionFormula {F : Type*} {m : ℕ} (A : VarPartition m)
    (Φ : Formula (arithSignature F) (2 * m)) :
    formulaVars (applyPartitionFormula A Φ) = (formulaVars Φ).image (sumToFin2 m ∘ A) := by
  rw [applyPartitionFormula, formulaVars_rename]

/-- Applying a partition preserves `|formulaVars Φ|`. -/
theorem card_formulaVars_applyPartitionFormula {F : Type*} {m : ℕ} (A : VarPartition m)
    (Φ : Formula (arithSignature F) (2 * m)) :
    (formulaVars (applyPartitionFormula A Φ)).card = (formulaVars Φ).card := by
  rw [formulaVars_applyPartitionFormula,
    Finset.card_image_of_injective _ ((sumToFin2 m).injective.comp A.injective)]

/-- The polynomial computed by `applyPartitionFormula A Φ` agrees with `applyPartitionPoly A`
after identifying `Fin (2 * m)` with `Fin m ⊕ Fin m`. -/
theorem formulaPoly_applyPartitionFormula {F : Type*} [CommSemiring F] {m : ℕ}
    (A : VarPartition m) (Φ : Formula (arithSignature F) (2 * m)) :
    MvPolynomial.rename (sumToFin2 m).symm (formulaPoly (applyPartitionFormula A Φ)) =
      applyPartitionPoly A (formulaPoly Φ) := by
  rw [applyPartitionFormula, formulaPoly_rename, MvPolynomial.rename_rename]
  have hcomp : (sumToFin2 m).symm ∘ (sumToFin2 m ∘ A) = A := by
    funext x; simp
  rw [hcomp, applyPartitionPoly]

/-- Uniform probability of an event `E` on `VarPartition m`. -/
@[expose] noncomputable def probEvent (m : ℕ) (E : VarPartition m → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / (Fintype.card (VarPartition m) : ℝ)

/-- Explicit card-over-card formula for `probEvent` using any decidability instance. -/
theorem probEvent_eq_card_div (m : ℕ) (E : VarPartition m → Prop) [DecidablePred E] :
    probEvent m E = ((Finset.univ.filter E).card : ℝ) / (Fintype.card (VarPartition m) : ℝ) := by
  unfold probEvent
  congr 3
  ext A
  simp

/-- Uniform probability is nonnegative. -/
theorem probEvent_nonneg (m : ℕ) (E : VarPartition m → Prop) :
    0 ≤ probEvent m E :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Uniform probability is at most `1`. -/
theorem probEvent_le_one (m : ℕ) (E : VarPartition m → Prop) :
    probEvent m E ≤ 1 := by
  classical
  rw [probEvent_eq_card_div]
  have hpos : (0 : ℝ) < Fintype.card (VarPartition m) := by
    have : Nonempty (VarPartition m) := ⟨(sumToFin2 m).symm⟩
    exact_mod_cast Fintype.card_pos
  rw [div_le_one hpos]
  exact_mod_cast Finset.card_filter_le _ _

/-- Complement probability identity `Pr[¬ E] = 1 - Pr[E]`. -/
theorem probEvent_not (m : ℕ) (E : VarPartition m → Prop) :
    probEvent m (fun A => ¬ E A) = 1 - probEvent m E := by
  classical
  rw [probEvent_eq_card_div, probEvent_eq_card_div]
  have hpos : (Fintype.card (VarPartition m) : ℝ) ≠ 0 := by
    have : Nonempty (VarPartition m) := ⟨(sumToFin2 m).symm⟩
    exact_mod_cast (Fintype.card_pos (α := VarPartition m)).ne'
  have hcard : ((Finset.univ.filter E).card : ℝ) +
      ((Finset.univ.filter fun A => ¬ E A).card : ℝ) = (Fintype.card (VarPartition m) : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := Finset.univ) E
  field_simp [hpos]
  linarith

/-- Monotonicity of `probEvent`. -/
theorem probEvent_mono {m : ℕ} {E₁ E₂ : VarPartition m → Prop}
    (h : ∀ A, E₁ A → E₂ A) :
    probEvent m E₁ ≤ probEvent m E₂ := by
  classical
  rw [probEvent_eq_card_div, probEvent_eq_card_div]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ fun a _ => h a))
    (Nat.cast_nonneg _)

/-- Probability that `Rank(M_{f_A}) ≥ 2 ^ (m - m ^ (1/8) / 2)` for a random partition `A`
(Definition 3.5). -/
@[expose] noncomputable def probHighRank {F : Type*} [Field F] (m : ℕ)
    (f : MvPolynomial (Fin (2 * m)) F) : ℝ :=
  probEvent m fun A =>
    (2 : ℝ) ^ ((m : ℝ) - (m : ℝ) ^ ((1 : ℝ) / 8) / 2) ≤
      ((partialDerivMatrix (applyPartitionPoly A f)).rank : ℝ)

/-- Monotonicity bound for `probHighRank` into an arbitrary partition event `E`. -/
theorem probHighRank_le_probEvent {F : Type*} [Field F] {m : ℕ}
    {f : MvPolynomial (Fin (2 * m)) F} {E : VarPartition m → Prop}
    (h : ∀ A : VarPartition m,
      (2 : ℝ) ^ ((m : ℝ) - (m : ℝ) ^ ((1 : ℝ) / 8) / 2) ≤
        ((partialDerivMatrix (applyPartitionPoly A f)).rank : ℝ) → E A) :
    probHighRank m f ≤ probEvent m E :=
  probEvent_mono h

/-- If every partition achieves the high-rank threshold, then `probHighRank m f = 1`. -/
theorem probHighRank_eq_one_of_forall {F : Type*} [Field F] {m : ℕ}
    {f : MvPolynomial (Fin (2 * m)) F}
    (h : ∀ A : VarPartition m,
      (2 : ℝ) ^ ((m : ℝ) - (m : ℝ) ^ ((1 : ℝ) / 8) / 2) ≤
        ((partialDerivMatrix (applyPartitionPoly A f)).rank : ℝ)) :
    probHighRank m f = 1 := by
  classical
  rw [probHighRank, probEvent_eq_card_div]
  have hfilt : (Finset.univ.filter fun A : VarPartition m =>
      (2 : ℝ) ^ ((m : ℝ) - (m : ℝ) ^ ((1 : ℝ) / 8) / 2) ≤
        ((partialDerivMatrix (applyPartitionPoly A f)).rank : ℝ)) = Finset.univ := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact h A
  rw [hfilt, Finset.card_univ]
  have hpos : (Fintype.card (VarPartition m) : ℝ) ≠ 0 := by
    have : Nonempty (VarPartition m) := ⟨(sumToFin2 m).symm⟩
    exact_mod_cast (Fintype.card_pos (α := VarPartition m)).ne'
  exact div_self hpos

/-- **Definition 3.5 (High rank)**: a family of multilinear polynomials `f_m` on `n = 2m` variables
is of high rank over `F` if there exists `δ : ℕ → ℝ` tending to `0` such that for all sufficiently
large `m`, with probability at least `(2m)^(-δ(m) log(2m))` over a random partition `A`,
`Rank(M_{(f_m)_A}) ≥ 2^(m - m^(1/8)/2)`. -/
@[expose] def IsHighRankFamily {F : Type*} [Field F]
    (f : (m : ℕ) → MvPolynomial (Fin (2 * m)) F) : Prop :=
  (∀ m, IsMultilinearPoly (f m)) ∧
  ∃ δ : ℕ → ℝ, Filter.Tendsto δ Filter.atTop (nhds 0) ∧
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ((2 * m : ℕ) : ℝ) ^ (-(δ m) * Real.log (2 * m : ℕ)) ≤ probHighRank m (f m)

end RandomPartitionDefs

end Papers.toc_v002a006
