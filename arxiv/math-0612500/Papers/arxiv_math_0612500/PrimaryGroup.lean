module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junqin Li, Shouchuan Zhang, Hengtai Wang,
   and Min Wu, "Classification of Element Systems over Finite Commutative Groups",
   arXiv:math/0612500, https://arxiv.org/abs/math/0612500. Original paper copyright (c) 2006
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4
   (licensed under Apache-2.0); no endorsement by the original authors is implied.
   See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_math_0612500.Defs
public import Papers.arxiv_math_0612500.Preliminaries

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Algebra.Module.ZMod.MulAut

/-!
# Element Systems over Primary Commutative Groups

This module formalizes Section 4 (*Primary Commutative Groups*) of Junqin Li, Shouchuan Zhang,
Hengtai Wang, and Min Wu, *Classification of Element Systems over Finite Commutative Groups*
(`arXiv:math/0612500v3`, `main.tex`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_math_0612500`:

- **Primary commutative group characterization**:
  `CommGroup.exists_mulEquiv_pi_zmod_prime`,
  `CommGroup.forall_pow_eq_one_and_card_of_mulEquiv_pi_zmod`,
  `CommGroup.nonempty_mulEquiv_pi_zmod_iff`.
- **Automorphism group of a primary commutative group (Lemma 4.1)**:
  `CommGroup.mulAutEquivGL`, `CommGroup.mulAutEquivGL_apply`,
  `CommGroup.mulAutEquivGL_mulVec`, `CommGroup.mulAutEquivGL_symm_apply_vec`,
  `CommGroup.nonempty_mulAutEquivGL_of_mulEquiv`,
  `CommGroup.nonempty_mulAutEquivGL_of_primary`,
  `Matrix.card_GL_zmod_prime_of_pos`, `Matrix.card_GL_zmod_prime`,
  `CommGroup.card_mulAut_of_mulEquiv`, `CommGroup.card_mulAut_of_primary`,
  `CommGroup.card_mulAut_primary`.
- **Fixed-point ranks and cycle-type counts (Eqs. (4.1)–(4.5))**:
  `CommGroup.card_fixedElem_mulAutEquivGL_symm_pow`,
  `Matrix.rank_inv_transpose_pow_sub_one`,
  `CommGroup.card_fixedBy_esc_mulAutEquivGL_symm`.
- **Counting formula for primary commutative groups (Theorem 4.2)**:
  `CommGroup.escCount_primary_rat_of_mulEquiv`, `CommGroup.escCount_primary_rat`,
  `CommGroup.escCount_multiplicative_fin_two_zmod_two_zmod_five_one`.

## Source correspondence

- `main.tex`, Section 4 (*Primary Commutative Groups*):
  - Characterization of primary commutative groups:
    `CommGroup.exists_mulEquiv_pi_zmod_prime`, `CommGroup.nonempty_mulEquiv_pi_zmod_iff`.
  - Lemma 4.1:
    `CommGroup.mulAutEquivGL`, `CommGroup.nonempty_mulAutEquivGL_of_mulEquiv`,
    `CommGroup.nonempty_mulAutEquivGL_of_primary`, `CommGroup.card_mulAut_of_mulEquiv`,
    `CommGroup.card_mulAut_primary`.
  - Eqs. (4.1)–(4.5):
    `CommGroup.card_fixedElem_mulAutEquivGL_symm_pow`,
    `Matrix.rank_inv_transpose_pow_sub_one`,
    `CommGroup.card_fixedBy_esc_mulAutEquivGL_symm`.
  - Theorem 4.2:
    `CommGroup.escCount_primary_rat_of_mulEquiv`, `CommGroup.escCount_primary_rat`.
-/

public section

open scoped Finset Matrix MatrixGroups Nat

namespace Papers.arxiv_math_0612500

namespace CommGroup

/-! ### Characterization of primary commutative groups -/

/-- A finite commutative group of prime exponent `p` and order `p ^ s` is isomorphic to
`Multiplicative (Fin s → ZMod p)`. -/
theorem exists_mulEquiv_pi_zmod_prime {G : Type*} [CommGroup G] [Fintype G] {p s : ℕ}
    (hp : p.Prime) (hexp : ∀ g : G, g ^ p = 1) (hcard : Fintype.card G = p ^ s) :
    Nonempty (G ≃* Multiplicative (Fin s → ZMod p)) := by
  have instPrime : Fact p.Prime := ⟨hp⟩
  have instMod : Module (ZMod p) (Additive G) := AddCommGroup.zmodModule fun x ↦ by
    rw [← ofMul_toMul x, ← ofMul_pow, hexp, ofMul_one]
  have hpow : p ^ s = p ^ Module.finrank (ZMod p) (Additive G) := by
    rw [← hcard, ← Fintype.card_congr Additive.toMul,
      Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  have hfin : Module.finrank (ZMod p) (Additive G) = s :=
    (Nat.pow_right_injective hp.two_le hpow).symm
  let b := Module.finBasisOfFinrankEq (ZMod p) (Additive G) hfin
  exact ⟨AddEquiv.toMultiplicativeRight b.equivFun.toAddEquiv⟩

/-- Any group isomorphic to `Multiplicative (Fin s → ZMod p)` for `p` prime has exponent dividing
`p` and cardinality `p ^ s`. -/
theorem forall_pow_eq_one_and_card_of_mulEquiv_pi_zmod {G : Type*} [CommGroup G] [Fintype G]
    {p s : ℕ} (hp : p.Prime) (e : G ≃* Multiplicative (Fin s → ZMod p)) :
    (∀ g : G, g ^ p = 1) ∧ Fintype.card G = p ^ s := by
  have instNeZero : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨fun g ↦ e.injective ?_, ?_⟩
  · rw [map_pow, map_one]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one]
    ext i
    rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]
  · rw [Fintype.card_congr e.toEquiv, Fintype.card_multiplicative, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]

/-- For a prime `p`, a finite commutative group `G` is isomorphic to
`Multiplicative (Fin s → ZMod p)` if and only if every element satisfies `g ^ p = 1` and
`Fintype.card G = p ^ s`. -/
theorem nonempty_mulEquiv_pi_zmod_iff {G : Type*} [CommGroup G] [Fintype G] {p s : ℕ}
    (hp : p.Prime) :
    Nonempty (G ≃* Multiplicative (Fin s → ZMod p)) ↔
      (∀ g : G, g ^ p = 1) ∧ Fintype.card G = p ^ s :=
  ⟨fun ⟨e⟩ ↦ forall_pow_eq_one_and_card_of_mulEquiv_pi_zmod hp e,
    fun ⟨hexp, hcard⟩ ↦ exists_mulEquiv_pi_zmod_prime hp hexp hcard⟩

/-! ### Automorphism group of `Multiplicative (Fin s → ZMod p)` -/

private lemma nsmul_additive_multiplicative_eq_zero (p s : ℕ)
    (x : Additive (Multiplicative (Fin s → ZMod p))) : p • x = 0 := by
  apply Additive.toMul.injective
  rw [toMul_nsmul, toMul_zero]
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one]
  ext i
  rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]

private def mulAutEquivGLAux (p s : ℕ)
    [Module (ZMod p) (Additive (Multiplicative (Fin s → ZMod p)))] :
    MulAut (Multiplicative (Fin s → ZMod p)) ≃* Matrix.GeneralLinearGroup (Fin s) (ZMod p) :=
  let e₀ : Additive (Multiplicative (Fin s → ZMod p)) ≃ₗ[ZMod p] (Fin s → ZMod p) :=
    { AddEquiv.additiveMultiplicative (Fin s → ZMod p) with
      map_smul' := ZMod.map_smul (AddEquiv.additiveMultiplicative (Fin s → ZMod p)) }
  (TauCeti.mulAutEquivZModLinearEquiv p (Multiplicative (Fin s → ZMod p))).trans
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod p) _).symm.trans
      ((LinearMap.GeneralLinearGroup.congrLinearEquiv e₀).trans
        Matrix.GeneralLinearGroup.toLin.symm))

private theorem mulAutEquivGLAux_symm_apply_vec (p s : ℕ)
    [Module (ZMod p) (Additive (Multiplicative (Fin s → ZMod p)))]
    (A : Matrix.GeneralLinearGroup (Fin s) (ZMod p)) (v : Fin s → ZMod p) :
    (mulAutEquivGLAux p s).symm A (Multiplicative.ofAdd v) =
      Multiplicative.ofAdd ((A : Matrix (Fin s) (Fin s) (ZMod p)) *ᵥ v) := by
  dsimp only [mulAutEquivGLAux]
  rw [MulEquiv.symm_trans_apply, MulEquiv.symm_trans_apply, MulEquiv.symm_trans_apply,
    MulEquiv.symm_symm, MulEquiv.symm_symm, TauCeti.mulAutEquivZModLinearEquiv_symm_apply]
  simp only [LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv,
    LinearMap.GeneralLinearGroup.congrLinearEquiv_symm,
    LinearMap.GeneralLinearGroup.congrLinearEquiv_apply,
    LinearEquiv.symm_symm]
  rfl

/-- Explicit group isomorphism between `MulAut (Multiplicative (Fin s → ZMod p))` and
`Matrix.GeneralLinearGroup (Fin s) (ZMod p)`. -/
def mulAutEquivGL (p s : ℕ) :
    MulAut (Multiplicative (Fin s → ZMod p)) ≃* Matrix.GeneralLinearGroup (Fin s) (ZMod p) :=
  @mulAutEquivGLAux p s (AddCommGroup.zmodModule (nsmul_additive_multiplicative_eq_zero p s))

/-- Action of `(CommGroup.mulAutEquivGL p s).symm A` on `Multiplicative.ofAdd v` as matrix-vector
multiplication. -/
@[simp]
theorem mulAutEquivGL_symm_apply_vec (p s : ℕ) (A : Matrix.GeneralLinearGroup (Fin s) (ZMod p))
    (v : Fin s → ZMod p) :
    (mulAutEquivGL p s).symm A (Multiplicative.ofAdd v) =
      Multiplicative.ofAdd ((A : Matrix (Fin s) (Fin s) (ZMod p)) *ᵥ v) :=
  @mulAutEquivGLAux_symm_apply_vec p s
    (AddCommGroup.zmodModule (nsmul_additive_multiplicative_eq_zero p s)) A v

/-- Matrix-vector evaluation of `CommGroup.mulAutEquivGL p s f`. -/
@[simp]
theorem mulAutEquivGL_mulVec (p s : ℕ) (f : MulAut (Multiplicative (Fin s → ZMod p)))
    (v : Fin s → ZMod p) :
    (mulAutEquivGL p s f : Matrix (Fin s) (Fin s) (ZMod p)) *ᵥ v =
      (f (Multiplicative.ofAdd v)).toAdd := by
  have h := mulAutEquivGL_symm_apply_vec p s (mulAutEquivGL p s f) v
  rw [MulEquiv.symm_apply_apply] at h
  exact congrArg Multiplicative.toAdd h.symm

/-- Entrywise formula for `CommGroup.mulAutEquivGL p s f`. -/
@[simp]
theorem mulAutEquivGL_apply (p s : ℕ) (f : MulAut (Multiplicative (Fin s → ZMod p)))
    (i j : Fin s) :
    mulAutEquivGL p s f i j = (f (Multiplicative.ofAdd (Pi.single j 1))).toAdd i := by
  have h := congrFun (mulAutEquivGL_mulVec p s f (Pi.single j 1)) i
  simpa [Matrix.mulVec_single, mul_one] using h

/-- For a group `G` equipped with an isomorphism `G ≃* Multiplicative (Fin s → ZMod p)`, its
automorphism group is isomorphic to `Matrix.GeneralLinearGroup (Fin s) (ZMod p)`. -/
theorem nonempty_mulAutEquivGL_of_mulEquiv {G : Type*} [Group G] {p s : ℕ}
    (hG : Nonempty (G ≃* Multiplicative (Fin s → ZMod p))) :
    Nonempty (MulAut G ≃* Matrix.GeneralLinearGroup (Fin s) (ZMod p)) := by
  obtain ⟨e⟩ := hG
  exact ⟨(MulAut.congr e).trans (mulAutEquivGL p s)⟩

/-- For a prime `p`, a finite commutative group `G` satisfying `∀ g : G, g ^ p = 1` and
`Fintype.card G = p ^ s` has automorphism group isomorphic to
`Matrix.GeneralLinearGroup (Fin s) (ZMod p)`. -/
theorem nonempty_mulAutEquivGL_of_primary {G : Type*} [CommGroup G] [Fintype G] {p s : ℕ}
    (hp : p.Prime) (hexp : ∀ g : G, g ^ p = 1) (hcard : Fintype.card G = p ^ s) :
    Nonempty (MulAut G ≃* Matrix.GeneralLinearGroup (Fin s) (ZMod p)) :=
  nonempty_mulAutEquivGL_of_mulEquiv (exists_mulEquiv_pi_zmod_prime hp hexp hcard)

end CommGroup

namespace Matrix

private lemma prod_prime_pow_sub_eq (p s : ℕ) :
    ∏ k ∈ Finset.range s, (p ^ s - p ^ k) =
      p ^ (s * (s - 1) / 2) * ∏ i ∈ Finset.Icc 1 s, (p ^ i - 1) := by
  have hfac : ∀ k ∈ Finset.range s, p ^ s - p ^ k = p ^ k * (p ^ (s - k) - 1) := by
    intro k hk
    have hks : k ≤ s := (Finset.mem_range.mp hk).le
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le hks]
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.sum_range_id]
  congr 1
  refine Finset.prod_bij (fun k _ ↦ s - k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_range] at hk₁ hk₂
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    refine ⟨s - i, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k _
    rfl

/-- Order of `Matrix.GeneralLinearGroup (Fin s) (ZMod p)` for prime `p` and `1 ≤ s`. -/
theorem card_GL_zmod_prime_of_pos {p s : ℕ} (hp : p.Prime) (hs : 1 ≤ s) :
    Nat.card (Matrix.GeneralLinearGroup (Fin s) (ZMod p)) =
      p ^ (s * (s - 1) / 2) * ∏ i ∈ Finset.Icc 1 s, (p ^ i - 1) := by
  have instPrime : Fact p.Prime := ⟨hp⟩
  have instNeZero : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rw [Matrix.card_GL_field, ZMod.card, Fin.prod_univ_eq_prod_range (fun k ↦ p ^ (m + 1) - p ^ k)]
  exact prod_prime_pow_sub_eq p (m + 1)

/-- Order of `Matrix.GeneralLinearGroup (Fin s) (ZMod p)` for prime `p`. -/
theorem card_GL_zmod_prime {p s : ℕ} (hp : p.Prime) :
    Nat.card (Matrix.GeneralLinearGroup (Fin s) (ZMod p)) =
      p ^ (s * (s - 1) / 2) * ∏ i ∈ Finset.Icc 1 s, (p ^ i - 1) := by
  have instPrime : Fact p.Prime := ⟨hp⟩
  have instNeZero : NeZero p := ⟨hp.ne_zero⟩
  rw [Matrix.card_GL_field, ZMod.card, Fin.prod_univ_eq_prod_range (fun k ↦ p ^ s - p ^ k)]
  exact prod_prime_pow_sub_eq p s

end Matrix

namespace CommGroup

/-- Order of the automorphism group of a group isomorphic to
`Multiplicative (Fin s → ZMod p)` for prime `p`. -/
theorem card_mulAut_of_mulEquiv {G : Type*} [Group G] {p s : ℕ} (hp : p.Prime)
    (hG : Nonempty (G ≃* Multiplicative (Fin s → ZMod p))) :
    Nat.card (MulAut G) = p ^ (s * (s - 1) / 2) * ∏ i ∈ Finset.Icc 1 s, (p ^ i - 1) := by
  obtain ⟨e⟩ := nonempty_mulAutEquivGL_of_mulEquiv hG
  rw [Nat.card_congr e.toEquiv]
  exact Matrix.card_GL_zmod_prime hp

/-- Order of the automorphism group of a primary commutative group of order `p ^ s`. -/
theorem card_mulAut_of_primary {G : Type*} [CommGroup G] [Fintype G] {p s : ℕ}
    (hp : p.Prime) (hexp : ∀ g : G, g ^ p = 1) (hcard : Fintype.card G = p ^ s) :
    Nat.card (MulAut G) = p ^ (s * (s - 1) / 2) * ∏ i ∈ Finset.Icc 1 s, (p ^ i - 1) :=
  card_mulAut_of_mulEquiv hp (exists_mulEquiv_pi_zmod_prime hp hexp hcard)

/-- Order of the automorphism group of a primary commutative group of order `p ^ s` (`1 ≤ s`). -/
theorem card_mulAut_primary {G : Type*} [CommGroup G] [Fintype G] {p s : ℕ}
    (hp : p.Prime) (hs : 1 ≤ s) (hexp : ∀ g : G, g ^ p = 1) (hcard : Fintype.card G = p ^ s) :
    Nat.card (MulAut G) = p ^ (s * (s - 1) / 2) * ∏ i ∈ Finset.Icc 1 s, (p ^ i - 1) := by
  obtain ⟨e⟩ := nonempty_mulAutEquivGL_of_primary hp hexp hcard
  rw [Nat.card_congr e.toEquiv]
  exact Matrix.card_GL_zmod_prime_of_pos hp hs

/-! ### Fixed-point computations and rank identities -/

/-- Number of elements of `Multiplicative (Fin s → ZMod p)` fixed by
`((mulAutEquivGL p s).symm A) ^ r`. -/
theorem card_fixedElem_mulAutEquivGL_symm_pow {p s : ℕ} (hp : p.Prime)
    (A : Matrix.GeneralLinearGroup (Fin s) (ZMod p)) (r : ℕ) :
    Nat.card {g : Multiplicative (Fin s → ZMod p) //
        (((mulAutEquivGL p s).symm A) ^ r) g = g} =
      p ^ (s - Matrix.rank ((A : Matrix (Fin s) (Fin s) (ZMod p)) ^ r - 1)) := by
  have instPrime : Fact p.Prime := ⟨hp⟩
  have instNeZero : NeZero p := ⟨hp.ne_zero⟩
  let M : Matrix (Fin s) (Fin s) (ZMod p) := (A : Matrix (Fin s) (Fin s) (ZMod p)) ^ r - 1
  let e : {g : Multiplicative (Fin s → ZMod p) //
      (((mulAutEquivGL p s).symm A) ^ r) g = g} ≃ LinearMap.ker M.mulVecLin :=
    { toFun := fun ⟨g, hg⟩ ↦ ⟨g.toAdd, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        have hg' : ((mulAutEquivGL p s).symm (A ^ r)) (Multiplicative.ofAdd g.toAdd) =
            Multiplicative.ofAdd g.toAdd := by
          simpa only [map_pow, ofAdd_toAdd] using hg
        rw [mulAutEquivGL_symm_apply_vec] at hg'
        have hvec := congrArg Multiplicative.toAdd hg'
        simp only [toAdd_ofAdd, Units.val_pow_eq_pow_val] at hvec
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
        exact hvec⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨Multiplicative.ofAdd v, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
          sub_eq_zero] at hv
        rw [← map_pow, mulAutEquivGL_symm_apply_vec, Units.val_pow_eq_pow_val, hv]⟩
      left_inv := fun ⟨g, _⟩ ↦ by simp
      right_inv := fun ⟨v, _⟩ ↦ by simp }
  rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  congr 1
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  have hrange : Module.finrank (ZMod p) (LinearMap.range M.mulVecLin) =
      Matrix.rank ((A : Matrix (Fin s) (Fin s) (ZMod p)) ^ r - 1) := rfl
  omega

end CommGroup

namespace Matrix

/-- Equality of ranks `rank ((A ^ r)⁻¹ᵀ - 1) = rank (A ^ r - 1)` for `A : GL (Fin s) F`. -/
theorem rank_inv_transpose_pow_sub_one {F : Type*} [Field F] {s : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin s) F) (r : ℕ) :
    Matrix.rank (Matrix.transpose ((((A ^ r)⁻¹ : Matrix.GeneralLinearGroup (Fin s) F) :
        Matrix (Fin s) (Fin s) F)) - 1) =
      Matrix.rank ((A : Matrix (Fin s) (Fin s) F) ^ r - 1) := by
  let U : Matrix (Fin s) (Fin s) F :=
    Matrix.transpose ((((A ^ r)⁻¹ : Matrix.GeneralLinearGroup (Fin s) F) :
      Matrix (Fin s) (Fin s) F))
  have hUdet : IsUnit U.det := by
    rw [Matrix.det_transpose]
    exact Matrix.isUnits_det_units (A ^ r)⁻¹
  have hmul : U * Matrix.transpose ((A : Matrix (Fin s) (Fin s) F) ^ r) = 1 := by
    rw [← Matrix.transpose_mul, ← Units.val_pow_eq_pow_val, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Matrix.transpose_one]
  have hfact : U - 1 = U * (1 - Matrix.transpose ((A : Matrix (Fin s) (Fin s) F) ^ r)) := by
    rw [Matrix.mul_sub, Matrix.mul_one, hmul]
  rw [hfact, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hUdet]
  conv_lhs => rw [← Matrix.transpose_one, ← Matrix.transpose_sub, Matrix.rank_transpose]
  have hneg : 1 - (A : Matrix (Fin s) (Fin s) F) ^ r =
      (-1 : F) • ((A : Matrix (Fin s) (Fin s) F) ^ r - 1) := by
    ext i j
    simp [sub_eq_add_neg, add_comm]
  rw [hneg, Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (by norm_num))]

end Matrix

namespace CommGroup

/-- Cycle-type product formula for the fixed-point count of `((mulAutEquivGL p s).symm A, σ)` on
`Group.ESC (Multiplicative (Fin s → ZMod p)) F (Fin n)`. -/
theorem card_fixedBy_esc_mulAutEquivGL_symm {F : Type*} [Field F] {p s n : ℕ}
    (hp : p.Prime) [NeZero p]
    (hF : ∃ ω : F, IsPrimitiveRoot ω (Fintype.card (Multiplicative (Fin s → ZMod p))))
    (A : Matrix.GeneralLinearGroup (Fin s) (ZMod p)) (σ : Equiv.Perm (Fin n)) :
    Nat.card (MulAction.fixedBy (Group.ESC (Multiplicative (Fin s → ZMod p)) F (Fin n))
        ((mulAutEquivGL p s).symm A, σ)) =
      ∏ r ∈ Finset.Icc 1 n,
        p ^ (2 * (s - Matrix.rank ((A : Matrix (Fin s) (Fin s) (ZMod p)) ^ r - 1)) *
          σ.fullCycleType.count r) := by
  rw [card_fixedBy_esc_eq_prod_fullCycleType_of_exists_isPrimitiveRoot hF]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [card_fixedElem_mulAutEquivGL_symm_pow hp A r, ← pow_mul]
  congr 1
  ring

/-! ### Theorem 4.2: Counting formula over primary commutative groups -/

/-- Rational counting formula for isomorphism classes of `n`-element systems with characters over
a group `G` isomorphic to `Multiplicative (Fin s → ZMod p)` for a prime `p`. -/
theorem escCount_primary_rat_of_mulEquiv {G F : Type*} [CommGroup G] [Fintype G] [Field F]
    (hF : ∃ ω : F, IsPrimitiveRoot ω (Fintype.card G))
    {p s n : ℕ} (hp : p.Prime) [NeZero p]
    (hG : Nonempty (G ≃* Multiplicative (Fin s → ZMod p))) (hn : 1 ≤ n) :
    (escCount G F n : ℚ) =
      (1 / ((p : ℚ) ^ (s * (s - 1) / 2) * ∏ i ∈ Finset.Icc 1 s, ((p : ℚ) ^ i - 1))) *
        ∑ A : Matrix.GeneralLinearGroup (Fin s) (ZMod p),
          ∑ lam : Equiv.Perm.CyclePartition n,
            ∏ i ∈ Finset.Icc 1 n,
              (p : ℚ) ^ (2 * (s - Matrix.rank ((A : Matrix (Fin s) (Fin s) (ZMod p)) ^ i - 1)) *
                lam i) / (((lam i)! : ℚ) * (i : ℚ) ^ (lam i)) := by
  have instPrime : Fact p.Prime := ⟨hp⟩
  obtain ⟨e⟩ := hG
  have hF' : ∃ ω : F, IsPrimitiveRoot ω (Fintype.card (Multiplicative (Fin s → ZMod p))) := by
    rwa [← Fintype.card_congr e.toEquiv]
  rw [escCount_congr F n e, escCount_rat_eq_burnside_double_sum]
  have hAutCard :
      (Nat.card (MulAut (Multiplicative (Fin s → ZMod p))) : ℚ) =
        (p : ℚ) ^ (s * (s - 1) / 2) * ∏ i ∈ Finset.Icc 1 s, ((p : ℚ) ^ i - 1) := by
    rw [Nat.card_congr (mulAutEquivGL p s).toEquiv, Matrix.card_GL_zmod_prime hp]
    push_cast
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_sub (Nat.one_le_pow i p hp.pos)]
    push_cast
    rfl
  have hfac : (n ! : ℚ) = (n : ℚ) * ((n - 1)! : ℚ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : n ≠ 0)).symm
  have hfac_ne : (n ! : ℚ) ≠ 0 :=
    hfac ▸ mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1)))
  have hAut_pos : (0 : ℚ) < (p : ℚ) ^ (s * (s - 1) / 2) *
      ∏ i ∈ Finset.Icc 1 s, ((p : ℚ) ^ i - 1) := by
    refine mul_pos (pow_pos (by exact_mod_cast hp.pos) _) (Finset.prod_pos fun i hi ↦ ?_)
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hp1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
    exact sub_pos.mpr (one_lt_pow₀ hp1 (by omega))
  rw [Nat.cast_mul, hAutCard, finsum_eq_sum_of_fintype]
  have hsum_phi :
      ∑ f : MulAut (Multiplicative (Fin s → ZMod p)), ∑ σ : Equiv.Perm (Fin n),
        (Nat.card (MulAction.fixedBy (Group.ESC (Multiplicative (Fin s → ZMod p)) F (Fin n))
          (f, σ)) : ℚ) =
        ∑ A : Matrix.GeneralLinearGroup (Fin s) (ZMod p), ∑ σ : Equiv.Perm (Fin n),
          (Nat.card (MulAction.fixedBy (Group.ESC (Multiplicative (Fin s → ZMod p)) F (Fin n))
            ((mulAutEquivGL p s).symm A, σ)) : ℚ) :=
    Fintype.sum_equiv (mulAutEquivGL p s) _ _ fun f ↦ by
      simp only [MulEquiv.coe_toEquiv, MulEquiv.symm_apply_apply]
  rw [hsum_phi]
  have hinner : ∀ A : Matrix.GeneralLinearGroup (Fin s) (ZMod p),
      ∑ σ : Equiv.Perm (Fin n),
        (Nat.card (MulAction.fixedBy (Group.ESC (Multiplicative (Fin s → ZMod p)) F (Fin n))
          ((mulAutEquivGL p s).symm A, σ)) : ℚ) =
      (n ! : ℚ) * ∑ lam : Equiv.Perm.CyclePartition n,
        ∏ i ∈ Finset.Icc 1 n,
          (p : ℚ) ^ (2 * (s - Matrix.rank ((A : Matrix (Fin s) (Fin s) (ZMod p)) ^ i - 1)) *
            lam i) / (((lam i)! : ℚ) * (i : ℚ) ^ (lam i)) := by
    intro A
    let g : Equiv.Perm.CyclePartition n → ℚ := fun lam ↦
      ∏ i ∈ Finset.Icc 1 n,
        (p : ℚ) ^ (2 * (s - Matrix.rank ((A : Matrix (Fin s) (Fin s) (ZMod p)) ^ i - 1)) *
          lam i)
    have hterm : ∀ σ : Equiv.Perm (Fin n),
        (Nat.card (MulAction.fixedBy (Group.ESC (Multiplicative (Fin s → ZMod p)) F (Fin n))
          ((mulAutEquivGL p s).symm A, σ)) : ℚ) = g (Equiv.Perm.cyclePartition σ) := by
      intro σ
      rw [card_fixedBy_esc_mulAutEquivGL_symm hp hF' A σ]
      push_cast
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Equiv.Perm.cyclePartition_apply]
    simp_rw [hterm]
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Equiv.Perm (Fin n)))
      Equiv.Perm.cyclePartition (fun σ ↦ g (Equiv.Perm.cyclePartition σ))]
    have hfib : ∀ lam : Equiv.Perm.CyclePartition n,
        ∑ _σ ∈ Finset.univ.filter
            (fun σ : Equiv.Perm (Fin n) ↦ Equiv.Perm.cyclePartition σ = lam),
          g lam =
        (n ! : ℚ) * (g lam / (Equiv.Perm.cycleTypeDenom n lam : ℚ)) := by
      intro lam
      rw [Finset.sum_const, nsmul_eq_mul, Equiv.Perm.card_filter_cyclePartition n lam]
      ring
    have hsum_fib :
        ∑ lam : Equiv.Perm.CyclePartition n,
          ∑ σ ∈ Finset.univ.filter
              (fun σ : Equiv.Perm (Fin n) ↦ Equiv.Perm.cyclePartition σ = lam),
            g (Equiv.Perm.cyclePartition σ) =
        ∑ lam : Equiv.Perm.CyclePartition n,
          (n ! : ℚ) * (g lam / (Equiv.Perm.cycleTypeDenom n lam : ℚ)) := by
      refine Finset.sum_congr rfl fun lam _ ↦ ?_
      have hconst :
          ∑ σ ∈ Finset.univ.filter
              (fun σ : Equiv.Perm (Fin n) ↦ Equiv.Perm.cyclePartition σ = lam),
            g (Equiv.Perm.cyclePartition σ) =
          ∑ _σ ∈ Finset.univ.filter
              (fun σ : Equiv.Perm (Fin n) ↦ Equiv.Perm.cyclePartition σ = lam),
            g lam :=
        Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
      rw [hconst, hfib lam]
    rw [hsum_fib, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [Equiv.Perm.cycleTypeDenom_def]
    push_cast
    rw [← Finset.prod_div_distrib]
  simp_rw [hinner, ← Finset.mul_sum]
  field_simp [hAut_pos.ne', hfac_ne]

/-- Rational counting formula for isomorphism classes of `n`-element systems with characters over
a primary commutative group `G` of exponent dividing prime `p` and order `p ^ s`. -/
theorem escCount_primary_rat {G F : Type*} [CommGroup G] [Fintype G] [Field F]
    (hF : ∃ ω : F, IsPrimitiveRoot ω (Fintype.card G))
    {p s n : ℕ} (hp : p.Prime) [NeZero p] (hexp : ∀ g : G, g ^ p = 1)
    (hcard : Fintype.card G = p ^ s) (hn : 1 ≤ n) :
    (escCount G F n : ℚ) =
      (1 / ((p : ℚ) ^ (s * (s - 1) / 2) * ∏ i ∈ Finset.Icc 1 s, ((p : ℚ) ^ i - 1))) *
        ∑ A : Matrix.GeneralLinearGroup (Fin s) (ZMod p),
          ∑ lam : Equiv.Perm.CyclePartition n,
            ∏ i ∈ Finset.Icc 1 n,
              (p : ℚ) ^ (2 * (s - Matrix.rank ((A : Matrix (Fin s) (Fin s) (ZMod p)) ^ i - 1)) *
                lam i) / (((lam i)! : ℚ) * (i : ℚ) ^ (lam i)) :=
  escCount_primary_rat_of_mulEquiv hF hp (exists_mulEquiv_pi_zmod_prime hp hexp hcard) hn

/-! ### Concrete verification on `Multiplicative (Fin 2 → ZMod 2)` -/

private lemma rank_fin_two_eq_zero {R : Type*} [Field R] {M : Matrix (Fin 2) (Fin 2) R}
    (h : M = 0) : M.rank = 0 := by
  rw [h, Matrix.rank_zero]

private lemma rank_fin_two_eq_two {R : Type*} [Field R] {M : Matrix (Fin 2) (Fin 2) R}
    (h : M.det ≠ 0) : M.rank = 2 := by
  simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero h

private lemma rank_fin_two_eq_one {R : Type*} [Field R] {M : Matrix (Fin 2) (Fin 2) R}
    (hne : M ≠ 0) (hdet : M.det = 0) : M.rank = 1 := by
  have hle : M.rank ≤ 2 := M.rank_le_width
  have hne2 : M.rank ≠ 2 := by
    intro h2
    obtain ⟨v, hvnz, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hker : 1 ≤ Module.finrank R (LinearMap.ker M.mulVecLin) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, by simpa [LinearMap.mem_ker] using hv⟩,
        by simpa using hvnz⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
    have hrank : Module.finrank R (LinearMap.range M.mulVecLin) = M.rank := rfl
    omega
  have hne0 : M.rank ≠ 0 := by
    intro h0
    have hran : LinearMap.range M.mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp
        (show Module.finrank R (LinearMap.range M.mulVecLin) = 0 from h0)
    apply hne
    ext i j
    have hj : M.mulVecLin (Pi.single j 1) ∈ (⊥ : Submodule R (Fin 2 → R)) :=
      hran ▸ LinearMap.mem_range_self _ _
    rw [Submodule.mem_bot, Matrix.mulVecLin_apply, Matrix.mulVec_single,
      MulOpposite.op_one, one_smul] at hj
    exact congrFun hj i
  omega

/-- Primality of `5` scoped for the finite-field witness `ZMod 5`. -/
scoped instance instFactPrimeFivePrimary : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Concrete verification: for `G = Multiplicative (Fin 2 → ZMod 2)`, `F = ZMod 5`, and `n = 1`,
`CommGroup.escCount G F 1 = 5`. -/
theorem escCount_multiplicative_fin_two_zmod_two_zmod_five_one :
    escCount (Multiplicative (Fin 2 → ZMod 2)) (ZMod 5) 1 = 5 := by
  have hF : ∃ ω : ZMod 5, IsPrimitiveRoot ω (Fintype.card (Multiplicative (Fin 2 → ZMod 2))) := by
    refine ⟨2, ?_⟩
    rw [Fintype.card_multiplicative, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      IsPrimitiveRoot.iff_def]
    refine ⟨by decide, fun l hl ↦ ?_⟩
    have hmod : (2 : ZMod 5) ^ (l % 4) = 1 := by
      nth_rw 1 [← Nat.div_add_mod l 4] at hl
      rwa [pow_add, pow_mul, show (2 : ZMod 5) ^ 4 = 1 from by decide, one_pow, one_mul] at hl
    rcases h : l % 4 with _ | _ | _ | _ | k
    · exact Nat.dvd_of_mod_eq_zero h
    · rw [h] at hmod; exact absurd hmod (by decide)
    · rw [h] at hmod; exact absurd hmod (by decide)
    · rw [h] at hmod; exact absurd hmod (by decide)
    · omega
  have hexp : ∀ g : Multiplicative (Fin 2 → ZMod 2), g ^ 2 = 1 := by decide
  have hcard : Fintype.card (Multiplicative (Fin 2 → ZMod 2)) = 2 ^ 2 := by decide
  have hrat := escCount_primary_rat hF Nat.prime_two hexp hcard le_rfl
  let lam0 : Equiv.Perm.CyclePartition 1 := Equiv.Perm.cyclePartition (1 : Equiv.Perm (Fin 1))
  have hlam_eq : ∀ lam : Equiv.Perm.CyclePartition 1, lam = lam0 := fun lam ↦ by
    apply Equiv.Perm.CyclePartition.ext_on_Icc
    intro i hi
    have hi1 : i = 1 := by
      rw [Finset.mem_Icc] at hi
      omega
    subst hi1
    have h1 := lam.sum_mul_apply_eq
    have h2 := lam0.sum_mul_apply_eq
    rw [Finset.Icc_self, Finset.sum_singleton, one_mul] at h1 h2
    omega
  have hlam0_1 : lam0 1 = 1 := by
    have h2 := lam0.sum_mul_apply_eq
    rwa [Finset.Icc_self, Finset.sum_singleton, one_mul] at h2
  have hlam_sum :
      ∀ A : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2),
        (∑ lam : Equiv.Perm.CyclePartition 1,
          ∏ i ∈ Finset.Icc 1 1,
            (2 : ℚ) ^ (2 * (2 - Matrix.rank ((A : Matrix (Fin 2) (Fin 2) (ZMod 2)) ^ i - 1)) *
              lam i) / (((lam i)! : ℚ) * (i : ℚ) ^ (lam i))) =
        (2 : ℚ) ^ (2 * (2 - Matrix.rank ((A : Matrix (Fin 2) (Fin 2) (ZMod 2)) - 1))) := by
    intro A
    rw [Finset.sum_eq_single lam0 (fun lam _ hne ↦ absurd (hlam_eq lam) hne)
      (fun hmem ↦ absurd (Finset.mem_univ lam0) hmem)]
    rw [Finset.Icc_self, Finset.prod_singleton, hlam0_1]
    simp only [pow_one, mul_one, Nat.factorial_one, Nat.cast_one, div_one]
  simp only [Nat.cast_ofNat] at hrat
  simp_rw [hlam_sum] at hrat
  let m0 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = j then 1 else 0
  let m1 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 0 else 1
  let m2 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 0 else 1
  let m3 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
  let m4 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = 0 ∨ j = 1 then 1 else 0
  let m5 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = 1 ∨ j = 0 then 1 else 0
  let A0 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero m0 (by decide)
  let A1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero m1 (by decide)
  let A2 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero m2 (by decide)
  let A3 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero m3 (by decide)
  let A4 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero m4 (by decide)
  let A5 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero m5 (by decide)
  let S : Finset (Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)) := {A0, A1, A2, A3, A4, A5}
  have h0n : A0 ∉ ({A1, A2, A3, A4, A5} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact fun h ↦ absurd (congrArg Units.val h) (by decide)
  have h1n : A1 ∉ ({A2, A3, A4, A5} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> exact fun h ↦ absurd (congrArg Units.val h) (by decide)
  have h2n : A2 ∉ ({A3, A4, A5} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_⟩ <;> exact fun h ↦ absurd (congrArg Units.val h) (by decide)
  have h3n : A3 ∉ ({A4, A5} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_⟩ <;> exact fun h ↦ absurd (congrArg Units.val h) (by decide)
  have h4n : A4 ∉ ({A5} : Finset _) := by
    simp only [Finset.mem_singleton]
    exact fun h ↦ absurd (congrArg Units.val h) (by decide)
  have hS_card : S.card = 6 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem h0n, Finset.card_insert_of_notMem h1n,
      Finset.card_insert_of_notMem h2n, Finset.card_insert_of_notMem h3n,
      Finset.card_insert_of_notMem h4n, Finset.card_singleton]
  have hGL_card : Fintype.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)) = 6 := by
    rw [Fintype.card_eq_nat_card, Matrix.card_GL_zmod_prime Nat.prime_two]
    decide
  have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (hS_card.trans hGL_card.symm)
  have hr0 : Matrix.rank ((A0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) - 1) = 0 :=
    rank_fin_two_eq_zero (by decide)
  have hr1 : Matrix.rank ((A1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) - 1) = 2 :=
    rank_fin_two_eq_two (by decide)
  have hr2 : Matrix.rank ((A2 : Matrix (Fin 2) (Fin 2) (ZMod 2)) - 1) = 2 :=
    rank_fin_two_eq_two (by decide)
  have hr3 : Matrix.rank ((A3 : Matrix (Fin 2) (Fin 2) (ZMod 2)) - 1) = 1 :=
    rank_fin_two_eq_one (by decide) (by decide)
  have hr4 : Matrix.rank ((A4 : Matrix (Fin 2) (Fin 2) (ZMod 2)) - 1) = 1 :=
    rank_fin_two_eq_one (by decide) (by decide)
  have hr5 : Matrix.rank ((A5 : Matrix (Fin 2) (Fin 2) (ZMod 2)) - 1) = 1 :=
    rank_fin_two_eq_one (by decide) (by decide)
  rw [← hS_univ] at hrat
  have hsum6 :
      ∑ A ∈ S, (2 : ℚ) ^ (2 * (2 - Matrix.rank ((A : Matrix (Fin 2) (Fin 2) (ZMod 2)) - 1))) =
        30 := by
    dsimp [S]
    rw [Finset.sum_insert h0n, Finset.sum_insert h1n, Finset.sum_insert h2n,
      Finset.sum_insert h3n, Finset.sum_insert h4n, Finset.sum_singleton]
    rw [hr0, hr1, hr2, hr3, hr4, hr5]
    norm_num
  rw [hsum6] at hrat
  have hpre : (1 : ℚ) / ((2 : ℚ) ^ (2 * (2 - 1) / 2) *
      ∏ i ∈ Finset.Icc 1 2, ((2 : ℚ) ^ i - 1)) = 1 / 6 := by
    rw [show Finset.Icc 1 2 = {1, 2} from by decide, Finset.prod_pair (by decide)]
    norm_num
  rw [hpre] at hrat
  norm_num at hrat
  exact_mod_cast hrat

-- Degenerate `s = 0` boundary check for `CommGroup.escCount_primary_rat`.
example :
    (escCount (Multiplicative (Fin 0 → ZMod 2)) ℚ 1 : ℚ) =
      (1 / ((2 : ℚ) ^ (0 * (0 - 1) / 2) * ∏ i ∈ Finset.Icc 1 0, ((2 : ℚ) ^ i - 1))) *
        ∑ A : Matrix.GeneralLinearGroup (Fin 0) (ZMod 2),
          ∑ lam : Equiv.Perm.CyclePartition 1,
            ∏ i ∈ Finset.Icc 1 1,
              (2 : ℚ) ^ (2 * (0 - Matrix.rank ((A : Matrix (Fin 0) (Fin 0) (ZMod 2)) ^ i - 1)) *
                lam i) / (((lam i)! : ℚ) * (i : ℚ) ^ (lam i)) := by
  have hF : ∃ ω : ℚ, IsPrimitiveRoot ω (Fintype.card (Multiplicative (Fin 0 → ZMod 2))) :=
    ⟨1, by simp⟩
  simpa [Nat.cast_ofNat] using escCount_primary_rat hF Nat.prime_two
    (fun g : Multiplicative (Fin 0 → ZMod 2) ↦ Subsingleton.elim _ _)
    (by decide : Fintype.card (Multiplicative (Fin 0 → ZMod 2)) = 2 ^ 0) le_rfl

end CommGroup

end Papers.arxiv_math_0612500

end
