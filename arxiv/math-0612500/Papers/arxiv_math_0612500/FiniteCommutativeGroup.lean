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
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_math_0612500.Defs
public import Papers.arxiv_math_0612500.Preliminaries

import PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Classification of Element Systems over Finite Commutative Groups

Formalization of Section 5 (*Finite Commutative Groups*) of Junqin Li, Shouchuan Zhang, Hengtai
Wang, and Min Wu, *Classification of Element Systems over Finite Commutative Groups*
(`arXiv:math/0612500v3`, `main.tex`), together with counterexamples and the repaired formula for
Theorem 5.1.

## Main declarations

All declarations reside in `namespace Papers.arxiv_math_0612500`:

- **Primary cyclic basis**: `CommGroup.exists_mulEquiv_pi_zmod_prime_pow`.
- **Matrix representations of automorphisms and inverse transposes**:
  `CommGroup.IsAutMatrix`, `CommGroup.IsInvAutTransposeMatrix`, `CommGroup.autMatrix`,
  `CommGroup.invAutTransposeMatrix`, `CommGroup.exists_isAutMatrix`,
  `CommGroup.exists_isInvAutTransposeMatrix`, `CommGroup.isAutMatrix_dvd`,
  `CommGroup.isInvAutTransposeMatrix_dvd`.
- **Element and character solution spaces and counts**:
  `CommGroup.elemSolCount`, `CommGroup.elemSolCount_eq_card_fixedElem`,
  `CommGroup.charCoordSubgroup`, `CommGroup.charCoordMulEquiv`,
  `CommGroup.charSolCount`, `CommGroup.charSolCount_eq_card_fixedChar`.
- **Section 5 counterexamples**:
  `CommGroup.erratum_sec4_invalid_char`, `CommGroup.erratum_sec4_literal_depends_on_lift`,
  `CommGroup.erratum_sec4_literal_formula_false`.
- **Repaired Section 5 counting theorem (Theorem 5.1) and concrete evaluation**:
  `CommGroup.escCount_finiteCommGroup`, `CommGroup.escCount_finiteCommGroup_exists_basis`,
  `CommGroup.prodZModEquivPi`, `CommGroup.escCount_zmod_two_prod_zmod_four`.

## Source correspondence

- `main.tex`, Section 5 (*Finite Commutative Groups*):
  - Basis decomposition `G ≃* ∏ i, Multiplicative (ZMod (p i ^ e i))`:
    `CommGroup.exists_mulEquiv_pi_zmod_prime_pow`.
  - Matrix representations `φ(h) = h A` and `φ⁻¹(h) = h Bᵀ`:
    `CommGroup.IsAutMatrix`, `CommGroup.IsInvAutTransposeMatrix`,
    `CommGroup.exists_isAutMatrix`, `CommGroup.exists_isInvAutTransposeMatrix`.
  - Character coordinates and cycle equations (Eqs. (5.1)–(5.5)):
    `CommGroup.elemSolCount`, `CommGroup.charCoordSubgroup`,
    `CommGroup.charSolCount`.
  - Theorem 5.1 (note that in the raw TeX source, Theorem 5.1 reuses the internal label of
    Theorem 4.2): `CommGroup.escCount_finiteCommGroup`,
    `CommGroup.escCount_finiteCommGroup_exists_basis`.

## Formalization notes

- **Statement discrepancy in Section 5 (character parameterization, Eq. (5.4), and Theorem 5.1)**:
  In Section 5, with $G = \langle h_1 \rangle \times \cdots \times \langle h_s \rangle$ of order
  $m = \prod_i m_i$ ($m_i = p_i^{e_i}$), the paper parameterizes characters $\widehat{G}$ by all
  tuples $\vec{l} \in (\mathbb{Z}_m)^s$ via $\chi_{\vec{l}}(h_i) = \omega^{l_i}$, and defines
  $\mu_{\phi, r}$ as the number of solutions of Eq. (5.4), $(B^r - I)X = 0$, in $(\mathbb{Z}_m)^s$.
  Discrepancies arise whenever $s \ge 2$ (already on the Klein four-group $G = C_2 \times C_2$ over
  $F = \mathbb{Z}_5$ with $\omega = 2$, $m = 4$, $m_1 = m_2 = 2$):
  1. For $\vec{l} = (1, 0) \in (\mathbb{Z}_4)^2$, $\omega^{l_1} = 2$ has order $4 \nmid 2$, so no
     character maps $h_1$ to $2$ (`CommGroup.erratum_sec4_invalid_char`); valid coordinates must
     instead lie in `CommGroup.charCoordSubgroup` (requiring $m_i \cdot l_i = 0$ in $\mathbb{Z}_m$).
  2. Since $B$ is only specified modulo $m_i$ in column/row coordinates, different integer lifts
     for $\phi = \mathrm{id}$ (such as $B_1 = I$ and $B_2 = 3I$) yield different solution counts
     ($16$ vs. $4$) in $(\mathbb{Z}_4)^2$ (`CommGroup.erratum_sec4_literal_depends_on_lift`).
  3. Using canonical $\{0, 1\}$ matrix lifts for $G = C_2 \times C_2$ and $n = 1$, the literal
     $(\mathbb{Z}_4)^2$ Burnside sum evaluates to $15$, whereas the true count is
     `CommGroup.escCount G (ZMod 5) 1 = 5` (`CommGroup.erratum_sec4_literal_formula_false`).
  Restricting character coordinates to `CommGroup.charCoordSubgroup` yields the repaired invariant
  `CommGroup.charSolCount` and the repaired formula `CommGroup.escCount_finiteCommGroup`.
-/

@[expose] public section

open scoped BigOperators Finset
open Matrix

namespace Papers.arxiv_math_0612500

namespace CommGroup

/-! ### Primary cyclic basis -/

/-- Every finite commutative group `G` admits a primary cyclic basis decomposition
`G ≃* ∀ i : Fin s, Multiplicative (ZMod (p i ^ e i))` with prime bases `p i` and positive
exponents `1 ≤ e i`. -/
theorem exists_mulEquiv_pi_zmod_prime_pow (G : Type*) [CommGroup G] [Finite G] :
    ∃ (s : ℕ) (p e : Fin s → ℕ),
      (∀ i, (p i).Prime) ∧ (∀ i, 1 ≤ e i) ∧
        Nonempty (G ≃* ∀ i : Fin s, Multiplicative (ZMod (p i ^ e i))) := by
  classical
  obtain ⟨ι, p, e, hfin, hp, he, ⟨iso⟩⟩ :=
    AddCommGroup.exists_pi_zmod_prime_pow_pos_addEquiv (Additive G)
  obtain ⟨s, ⟨σ⟩⟩ := Finite.exists_equiv_fin ι
  let p' : Fin s → ℕ := fun j ↦ p (σ.symm j)
  let e' : Fin s → ℕ := fun j ↦ e (σ.symm j)
  have hpi : (∀ i : ι, ZMod (p i ^ e i)) ≃+ ∀ j : Fin s, ZMod (p' j ^ e' j) :=
    (RingEquiv.piCongrLeft' (fun i : ι ↦ ZMod (p i ^ e i)) σ).toAddEquiv
  refine ⟨s, p', e', fun j ↦ hp (σ.symm j), fun j ↦ he (σ.symm j), ?_⟩
  exact ⟨MulEquiv.toAdditive.symm <| iso.trans <| hpi.trans
    (MulEquiv.piMultiplicative (fun j : Fin s ↦ ZMod (p' j ^ e' j))).toAdditiveRight⟩

/-! ### Matrix representations of automorphisms and inverse transposes -/

section MatrixRep

variable {G : Type*} [CommGroup G] {s : ℕ} {mVec : Fin s → ℕ}

private lemma toAdd_prod {α ι : Type*} [AddCommMonoid α] (t : Finset ι)
    (f : ι → Multiplicative α) :
    (∏ i ∈ t, f i).toAdd = ∑ i ∈ t, (f i).toAdd := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [toAdd_one]
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, toAdd_mul, ih]

private def basisGen (b : G ≃* ∀ i : Fin s, Multiplicative (ZMod (mVec i))) (j : Fin s) : G :=
  b.symm (Pi.mulSingle j (Multiplicative.ofAdd 1))

private lemma apply_basisGen (b : G ≃* ∀ i : Fin s, Multiplicative (ZMod (mVec i)))
    (j i : Fin s) : (b (basisGen b j) i).toAdd = if i = j then 1 else 0 := by
  simp only [basisGen, MulEquiv.apply_symm_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij]

private lemma basisGen_pow_order (b : G ≃* ∀ i : Fin s, Multiplicative (ZMod (mVec i)))
    (j : Fin s) : basisGen b j ^ mVec j = 1 := by
  apply b.injective; ext i
  have hpow : (b (basisGen b j ^ mVec j) i).toAdd = mVec j • (b (basisGen b j) i).toAdd := by
    rw [map_pow, Pi.pow_apply, toAdd_pow]
  rw [hpow, map_one, Pi.one_apply, toAdd_one, apply_basisGen]
  split_ifs with hij
  · subst hij; rw [nsmul_one, ZMod.natCast_self]
  · simp

private lemma prod_basisGen_cast (b : G ≃* ∀ i : Fin s, Multiplicative (ZMod (mVec i)))
    (g : G) : (∏ j : Fin s, basisGen b j ^ (((b g j).toAdd).cast : ℤ)) = g := by
  apply b.injective; ext i
  rw [map_prod, Finset.prod_apply, toAdd_prod]
  have hterm (j : Fin s) : (b (basisGen b j ^ (((b g j).toAdd).cast : ℤ)) i).toAdd =
      (((b g j).toAdd).cast : ℤ) • (if i = j then (1 : ZMod (mVec i)) else 0) := by
    rw [map_zpow]; change ((b (basisGen b j) i ^ (((b g j).toAdd).cast : ℤ)).toAdd) = _
    rw [toAdd_zpow, apply_basisGen]
  simp_rw [hterm]
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl, zsmul_one, ZMod.intCast_zmod_cast]
  · intro j _ hji; rw [ite_eq_right hji.symm, smul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma prod_basisGen_val (b : G ≃* ∀ i : Fin s, Multiplicative (ZMod (mVec i)))
    (hm : ∀ i, 1 ≤ mVec i) (g : G) :
    (∏ j : Fin s, basisGen b j ^ ((b g j).toAdd).val) = g := by
  have hne : ∀ j, NeZero (mVec j) := fun j ↦ ⟨(Nat.zero_lt_of_lt (hm j)).ne'⟩
  calc
    (∏ j : Fin s, basisGen b j ^ ((b g j).toAdd).val)
        = ∏ j : Fin s, basisGen b j ^ (((b g j).toAdd).cast : ℤ) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [← zpow_natCast, ZMod.cast_eq_val]
    _ = g := prod_basisGen_cast b g

/-- `A : Matrix (Fin s) (Fin s) ℤ` represents `φ : MulAut G` in the basis `b` when
`φ (h_j) = ∏ i, h_i ^ (A i j)`, i.e. the `i`-th coordinate of `b (φ h_j)` equals `A i j` in
`ZMod (mVec i)`. -/
def IsAutMatrix (b : G ≃* ∀ i : Fin s, Multiplicative (ZMod (mVec i)))
    (φ : MulAut G) (A : Matrix (Fin s) (Fin s) ℤ) : Prop :=
  ∀ j i : Fin s,
    (b (φ (b.symm (Pi.mulSingle j (Multiplicative.ofAdd 1)))) i).toAdd = (A i j : ZMod (mVec i))

/-- Definitional unfolding of `CommGroup.IsAutMatrix`. -/
theorem isAutMatrix_def (b : G ≃* ∀ i : Fin s, Multiplicative (ZMod (mVec i)))
    (φ : MulAut G) (A : Matrix (Fin s) (Fin s) ℤ) :
    IsAutMatrix b φ A ↔
      ∀ j i : Fin s,
        (b (φ (b.symm (Pi.mulSingle j (Multiplicative.ofAdd 1)))) i).toAdd =
          (A i j : ZMod (mVec i)) :=
  Iff.rfl

/-- `B : Matrix (Fin s) (Fin s) ℤ` is an inverse-transpose matrix for `φ : MulAut G` in the basis
`b` when `Bᵀ` represents `φ⁻¹`, i.e. the `i`-th coordinate of `b (φ.symm h_j)` equals `B j i` in
`ZMod (mVec i)`. -/
def IsInvAutTransposeMatrix (b : G ≃* ∀ i : Fin s, Multiplicative (ZMod (mVec i)))
    (φ : MulAut G) (B : Matrix (Fin s) (Fin s) ℤ) : Prop :=
  ∀ j i : Fin s,
    (b (φ.symm (b.symm (Pi.mulSingle j (Multiplicative.ofAdd 1)))) i).toAdd =
      (B j i : ZMod (mVec i))

/-- Definitional unfolding of `CommGroup.IsInvAutTransposeMatrix`. -/
theorem isInvAutTransposeMatrix_def (b : G ≃* ∀ i : Fin s, Multiplicative (ZMod (mVec i)))
    (φ : MulAut G) (B : Matrix (Fin s) (Fin s) ℤ) :
    IsInvAutTransposeMatrix b φ B ↔
      ∀ j i : Fin s,
        (b (φ.symm (b.symm (Pi.mulSingle j (Multiplicative.ofAdd 1)))) i).toAdd =
          (B j i : ZMod (mVec i)) :=
  Iff.rfl

/-- `IsInvAutTransposeMatrix b φ B` is equivalent to `IsAutMatrix b φ.symm Bᵀ`. -/
theorem isInvAutTransposeMatrix_iff_isAutMatrix_transpose
    (b : G ≃* ∀ i : Fin s, Multiplicative (ZMod (mVec i)))
    (φ : MulAut G) (B : Matrix (Fin s) (Fin s) ℤ) :
    IsInvAutTransposeMatrix b φ B ↔ IsAutMatrix b φ.symm Bᵀ := Iff.rfl

/-- Canonical integer matrix lift representing `φ : MulAut G` in the basis `b`, taking entries
`((b (φ h_j) i).toAdd).cast : ℤ`. -/
def autMatrix (b : G ≃* ∀ i : Fin s, Multiplicative (ZMod (mVec i))) (φ : MulAut G) :
    Matrix (Fin s) (Fin s) ℤ :=
  Matrix.of fun i j ↦
    ((b (φ (b.symm (Pi.mulSingle j (Multiplicative.ofAdd 1)))) i).toAdd).cast

/-- Canonical integer matrix lift whose transpose represents `φ⁻¹` in the basis `b`, taking
entries `((b (φ.symm h_j) i).toAdd).cast : ℤ` at `(j, i)`. -/
def invAutTransposeMatrix (b : G ≃* ∀ i : Fin s, Multiplicative (ZMod (mVec i))) (φ : MulAut G) :
    Matrix (Fin s) (Fin s) ℤ :=
  Matrix.of fun j i ↦
    ((b (φ.symm (b.symm (Pi.mulSingle j (Multiplicative.ofAdd 1)))) i).toAdd).cast

/-- Every automorphism `φ` is represented by `autMatrix b φ`. -/
theorem isAutMatrix_autMatrix (b : G ≃* ∀ i : Fin s, Multiplicative (ZMod (mVec i)))
    (φ : MulAut G) : IsAutMatrix b φ (autMatrix b φ) := by intro j i; simp [autMatrix]

/-- Every automorphism `φ` has inverse-transpose matrix `invAutTransposeMatrix b φ`. -/
theorem isInvAutTransposeMatrix_invAutTransposeMatrix
    (b : G ≃* ∀ i : Fin s, Multiplicative (ZMod (mVec i))) (φ : MulAut G) :
    IsInvAutTransposeMatrix b φ (invAutTransposeMatrix b φ) := by
  intro j i; simp [invAutTransposeMatrix]

/-- Existence of a representing integer matrix `A` for any `φ : MulAut G`. -/
theorem exists_isAutMatrix (b : G ≃* ∀ i : Fin s, Multiplicative (ZMod (mVec i)))
    (φ : MulAut G) : ∃ A : Matrix (Fin s) (Fin s) ℤ, IsAutMatrix b φ A :=
  ⟨autMatrix b φ, isAutMatrix_autMatrix b φ⟩

/-- Existence of an inverse-transpose integer matrix `B` for any `φ : MulAut G`. -/
theorem exists_isInvAutTransposeMatrix (b : G ≃* ∀ i : Fin s, Multiplicative (ZMod (mVec i)))
    (φ : MulAut G) : ∃ B : Matrix (Fin s) (Fin s) ℤ, IsInvAutTransposeMatrix b φ B :=
  ⟨invAutTransposeMatrix b φ, isInvAutTransposeMatrix_invAutTransposeMatrix b φ⟩

/-- The identity automorphism is represented by the identity matrix `1`. -/
theorem isAutMatrix_one (b : G ≃* ∀ i : Fin s, Multiplicative (ZMod (mVec i))) :
    IsAutMatrix b 1 1 := by
  intro j i
  change (b (basisGen b j) i).toAdd = ((1 : Matrix (Fin s) (Fin s) ℤ) i j : ZMod (mVec i))
  rw [apply_basisGen, Matrix.one_apply]; split_ifs <;> simp

private lemma apply_basisGen_of_isAutMatrix
    {b : G ≃* ∀ i : Fin s, Multiplicative (ZMod (mVec i))} {φ : MulAut G}
    {A : Matrix (Fin s) (Fin s) ℤ} (hA : IsAutMatrix b φ A) (j : Fin s) :
    φ (basisGen b j) = ∏ l : Fin s, basisGen b l ^ A l j := by
  apply b.injective; ext i
  rw [map_prod, Finset.prod_apply, toAdd_prod]
  have hterm (l : Fin s) : (b (basisGen b l ^ A l j) i).toAdd =
      A l j • (if i = l then (1 : ZMod (mVec i)) else 0) := by
    rw [map_zpow]; change (b (basisGen b l) i ^ A l j).toAdd = _; rw [toAdd_zpow, apply_basisGen]
  simp_rw [hterm]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte, zsmul_one]; exact hA j i
  · intro l _ hli; simp [hli.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Matrix representation respects automorphism composition: if `A₁` represents `φ` and `A₂`
represents `ψ`, then `A₁ * A₂` represents `φ * ψ`. -/
theorem isAutMatrix_mul {b : G ≃* ∀ i : Fin s, Multiplicative (ZMod (mVec i))}
    {φ ψ : MulAut G} {A₁ A₂ : Matrix (Fin s) (Fin s) ℤ}
    (h₁ : IsAutMatrix b φ A₁) (h₂ : IsAutMatrix b ψ A₂) :
    IsAutMatrix b (φ * ψ) (A₁ * A₂) := by
  intro j i
  change (b (φ (ψ (basisGen b j))) i).toAdd = (((A₁ * A₂) i j : ℤ) : ZMod (mVec i))
  rw [apply_basisGen_of_isAutMatrix h₂ j, map_prod, map_prod, Finset.prod_apply, toAdd_prod]
  have hterm (l : Fin s) :
      (b (φ (basisGen b l ^ A₂ l j)) i).toAdd = (A₁ i l * A₂ l j : ZMod (mVec i)) := by
    rw [map_zpow, map_zpow]; change (b (φ (basisGen b l)) i ^ A₂ l j).toAdd = _; rw [toAdd_zpow]
    have h1l : (b (φ (basisGen b l)) i).toAdd = (A₁ i l : ZMod (mVec i)) := h₁ l i
    rw [h1l, zsmul_eq_mul, mul_comm]
  simp_rw [hterm]; rw [Matrix.mul_apply, Int.cast_sum]
  exact Finset.sum_congr rfl fun l _ ↦ (Int.cast_mul _ _).symm

/-- If `A` represents `φ`, then `A ^ r` represents `φ ^ r` for every `r : ℕ`. -/
theorem isAutMatrix_pow {b : G ≃* ∀ i : Fin s, Multiplicative (ZMod (mVec i))}
    {φ : MulAut G} {A : Matrix (Fin s) (Fin s) ℤ} (hA : IsAutMatrix b φ A) (r : ℕ) :
    IsAutMatrix b (φ ^ r) (A ^ r) := by
  induction r with
  | zero => rw [pow_zero, pow_zero]; exact isAutMatrix_one b
  | succ r ih => rw [pow_succ, pow_succ]; exact isAutMatrix_mul ih hA

/-- If `B` is an inverse-transpose matrix for `φ`, then `B ^ r` is an inverse-transpose matrix
for `φ ^ r` for every `r : ℕ`. -/
theorem isInvAutTransposeMatrix_pow {b : G ≃* ∀ i : Fin s, Multiplicative (ZMod (mVec i))}
    {φ : MulAut G} {B : Matrix (Fin s) (Fin s) ℤ} (hB : IsInvAutTransposeMatrix b φ B) (r : ℕ) :
    IsInvAutTransposeMatrix b (φ ^ r) (B ^ r) := by
  rw [isInvAutTransposeMatrix_iff_isAutMatrix_transpose, Matrix.transpose_pow,
    show (φ ^ r).symm = φ.symm ^ r by rw [← MulAut.inv_def, ← MulAut.inv_def, inv_pow]]
  exact isAutMatrix_pow hB r

/-- Divisibility condition for representing matrices: `mVec i ∣ mVec j * A i j`. -/
theorem isAutMatrix_dvd {b : G ≃* ∀ i : Fin s, Multiplicative (ZMod (mVec i))}
    {φ : MulAut G} {A : Matrix (Fin s) (Fin s) ℤ} (hA : IsAutMatrix b φ A) (i j : Fin s) :
    (mVec i : ℤ) ∣ (mVec j : ℤ) * A i j := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hpow : (b (φ (basisGen b j ^ mVec j)) i).toAdd = 0 := by
    rw [basisGen_pow_order, map_one, map_one, Pi.one_apply, toAdd_one]
  rw [map_pow, map_pow, Pi.pow_apply, toAdd_pow] at hpow
  have hij : (b (φ (basisGen b j)) i).toAdd = (A i j : ZMod (mVec i)) := hA j i
  rw [hij, nsmul_eq_mul, ← Int.cast_natCast, ← Int.cast_mul] at hpow; exact hpow

/-- Divisibility condition for inverse-transpose matrices: `mVec i ∣ mVec j * B j i`. -/
theorem isInvAutTransposeMatrix_dvd {b : G ≃* ∀ i : Fin s, Multiplicative (ZMod (mVec i))}
    {φ : MulAut G} {B : Matrix (Fin s) (Fin s) ℤ}
    (hB : IsInvAutTransposeMatrix b φ B) (i j : Fin s) :
    (mVec i : ℤ) ∣ (mVec j : ℤ) * B j i :=
  isAutMatrix_dvd hB i j

/-- Evaluation of `φ g` in coordinates via a representing matrix `A`: if `IsAutMatrix b φ A` and
`∀ i, 1 ≤ mVec i`, then
`(b (φ g) i).toAdd = ∑ j, ((A i j * (b g j).toAdd.val : ℤ) : ZMod (mVec i))`. -/
theorem toAdd_apply_aut_eq {b : G ≃* ∀ i : Fin s, Multiplicative (ZMod (mVec i))}
    (hm : ∀ i, 1 ≤ mVec i) {φ : MulAut G} {A : Matrix (Fin s) (Fin s) ℤ}
    (hA : IsAutMatrix b φ A) (g : G) (i : Fin s) :
    (b (φ g) i).toAdd =
      ∑ j : Fin s, ((A i j * ((b g j).toAdd.val : ℤ) : ℤ) : ZMod (mVec i)) := by
  conv_lhs => rw [← prod_basisGen_val b hm g]
  rw [map_prod, map_prod, Finset.prod_apply, toAdd_prod]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_pow, map_pow, Pi.pow_apply, toAdd_pow]
  have hj : (b (φ (basisGen b j)) i).toAdd = (A i j : ZMod (mVec i)) := hA j i
  rw [hj, nsmul_eq_mul, ← Int.cast_natCast, ← Int.cast_mul, mul_comm]

end MatrixRep

/-! ### Element solution space and count -/

section ElemSol

/-- Independence of integer lifts: if `∀ i j, (mVec i : ℤ) ∣ (mVec j : ℤ) * M i j`, then the
modular matrix action `fun z ↦ ∑ j, ((M i j * z j : ℤ) : ZMod (mVec i))` depends only on the
residue classes `(z j : ZMod (mVec j))`. -/
theorem sum_mul_lift_eq_of_dvd {s : ℕ} {mVec : Fin s → ℕ} {M : Matrix (Fin s) (Fin s) ℤ}
    (hdvd : ∀ i j : Fin s, (mVec i : ℤ) ∣ (mVec j : ℤ) * M i j)
    {z₁ z₂ : Fin s → ℤ} (hz : ∀ j : Fin s, (z₁ j : ZMod (mVec j)) = (z₂ j : ZMod (mVec j)))
    (i : Fin s) :
    (∑ j : Fin s, ((M i j * z₁ j : ℤ) : ZMod (mVec i))) =
      ∑ j : Fin s, ((M i j * z₂ j : ℤ) : ZMod (mVec i)) := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  have hzj : (mVec j : ℤ) ∣ z₂ j - z₁ j := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (hz j)
  have hmul : (mVec j : ℤ) * M i j ∣ M i j * (z₂ j - z₁ j) := by
    rw [mul_comm (mVec j : ℤ)]; exact mul_dvd_mul_left (M i j) hzj
  rw [show M i j * z₂ j - M i j * z₁ j = M i j * (z₂ j - z₁ j) by ring]
  exact (hdvd i j).trans hmul

/-- Number of solutions `x : ∀ i : Fin s, ZMod (mVec i)` to the modular system
`(A ^ r - 1) * x = 0`, where the `i`-th row is evaluated modulo `mVec i`. -/
noncomputable def elemSolCount {s : ℕ} (mVec : Fin s → ℕ) (A : Matrix (Fin s) (Fin s) ℤ)
    (r : ℕ) : ℕ :=
  Nat.card {x : ∀ i : Fin s, ZMod (mVec i) //
    ∀ i : Fin s, (∑ j : Fin s, (((A ^ r - 1) i j * ((x j).val : ℤ) : ℤ) : ZMod (mVec i))) = 0}

/-- Definitional unfolding of `CommGroup.elemSolCount`. -/
theorem elemSolCount_def {s : ℕ} (mVec : Fin s → ℕ) (A : Matrix (Fin s) (Fin s) ℤ) (r : ℕ) :
    elemSolCount mVec A r =
      Nat.card {x : ∀ i : Fin s, ZMod (mVec i) //
        ∀ i : Fin s,
          (∑ j : Fin s, (((A ^ r - 1) i j * ((x j).val : ℤ) : ℤ) : ZMod (mVec i))) = 0} := rfl

/-- For any representing matrix `A` of `φ : MulAut G` in a basis `b` with `∀ i, 1 ≤ mVec i`,
`CommGroup.elemSolCount mVec A r` equals `Nat.card {g : G // (φ ^ r) g = g}`. -/
theorem elemSolCount_eq_card_fixedElem {G : Type*} [CommGroup G] {s : ℕ} {mVec : Fin s → ℕ}
    (hm : ∀ i, 1 ≤ mVec i) (b : G ≃* ∀ i : Fin s, Multiplicative (ZMod (mVec i)))
    {φ : MulAut G} {A : Matrix (Fin s) (Fin s) ℤ} (hA : IsAutMatrix b φ A) (r : ℕ) :
    elemSolCount mVec A r = Nat.card {g : G // (φ ^ r) g = g} := by
  have hne : ∀ i, NeZero (mVec i) := fun i ↦ ⟨(Nat.zero_lt_of_lt (hm i)).ne'⟩
  have hAr : IsAutMatrix b (φ ^ r) (A ^ r) := isAutMatrix_pow hA r
  let e : G ≃ ∀ i : Fin s, ZMod (mVec i) :=
    { toFun := fun g i ↦ (b g i).toAdd
      invFun := fun x ↦ b.symm fun i ↦ Multiplicative.ofAdd (x i)
      left_inv := fun g ↦ by simp
      right_inv := fun x ↦ by simp }
  rw [elemSolCount_def]; symm
  refine Nat.card_congr (Equiv.subtypeEquiv e fun g ↦ ?_)
  have hid (x : ∀ i : Fin s, ZMod (mVec i)) (i : Fin s) :
      (∑ j : Fin s,
        (((1 : Matrix (Fin s) (Fin s) ℤ) i j * ((x j).val : ℤ) : ℤ) : ZMod (mVec i))) = x i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Matrix.one_apply_ne (Ne.symm hji)]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hfix : (φ ^ r) g = g ↔ ∀ i : Fin s, (b ((φ ^ r) g) i).toAdd = (b g i).toAdd :=
    ⟨fun h i ↦ by rw [h], fun h ↦ by apply b.injective; ext i; exact h i⟩
  rw [hfix]
  refine forall_congr' fun i ↦ ?_
  have heval := toAdd_apply_aut_eq hm hAr g i
  change (b ((φ ^ r) g) i).toAdd =
    ∑ j : Fin s, (((A ^ r) i j * ((e g j).val : ℤ) : ℤ) : ZMod (mVec i)) at heval
  have hsub :
      (∑ j : Fin s, (((A ^ r - 1) i j * ((e g j).val : ℤ) : ℤ) : ZMod (mVec i))) =
        (b ((φ ^ r) g) i).toAdd - (b g i).toAdd := by
    rw [heval, show (b g i).toAdd = e g i from rfl, ← hid (e g) i, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.sub_apply, sub_mul]
  rw [hsub, sub_eq_zero]

end ElemSol

/-! ### Character coordinate subgroup, character duality isomorphism, and solution count -/

section CharSol

/-- Subgroup of `(Fin s → ZMod (∏ i, mVec i))` consisting of valid character coordinate tuples
`l` satisfying `(mVec i : ℤ) • l i = 0` for every coordinate `i`. -/
def charCoordSubgroup {s : ℕ} (mVec : Fin s → ℕ) :
    AddSubgroup (Fin s → ZMod (∏ i : Fin s, mVec i)) where
  carrier := {l | ∀ i : Fin s, (mVec i : ℤ) • l i = 0}
  zero_mem' _ := smul_zero _
  add_mem' ha hb i := by rw [Pi.add_apply, smul_add, ha i, hb i, add_zero]
  neg_mem' ha i := by rw [Pi.neg_apply, smul_neg, ha i, neg_zero]

@[simp, grind =]
theorem mem_charCoordSubgroup_iff {s : ℕ} (mVec : Fin s → ℕ)
    (l : Fin s → ZMod (∏ i : Fin s, mVec i)) :
    l ∈ charCoordSubgroup mVec ↔ ∀ i : Fin s, (mVec i : ℤ) • l i = 0 := Iff.rfl

/-- When `∀ i, 1 ≤ mVec i`, a tuple `l : Fin s → ZMod (∏ i, mVec i)` belongs to
`CommGroup.charCoordSubgroup mVec` if and only if `(∏ j, mVec j) / mVec i ∣ (l i).val` for every
`i`. -/
theorem mem_charCoordSubgroup_iff_dvd {s : ℕ} {mVec : Fin s → ℕ} (hm : ∀ i, 1 ≤ mVec i)
    (l : Fin s → ZMod (∏ i : Fin s, mVec i)) :
    l ∈ charCoordSubgroup mVec ↔ ∀ i : Fin s, ((∏ j : Fin s, mVec j) / mVec i) ∣ (l i).val := by
  let m := ∏ j : Fin s, mVec j
  have hm_ne : m ≠ 0 := (Finset.prod_pos fun i _ ↦ hm i).ne'
  have hne : NeZero m := ⟨hm_ne⟩
  rw [mem_charCoordSubgroup_iff]
  refine forall_congr' fun i ↦ ?_
  have hdvd : mVec i ∣ m := Finset.dvd_prod_of_mem mVec (Finset.mem_univ i)
  have hmul : m = mVec i * (m / mVec i) := (Nat.mul_div_cancel' hdvd).symm
  have h0 : (mVec i : ℤ) • l i = ((mVec i * (l i).val : ℕ) : ZMod m) := by
    rw [Nat.cast_mul, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [h0, ZMod.natCast_eq_zero_iff]
  nth_rw 1 [hmul]
  exact Nat.mul_dvd_mul_iff_left (hm i)

private lemma zpow_mod_eq_self {M : Type*} [CommGroup M] {u : M} {n : ℕ} (hu : u ^ n = 1)
    (k : ℕ) : u ^ (k % n) = u ^ k := by
  have hdiv : n * (k / n) + k % n = k := Nat.div_add_mod k n
  calc
    u ^ (k % n) = (u ^ n) ^ (k / n) * u ^ (k % n) := by rw [hu, one_pow, one_mul]
    _ = u ^ (n * (k / n) + k % n) := by rw [pow_add, pow_mul]
    _ = u ^ k := by rw [hdiv]

private lemma units_coe_prod {F ι : Type*} [CommMonoid F] (t : Finset ι) (f : ι → Fˣ) :
    ((∏ i ∈ t, f i : Fˣ) : F) = ∏ i ∈ t, (f i : F) :=
  map_prod (Units.coeHom F) f t

private lemma charFromCoord_apply_basisGen {G F : Type*} [CommGroup G] [Field F] {s : ℕ}
    {mVec : Fin s → ℕ} (hm : ∀ i, 1 ≤ mVec i)
    (b : G ≃* ∀ i : Fin s, Multiplicative (ZMod (mVec i)))
    (l : charCoordSubgroup mVec) (ω : F) (j : Fin s) :
    (∏ i : Fin s, ω ^ ((l.1 i).val * ((b (basisGen b j) i).toAdd).val)) = ω ^ (l.1 j).val := by
  rw [Finset.prod_eq_single j]
  · simp only [apply_basisGen, ↓reduceIte]
    rcases Nat.eq_or_lt_of_le (hm j) with hm1 | hm1
    · have hl0 : l.1 j = 0 := by
        have hl := l.2 j; rw [← hm1, Nat.cast_one, one_zsmul] at hl; exact hl
      simp [hl0]
    · have hfact : Fact (1 < mVec j) := ⟨hm1⟩; rw [ZMod.val_one, mul_one]
  · intro i _ hij; simp [apply_basisGen, hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Bundle the coordinate-to-character map as an isomorphism
`Multiplicative (charCoordSubgroup mVec) ≃* (G →* Fˣ)` when `ω : F` is a primitive `∏ i, mVec i`-th
root of unity. -/
noncomputable def charCoordMulEquiv {G F : Type*} [CommGroup G] [Field F] {s : ℕ}
    {mVec : Fin s → ℕ} (hm : ∀ i, 1 ≤ mVec i)
    (b : G ≃* ∀ i : Fin s, Multiplicative (ZMod (mVec i)))
    {ω : F} (hω : IsPrimitiveRoot ω (∏ i : Fin s, mVec i)) :
    Multiplicative (charCoordSubgroup mVec) ≃* (G →* Fˣ) :=
  let m := ∏ i : Fin s, mVec i
  have hm_pos : 0 < m := Finset.prod_pos fun i _ ↦ hm i
  have hne : NeZero m := ⟨hm_pos.ne'⟩
  let ωu : Fˣ := (hω.isUnit hm_pos.ne').unit
  have hωu_pow : ωu ^ m = 1 := by
    rw [← Units.val_inj, Units.val_pow_eq_pow_val, IsUnit.unit_spec, hω.pow_eq_one, Units.val_one]
  let mkChar : charCoordSubgroup mVec → G →* Fˣ := fun l ↦
    { toFun := fun g ↦ ∏ i : Fin s, ωu ^ ((l.1 i).val * ((b g i).toAdd).val)
      map_one' := by simp [toAdd_one]
      map_mul' := fun g₁ g₂ ↦ by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hne_i : NeZero (mVec i) := ⟨(Nat.zero_lt_of_lt (hm i)).ne'⟩
        have hi_ord : (ωu ^ (l.1 i).val) ^ mVec i = 1 := by
          rw [← pow_mul, mul_comm]
          have hdvd : m ∣ mVec i * (l.1 i).val := by
            rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul]
            have hl := l.2 i
            rw [← Int.cast_natCast (mVec i), zsmul_eq_mul] at hl
            simpa [ZMod.natCast_zmod_val] using hl
          obtain ⟨k, hk⟩ := hdvd
          rw [hk, pow_mul, hωu_pow, one_pow]
        rw [map_mul, Pi.mul_apply, toAdd_mul, ZMod.val_add]
        calc
          ωu ^ ((l.1 i).val * (((b g₁ i).toAdd.val + (b g₂ i).toAdd.val) % mVec i))
              = (ωu ^ (l.1 i).val) ^ (((b g₁ i).toAdd.val + (b g₂ i).toAdd.val) % mVec i) := by
                  rw [pow_mul]
          _ = (ωu ^ (l.1 i).val) ^ ((b g₁ i).toAdd.val + (b g₂ i).toAdd.val) :=
                zpow_mod_eq_self hi_ord _
          _ = ωu ^ ((l.1 i).val * (b g₁ i).toAdd.val) *
                ωu ^ ((l.1 i).val * (b g₂ i).toAdd.val) := by
                rw [pow_add, ← pow_mul, ← pow_mul] }
  let hom : Multiplicative (charCoordSubgroup mVec) →* (G →* Fˣ) :=
    { toFun := fun l ↦ mkChar l.toAdd
      map_one' := by ext g; simp [mkChar]
      map_mul' := fun l₁ l₂ ↦ by
        ext g
        rw [MonoidHom.mul_apply, Units.val_mul]
        dsimp only [mkChar, MonoidHom.coe_mk, OneHom.coe_mk]
        rw [units_coe_prod, units_coe_prod, units_coe_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hmul_u :
            ωu ^ ((l₁.toAdd.1 i + l₂.toAdd.1 i).val * ((b g i).toAdd).val) =
              ωu ^ ((l₁.toAdd.1 i).val * ((b g i).toAdd).val) *
                ωu ^ ((l₂.toAdd.1 i).val * ((b g i).toAdd).val) := by
          rw [ZMod.val_add]
          calc
            ωu ^ ((((l₁.toAdd.1 i).val + (l₂.toAdd.1 i).val) % m) * ((b g i).toAdd).val)
                = (ωu ^ (((l₁.toAdd.1 i).val + (l₂.toAdd.1 i).val) % m)) ^
                    ((b g i).toAdd).val := by rw [pow_mul]
            _ = (ωu ^ ((l₁.toAdd.1 i).val + (l₂.toAdd.1 i).val)) ^ ((b g i).toAdd).val := by
                  rw [zpow_mod_eq_self hωu_pow]
            _ = ωu ^ ((l₁.toAdd.1 i).val * ((b g i).toAdd).val) *
                  ωu ^ ((l₂.toAdd.1 i).val * ((b g i).toAdd).val) := by
                  rw [pow_add, mul_pow, ← pow_mul, ← pow_mul]
        simpa [ωu, toAdd_mul, Units.val_pow_eq_pow_val] using congrArg (Units.val : Fˣ → F) hmul_u }
  MulEquiv.ofBijective hom (by
    constructor
    · intro l₁ l₂ h
      apply Multiplicative.toAdd.injective; ext i; apply ZMod.val_injective
      have hi : ((hom l₁ (basisGen b i) : Fˣ) : F) = ((hom l₂ (basisGen b i) : Fˣ) : F) :=
        congrArg (fun χ : G →* Fˣ ↦ (χ (basisGen b i) : F)) h
      change ((mkChar l₁.toAdd (basisGen b i) : Fˣ) : F) =
        ((mkChar l₂.toAdd (basisGen b i) : Fˣ) : F) at hi
      dsimp only [mkChar, MonoidHom.coe_mk, OneHom.coe_mk] at hi
      rw [units_coe_prod, units_coe_prod] at hi
      simp only [Units.val_pow_eq_pow_val, IsUnit.unit_spec, ωu] at hi
      rw [charFromCoord_apply_basisGen hm b _ ω i, charFromCoord_apply_basisGen hm b _ ω i] at hi
      exact hω.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hi
    · intro χ
      have hpow : ∀ i : Fin s, ((χ (basisGen b i) : Fˣ) : F) ^ m = 1 := fun i ↦ by
        have hi_ord : χ (basisGen b i) ^ mVec i = 1 := by
          rw [← map_pow, basisGen_pow_order, map_one]
        obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem mVec (Finset.mem_univ i)
        dsimp only [m]
        rw [hk, ← Units.val_pow_eq_pow_val, pow_mul, hi_ord, one_pow, Units.val_one]
      choose k hk_lt hk_eq using fun i ↦ hω.eq_pow_of_pow_eq_one (hpow i)
      let lfun : Fin s → ZMod m := fun i ↦ (k i : ZMod m)
      have hl_mem : lfun ∈ charCoordSubgroup mVec := fun i ↦ by
        have h1 : (ω ^ (mVec i * k i) : F) = 1 := by
          rw [mul_comm, pow_mul, hk_eq i, ← Units.val_pow_eq_pow_val, ← map_pow,
            basisGen_pow_order, map_one, Units.val_one]
        rw [zsmul_eq_mul, Int.cast_natCast, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
        exact hω.dvd_of_pow_eq_one _ h1
      refine ⟨Multiplicative.ofAdd ⟨lfun, hl_mem⟩, ?_⟩
      ext g
      conv_lhs => rw [← prod_basisGen_val b hm g]
      conv_rhs => rw [← prod_basisGen_val b hm g]
      rw [map_prod, map_prod, units_coe_prod, units_coe_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [map_pow, map_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
      congr 1
      change ((mkChar ⟨lfun, hl_mem⟩ (basisGen b i) : Fˣ) : F) = (χ (basisGen b i) : F)
      dsimp only [mkChar, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [units_coe_prod]
      simp only [Units.val_pow_eq_pow_val, IsUnit.unit_spec, ωu]
      rw [charFromCoord_apply_basisGen hm b ⟨lfun, hl_mem⟩ ω i]
      dsimp [lfun]; rw [ZMod.val_natCast_of_lt (hk_lt i), hk_eq i])

/-- Evaluation of `CommGroup.charCoordMulEquiv` on an element `g : G`. -/
@[simp]
theorem charCoordMulEquiv_apply {G F : Type*} [CommGroup G] [Field F] {s : ℕ}
    {mVec : Fin s → ℕ} (hm : ∀ i, 1 ≤ mVec i)
    (b : G ≃* ∀ i : Fin s, Multiplicative (ZMod (mVec i)))
    {ω : F} (hω : IsPrimitiveRoot ω (∏ i : Fin s, mVec i))
    (l : charCoordSubgroup mVec) (g : G) :
    ((charCoordMulEquiv hm b hω (Multiplicative.ofAdd l) g : Fˣ) : F) =
      ∏ i : Fin s, ω ^ ((l.1 i).val * ((b g i).toAdd).val) := by
  dsimp only [charCoordMulEquiv]; rw [MulEquiv.ofBijective_apply]
  dsimp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]; rw [units_coe_prod]; simp

/-- Value of the character corresponding to `l : charCoordSubgroup mVec` on the basis generator
`b.symm (Pi.mulSingle j (Multiplicative.ofAdd 1))`. -/
theorem charCoordMulEquiv_apply_basisGen {G F : Type*} [CommGroup G] [Field F] {s : ℕ}
    {mVec : Fin s → ℕ} (hm : ∀ i, 1 ≤ mVec i)
    (b : G ≃* ∀ i : Fin s, Multiplicative (ZMod (mVec i)))
    {ω : F} (hω : IsPrimitiveRoot ω (∏ i : Fin s, mVec i))
    (l : charCoordSubgroup mVec) (j : Fin s) :
    ((charCoordMulEquiv hm b hω (Multiplicative.ofAdd l)
      (b.symm (Pi.mulSingle j (Multiplicative.ofAdd 1))) : Fˣ) : F) = ω ^ (l.1 j).val := by
  rw [charCoordMulEquiv_apply]
  exact charFromCoord_apply_basisGen hm b l ω j

/-- Closure of `CommGroup.charCoordSubgroup` under left multiplication by any inverse-transpose
matrix `B`. -/
theorem charCoord_mulVec_mem {G : Type*} [CommGroup G] {s : ℕ} {mVec : Fin s → ℕ}
    {b : G ≃* ∀ i : Fin s, Multiplicative (ZMod (mVec i))} {φ : MulAut G}
    {B : Matrix (Fin s) (Fin s) ℤ} (hB : IsInvAutTransposeMatrix b φ B)
    (l : charCoordSubgroup mVec) :
    (fun i : Fin s ↦ ∑ j : Fin s, (B i j : ℤ) • l.1 j) ∈ charCoordSubgroup mVec := by
  intro i; rw [Finset.smul_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  obtain ⟨k, hk⟩ := isInvAutTransposeMatrix_dvd hB j i
  rw [← mul_smul, hk, mul_comm (mVec j : ℤ) k, mul_smul, l.2 j, smul_zero]

/-- Under `CommGroup.charCoordMulEquiv`, precomposition by `φ.symm` acts on `charCoordSubgroup mVec`
as left multiplication by `B : Matrix (Fin s) (Fin s) ℤ` whenever `IsInvAutTransposeMatrix b φ B`.
-/
theorem charCoordMulEquiv_comp_symm {G F : Type*} [CommGroup G] [Field F] {s : ℕ}
    {mVec : Fin s → ℕ} (hm : ∀ i, 1 ≤ mVec i)
    (b : G ≃* ∀ i : Fin s, Multiplicative (ZMod (mVec i)))
    {ω : F} (hω : IsPrimitiveRoot ω (∏ i : Fin s, mVec i))
    {φ : MulAut G} {B : Matrix (Fin s) (Fin s) ℤ} (hB : IsInvAutTransposeMatrix b φ B)
    (l : charCoordSubgroup mVec) :
    (charCoordMulEquiv hm b hω (Multiplicative.ofAdd l)).comp φ.symm.toMonoidHom =
      charCoordMulEquiv hm b hω
        (Multiplicative.ofAdd ⟨fun i ↦ ∑ j : Fin s, (B i j : ℤ) • l.1 j,
          charCoord_mulVec_mem hB l⟩) := by
  let m := ∏ i : Fin s, mVec i
  have hm_pos : 0 < m := Finset.prod_pos fun i _ ↦ hm i
  have hne : NeZero m := ⟨hm_pos.ne'⟩
  have hω_zpow : ∀ (z : ℤ) (a : ZMod m), (z : ZMod m) = a → ω ^ z = ω ^ a.val := by
    intro z a hza
    have hzdvd : (m : ℤ) ∣ z - (a.val : ℤ) := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_natCast, ZMod.natCast_zmod_val, hza]
    obtain ⟨k, hk⟩ := hzdvd
    have hz : z = (a.val : ℤ) + (m : ℤ) * k := eq_add_of_sub_eq' hk
    have hu : IsUnit ω := hω.isUnit hm_pos.ne'
    calc
      ω ^ z = ω ^ ((a.val : ℤ) + (m : ℤ) * k) := by rw [hz]
      _ = ω ^ (a.val : ℤ) * (ω ^ (m : ℤ)) ^ k := by rw [zpow_add₀ hu.ne_zero, zpow_mul]
      _ = ω ^ (a.val : ℤ) := by rw [zpow_natCast ω m, hω.pow_eq_one, one_zpow, mul_one]
      _ = ω ^ a.val := zpow_natCast ω a.val
  ext g
  conv_lhs => rw [← prod_basisGen_val b hm g]
  conv_rhs => rw [← prod_basisGen_val b hm g]
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_prod, map_prod, map_prod,
    units_coe_prod, units_coe_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [map_pow, map_pow, map_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  congr 1
  have hrhs :
      ((charCoordMulEquiv hm b hω
          (Multiplicative.ofAdd ⟨fun i ↦ ∑ i_1 : Fin s, (B i i_1 : ℤ) • l.1 i_1,
            charCoord_mulVec_mem hB l⟩) (basisGen b j) : Fˣ) : F) =
        ω ^ (∑ i : Fin s, (B j i : ℤ) • l.1 i).val :=
    charCoordMulEquiv_apply_basisGen hm b hω _ j
  rw [hrhs, apply_basisGen_of_isAutMatrix hB j, map_prod, units_coe_prod]
  calc
    ∏ i : Fin s, ((charCoordMulEquiv hm b hω (Multiplicative.ofAdd l)
        (basisGen b i ^ B j i) : Fˣ) : F)
        = ∏ i : Fin s, (ω ^ (l.1 i).val) ^ B j i := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [map_zpow, Units.val_zpow_eq_zpow_val]
          change ((charCoordMulEquiv hm b hω (Multiplicative.ofAdd l)
            (b.symm (Pi.mulSingle i (Multiplicative.ofAdd 1))) : Fˣ) : F) ^ B j i = _
          rw [charCoordMulEquiv_apply_basisGen hm b hω l i]
    _ = ∏ i : Fin s, ω ^ ((B j i : ℤ) • l.1 i).val := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [← zpow_natCast, ← zpow_mul, mul_comm]
          refine hω_zpow _ _ ?_
          rw [Int.cast_mul, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    _ = ω ^ (∑ i : Fin s, ((B j i : ℤ) • l.1 i).val) := by rw [Finset.prod_pow_eq_pow_sum]
    _ = ω ^ (∑ i : Fin s, (B j i : ℤ) • l.1 i).val := by
          rw [← zpow_natCast ω (∑ i : Fin s, ((B j i : ℤ) • l.1 i).val)]
          refine hω_zpow _ _ ?_; simp

/-- Number of solutions `l : charCoordSubgroup mVec` to the character system `(B ^ r - 1) *ᵥ l = 0`.
-/
noncomputable def charSolCount {s : ℕ} (mVec : Fin s → ℕ) (B : Matrix (Fin s) (Fin s) ℤ)
    (r : ℕ) : ℕ :=
  Nat.card {l : charCoordSubgroup mVec //
    ∀ i : Fin s, (∑ j : Fin s, ((B ^ r - 1) i j : ℤ) • l.1 j) = 0}

/-- Definitional unfolding of `CommGroup.charSolCount`. -/
theorem charSolCount_def {s : ℕ} (mVec : Fin s → ℕ) (B : Matrix (Fin s) (Fin s) ℤ) (r : ℕ) :
    charSolCount mVec B r =
      Nat.card {l : charCoordSubgroup mVec //
        ∀ i : Fin s, (∑ j : Fin s, ((B ^ r - 1) i j : ℤ) • l.1 j) = 0} := rfl

/-- For any inverse-transpose matrix `B` of `φ : MulAut G` in a basis `b` with `∀ i, 1 ≤ mVec i`
and a primitive `(∏ i, mVec i)`-th root of unity `ω : F`, `CommGroup.charSolCount mVec B r` equals
`Nat.card {χ : G →* Fˣ // χ.comp ((φ.symm ^ r : MulAut G).toMonoidHom) = χ}`. -/
theorem charSolCount_eq_card_fixedChar {G F : Type*} [CommGroup G] [Field F] {s : ℕ}
    {mVec : Fin s → ℕ} (hm : ∀ i, 1 ≤ mVec i)
    (b : G ≃* ∀ i : Fin s, Multiplicative (ZMod (mVec i)))
    {ω : F} (hω : IsPrimitiveRoot ω (∏ i : Fin s, mVec i))
    {φ : MulAut G} {B : Matrix (Fin s) (Fin s) ℤ} (hB : IsInvAutTransposeMatrix b φ B) (r : ℕ) :
    charSolCount mVec B r =
      Nat.card {χ : G →* Fˣ // χ.comp ((φ.symm ^ r : MulAut G).toMonoidHom) = χ} := by
  have hBr : IsInvAutTransposeMatrix b (φ ^ r) (B ^ r) := isInvAutTransposeMatrix_pow hB r
  let eqv : charCoordSubgroup mVec ≃ (G →* Fˣ) :=
    Multiplicative.ofAdd.trans (charCoordMulEquiv hm b hω).toEquiv
  rw [charSolCount_def]
  refine Nat.card_congr (Equiv.subtypeEquiv eqv fun l ↦ ?_)
  have hsymm : (φ.symm ^ r : MulAut G) = (φ ^ r).symm := by
    rw [← MulAut.inv_def, ← MulAut.inv_def, inv_pow]
  have hcomp :
      (eqv l).comp ((φ.symm ^ r : MulAut G).toMonoidHom) =
        eqv ⟨fun i ↦ ∑ j : Fin s, ((B ^ r) i j : ℤ) • l.1 j, charCoord_mulVec_mem hBr l⟩ := by
    rw [hsymm]; exact charCoordMulEquiv_comp_symm hm b hω hBr l
  rw [hcomp, eqv.apply_eq_iff_eq, Subtype.ext_iff, funext_iff]
  refine forall_congr' fun i ↦ ?_
  have hid : (∑ j : Fin s, ((1 : Matrix (Fin s) (Fin s) ℤ) i j : ℤ) • l.1 j) = l.1 i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Matrix.one_apply_ne (Ne.symm hji)]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hdiff :
      (∑ j : Fin s, ((B ^ r - 1) i j : ℤ) • l.1 j) =
        (∑ j : Fin s, ((B ^ r) i j : ℤ) • l.1 j) - l.1 i := by
    conv_rhs => rw [← hid, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.sub_apply, sub_smul]
  rw [hdiff, sub_eq_zero]

end CharSol

/-! ### Repaired Section 5 counting theorem (Theorem 5.1) -/

section MainTheorem

/-- Burnside–cycle-type counting formula for finite commutative groups: for any finite commutative
group `G`, field `F` containing a primitive `|G|`-th root of unity, `1 ≤ n`, primary cyclic
basis `b : G ≃* ∀ i : Fin s, Multiplicative (ZMod (p i ^ e i))` with prime `p i` and `1 ≤ e i`,
and representing matrices `A φ` for `φ` and `B φ` for `(φ⁻¹)ᵀ`, `(escCount G F n : ℚ)` is given
in terms of `CommGroup.elemSolCount` and `CommGroup.charSolCount`. -/
theorem escCount_finiteCommGroup {G F : Type*} [CommGroup G] [Fintype G] [Field F]
    (hF : ∃ ω : F, IsPrimitiveRoot ω (Fintype.card G)) {n : ℕ} (hn : 1 ≤ n)
    {s : ℕ} {p e : Fin s → ℕ} (hp : ∀ i, (p i).Prime) (he : ∀ i, 1 ≤ e i)
    (b : G ≃* ∀ i : Fin s, Multiplicative (ZMod (p i ^ e i)))
    {A B : MulAut G → Matrix (Fin s) (Fin s) ℤ}
    (hA : ∀ φ, IsAutMatrix b φ (A φ)) (hB : ∀ φ, IsInvAutTransposeMatrix b φ (B φ)) :
    (escCount G F n : ℚ) =
      (1 / (Nat.card (MulAut G) : ℚ)) *
        ∑ᶠ φ : MulAut G,
          ∑ lam : Equiv.Perm.CyclePartition n,
            ∏ i ∈ Finset.Icc 1 n,
              ((elemSolCount (fun j ↦ p j ^ e j) (A φ) i *
                charSolCount (fun j ↦ p j ^ e j) (B φ) i : ℚ) ^ (lam i)) /
                (((lam i).factorial : ℚ) * (i : ℚ) ^ (lam i)) := by
  classical
  let mVec : Fin s → ℕ := fun j ↦ p j ^ e j
  have hm : ∀ i, 1 ≤ mVec i := fun i ↦
    (hp i).one_lt.le.trans (by simpa only [pow_one] using Nat.pow_le_pow_right (hp i).pos (he i))
  have hcard_eq : Fintype.card G = ∏ i : Fin s, mVec i := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr b.toEquiv, Nat.card_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  obtain ⟨ω, hω⟩ := hF
  rw [hcard_eq] at hω
  have hburn := escCount_rat_eq_burnside_double_sum (G := G) (F := F) n
  have hfac_ne : (n.factorial : ℚ) ≠ 0 := by
    have hn_ne : n ≠ 0 := by omega
    rw [← Nat.mul_factorial_pred hn_ne, Nat.cast_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn_ne)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [hburn, div_eq_mul_inv, Nat.cast_mul, one_div]
  calc
    (∑ᶠ φ : MulAut G, ∑ σ : Equiv.Perm (Fin n),
        (Nat.card (MulAction.fixedBy (Group.ESC G F (Fin n)) (φ, σ)) : ℚ)) *
        ((Nat.card (MulAut G) : ℚ) * (n.factorial : ℚ))⁻¹
        = (Nat.card (MulAut G) : ℚ)⁻¹ *
            ((∑ᶠ φ : MulAut G, ∑ σ : Equiv.Perm (Fin n),
              (Nat.card (MulAction.fixedBy (Group.ESC G F (Fin n)) (φ, σ)) : ℚ)) *
              (n.factorial : ℚ)⁻¹) := by rw [_root_.mul_inv_rev]; ring
    _ = (Nat.card (MulAut G) : ℚ)⁻¹ *
          ∑ᶠ φ : MulAut G,
            (∑ σ : Equiv.Perm (Fin n),
              (Nat.card (MulAction.fixedBy (Group.ESC G F (Fin n)) (φ, σ)) : ℚ)) *
              (n.factorial : ℚ)⁻¹ := by rw [finsum_mul]
    _ = _ := by
          refine congrArg (fun x ↦ (Nat.card (MulAut G) : ℚ)⁻¹ * x) ?_
          refine finsum_congr fun φ ↦ ?_
          have hterm :
              (∑ σ : Equiv.Perm (Fin n),
                  (Nat.card (MulAction.fixedBy (Group.ESC G F (Fin n)) (φ, σ)) : ℚ)) =
                ∑ lam : Equiv.Perm.CyclePartition n,
                  (#{σ : Equiv.Perm (Fin n) | Equiv.Perm.cyclePartition σ = lam} : ℚ) *
                    ∏ i ∈ Finset.Icc 1 n,
                      (elemSolCount mVec (A φ) i * charSolCount mVec (B φ) i : ℚ) ^
                        (lam i) := by
            have hpt (σ : Equiv.Perm (Fin n)) :
                (Nat.card (MulAction.fixedBy (Group.ESC G F (Fin n)) (φ, σ)) : ℚ) =
                  ∏ i ∈ Finset.Icc 1 n,
                    (elemSolCount mVec (A φ) i * charSolCount mVec (B φ) i : ℚ) ^
                      (Equiv.Perm.cyclePartition σ i) := by
              rw [card_fixedBy_esc_eq_prod_fullCycleType φ σ]
              push_cast
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              rw [Equiv.Perm.cyclePartition_apply, ← elemSolCount_eq_card_fixedElem hm b (hA φ) i,
                ← charSolCount_eq_card_fixedChar hm b hω (hB φ) i]
            simp_rw [hpt]
            rw [← Finset.sum_fiberwise (Finset.univ : Finset (Equiv.Perm (Fin n)))
              (fun σ ↦ Equiv.Perm.cyclePartition σ)]
            refine Finset.sum_congr rfl fun lam _ ↦ ?_
            rw [Finset.sum_congr rfl fun σ hσ ↦ by
              rw [(Finset.mem_filter.mp hσ).2], Finset.sum_const, nsmul_eq_mul]
          rw [hterm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun lam _ ↦ ?_
          rw [Equiv.Perm.card_filter_cyclePartition, Equiv.Perm.cycleTypeDenom_def]
          push_cast
          calc
            (n.factorial : ℚ) /
                (∏ i ∈ Finset.Icc 1 n, ((lam i).factorial : ℚ) * (i : ℚ) ^ (lam i)) *
                (∏ i ∈ Finset.Icc 1 n,
                  (elemSolCount mVec (A φ) i * charSolCount mVec (B φ) i : ℚ) ^ (lam i)) *
                (n.factorial : ℚ)⁻¹
                = ((n.factorial : ℚ) * (n.factorial : ℚ)⁻¹) *
                    ((∏ i ∈ Finset.Icc 1 n,
                      (elemSolCount mVec (A φ) i * charSolCount mVec (B φ) i : ℚ) ^ (lam i)) /
                      (∏ i ∈ Finset.Icc 1 n,
                        ((lam i).factorial : ℚ) * (i : ℚ) ^ (lam i))) := by
                    ring
            _ = _ := by
                  rw [mul_inv_cancel₀ hfac_ne, one_mul, ← Finset.prod_div_distrib]

/-- Existential basis form of `CommGroup.escCount_finiteCommGroup`, obtained directly from
`CommGroup.exists_mulEquiv_pi_zmod_prime_pow`. -/
theorem escCount_finiteCommGroup_exists_basis {G F : Type*} [CommGroup G] [Fintype G] [Field F]
    (hF : ∃ ω : F, IsPrimitiveRoot ω (Fintype.card G)) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (s : ℕ) (p e : Fin s → ℕ) (b : G ≃* ∀ i : Fin s, Multiplicative (ZMod (p i ^ e i)))
      (A B : MulAut G → Matrix (Fin s) (Fin s) ℤ),
      (∀ i, (p i).Prime) ∧ (∀ i, 1 ≤ e i) ∧
        (∀ φ, IsAutMatrix b φ (A φ)) ∧ (∀ φ, IsInvAutTransposeMatrix b φ (B φ)) ∧
        (escCount G F n : ℚ) =
          (1 / (Nat.card (MulAut G) : ℚ)) *
            ∑ᶠ φ : MulAut G,
              ∑ lam : Equiv.Perm.CyclePartition n,
                ∏ i ∈ Finset.Icc 1 n,
                  ((elemSolCount (fun j ↦ p j ^ e j) (A φ) i *
                    charSolCount (fun j ↦ p j ^ e j) (B φ) i : ℚ) ^ (lam i)) /
                    (((lam i).factorial : ℚ) * (i : ℚ) ^ (lam i)) := by
  obtain ⟨s, p, e, hp, he, ⟨b⟩⟩ := exists_mulEquiv_pi_zmod_prime_pow G
  let A : MulAut G → Matrix (Fin s) (Fin s) ℤ := fun φ ↦ autMatrix b φ
  let B : MulAut G → Matrix (Fin s) (Fin s) ℤ := fun φ ↦ invAutTransposeMatrix b φ
  exact ⟨s, p, e, b, A, B, hp, he, fun φ ↦ isAutMatrix_autMatrix b φ,
    fun φ ↦ isInvAutTransposeMatrix_invAutTransposeMatrix b φ,
    escCount_finiteCommGroup hF hn hp he b (fun φ ↦ isAutMatrix_autMatrix b φ)
      (fun φ ↦ isInvAutTransposeMatrix_invAutTransposeMatrix b φ)⟩

end MainTheorem

/-! ### Section 5 counterexamples and concrete mixed-exponent evaluation -/

section ErratumAndConcrete

/-- Primality fact for `5`, supplying `Field (ZMod 5)`. -/
scoped instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Primality fact for `17`, supplying `Field (ZMod 17)`. -/
scoped instance instFactPrimeSeventeen : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Canonical multiplicative isomorphism from `Multiplicative (ZMod a × ZMod b)` to
`∀ i : Fin 2, Multiplicative (ZMod (![a, b] i))`. -/
def prodZModEquivPi (a b : ℕ) :
    Multiplicative (ZMod a × ZMod b) ≃* ∀ i : Fin 2, Multiplicative (ZMod (![a, b] i)) where
  toFun x i := match i with
    | ⟨0, _⟩ => Multiplicative.ofAdd x.toAdd.1
    | ⟨1, _⟩ => Multiplicative.ofAdd x.toAdd.2
  invFun f := Multiplicative.ofAdd ((f 0).toAdd, (f 1).toAdd)
  left_inv _ := rfl
  right_inv _ := funext fun i ↦ match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  map_mul' _ _ := funext fun i ↦ match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

/-- First coordinate of `CommGroup.prodZModEquivPi a b x`. -/
theorem prodZModEquivPi_apply_zero (a b : ℕ) (x : Multiplicative (ZMod a × ZMod b)) :
    (prodZModEquivPi a b x 0).toAdd = x.toAdd.1 := rfl

/-- Second coordinate of `CommGroup.prodZModEquivPi a b x`. -/
theorem prodZModEquivPi_apply_one (a b : ℕ) (x : Multiplicative (ZMod a × ZMod b)) :
    (prodZModEquivPi a b x 1).toAdd = x.toAdd.2 := rfl

@[simp]
theorem prodZModEquivPi_symm_apply (a b : ℕ)
    (f : ∀ i : Fin 2, Multiplicative (ZMod (![a, b] i))) :
    (prodZModEquivPi a b).symm f = Multiplicative.ofAdd ((f 0).toAdd, (f 1).toAdd) := rfl

private lemma sum_cyclePartition_one (f : Equiv.Perm.CyclePartition 1 → ℚ) :
    (∑ lam : Equiv.Perm.CyclePartition 1, f lam) =
      f (Equiv.Perm.cyclePartition (1 : Equiv.Perm (Fin 1))) := by
  refine Finset.sum_eq_single _ (fun lam _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
  exfalso; apply hne; apply Equiv.Perm.CyclePartition.ext_on_Icc; intro i hi
  rw [Finset.mem_Icc] at hi
  have hi1 : i = 1 := by omega
  subst hi1
  have h1 := lam.sum_mul_apply_eq
  have h2 := (Equiv.Perm.cyclePartition (1 : Equiv.Perm (Fin 1))).sum_mul_apply_eq
  simpa using h1.trans h2.symm

private lemma isPrimitiveRoot_two_zmod_five : IsPrimitiveRoot (2 : ZMod 5) 4 := by
  refine IsPrimitiveRoot.mk_of_lt (2 : ZMod 5) (by decide) (by decide) fun k hk0 hk4 ↦ ?_
  interval_cases k <;> decide

private lemma isPrimitiveRoot_two_zmod_seventeen : IsPrimitiveRoot (2 : ZMod 17) 8 := by
  refine IsPrimitiveRoot.mk_of_lt (2 : ZMod 17) (by decide) (by decide) fun k hk0 hk8 ↦ ?_
  interval_cases k <;> decide

/-- **Erratum 2 (part 1 — invalid character coordinates in `(ZMod m)^s`)**:
on `G = Multiplicative (ZMod 2 × ZMod 2)` over `F = ZMod 5` with primitive `4`-th root of unity
`ω = 2 : ZMod 5`, the tuple `l = ![1, 0] : Fin 2 → ZMod 4` does not define a valid character
`G →* (ZMod 5)ˣ` mapping `ofAdd (1, 0)` to `ω ^ (l 0).val = 2` and `ofAdd (0, 1)` to
`ω ^ (l 1).val = 1`. -/
theorem erratum_sec4_invalid_char :
    let ω : ZMod 5 := 2
    let l : Fin 2 → ZMod 4 := ![1, 0]
    IsPrimitiveRoot ω 4 ∧
      ¬ ∃ χ : Multiplicative (ZMod 2 × ZMod 2) →* (ZMod 5)ˣ,
        (χ (Multiplicative.ofAdd (1, 0)) : ZMod 5) = ω ^ (l 0).val ∧
        (χ (Multiplicative.ofAdd (0, 1)) : ZMod 5) = ω ^ (l 1).val := by
  refine ⟨isPrimitiveRoot_two_zmod_five, ?_⟩; rintro ⟨χ, h1, _⟩
  have hsq : (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2))) ^ 2 = 1 := by decide
  have hpow : (χ (Multiplicative.ofAdd (1, 0)) : ZMod 5) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hsq, map_one, Units.val_one]
  have hval : (2 : ZMod 5) ^ ((![(1 : ZMod 4), 0] : Fin 2 → ZMod 4) 0).val = (2 : ZMod 5) := by
    decide
  rw [h1, hval] at hpow; exact absurd hpow (by decide)

/-- **Erratum 2 (part 2 — dependence on matrix lift in `(ZMod m)^s`)**:
on `G = Multiplicative (ZMod 2 × ZMod 2)` with basis `prodZModEquivPi 2 2` and `φ = 1`, both
`B₁ = 1` and `B₂ = 3 • (1 : Matrix (Fin 2) (Fin 2) ℤ)` satisfy
`CommGroup.IsInvAutTransposeMatrix (prodZModEquivPi 2 2) 1 B`, yet the literal
`(Fin 2 → ZMod 4)` solution count of `(B₁ - 1) X = 0` is `16` whereas that of `(B₂ - 1) X = 0`
is `4`. -/
theorem erratum_sec4_literal_depends_on_lift :
    let b := prodZModEquivPi 2 2
    let B₁ : Matrix (Fin 2) (Fin 2) ℤ := 1
    let B₂ : Matrix (Fin 2) (Fin 2) ℤ := 3 • (1 : Matrix (Fin 2) (Fin 2) ℤ)
    IsInvAutTransposeMatrix b 1 B₁ ∧ IsInvAutTransposeMatrix b 1 B₂ ∧
      Nat.card {l : Fin 2 → ZMod 4 // ∀ i : Fin 2,
        (∑ j : Fin 2, ((B₁ ^ (1 : ℕ) - 1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) • l j) = 0} =
        16 ∧
      Nat.card {l : Fin 2 → ZMod 4 // ∀ i : Fin 2,
        (∑ j : Fin 2, ((B₂ ^ (1 : ℕ) - 1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) • l j) = 0} =
        4 := by
  intro b B₁ B₂; refine ⟨?_, ?_, ?_, ?_⟩
  · intro j i; fin_cases j <;> fin_cases i <;> decide
  · intro j i; fin_cases j <;> fin_cases i <;> decide
  · have htriv :
        {l : Fin 2 → ZMod 4 // ∀ i : Fin 2,
          (∑ j : Fin 2, ((B₁ ^ (1 : ℕ) - 1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) • l j) = 0} ≃
          (Fin 2 → ZMod 4) := Equiv.subtypeUnivEquiv fun l i ↦ by simp [B₁]
    rw [Nat.card_congr htriv, Nat.card_pi]; simp
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hset :
        (Finset.univ.filter fun l : Fin 2 → ZMod 4 ↦ ∀ i : Fin 2,
          (∑ j : Fin 2, ((B₂ ^ (1 : ℕ) - 1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) • l j) = 0) =
        Finset.univ.filter fun l : Fin 2 → ZMod 4 ↦
          (2 : ℤ) • l 0 = 0 ∧ (2 : ℤ) • l 1 = 0 := by
      have hB₂_eq : ∀ i j : Fin 2,
          ((B₂ ^ (1 : ℕ) - 1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) =
            if i = j then 2 else 0 := fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hB₂_eq]
      refine ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1⟩, ?_⟩
      rintro ⟨h0, h1⟩ i; fin_cases i
      · simpa using h0
      · simpa using h1
    rw [hset]; decide

private lemma mulAut_ofAdd_ne_zero {A : Type*} [AddGroup A] (φ : MulAut (Multiplicative A))
    {x : A} (hx : x ≠ 0) : (φ (Multiplicative.ofAdd x)).toAdd ≠ 0 := by
  intro h
  have h1 : φ (Multiplicative.ofAdd x) = φ 1 :=
    Multiplicative.toAdd.injective (by rw [map_one, toAdd_one]; exact h)
  exact hx (congrArg Multiplicative.toAdd (φ.injective h1))

private lemma mulAut_ofAdd_ne {A : Type*} [AddGroup A] (φ : MulAut (Multiplicative A))
    {x y : A} (hxy : x ≠ y) :
    (φ (Multiplicative.ofAdd x)).toAdd ≠ (φ (Multiplicative.ofAdd y)).toAdd := by
  intro h
  exact hxy (congrArg Multiplicative.toAdd (φ.injective (Multiplicative.toAdd.injective h)))

private def kleinTuple : Fin 6 → ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2
  | ⟨0, _⟩ => (1, 0, 0, 1)
  | ⟨1, _⟩ => (0, 1, 1, 0)
  | ⟨2, _⟩ => (1, 1, 0, 1)
  | ⟨3, _⟩ => (1, 0, 1, 1)
  | ⟨4, _⟩ => (0, 1, 1, 1)
  | ⟨5, _⟩ => (1, 1, 1, 0)

private def kleinInvIdx : Fin 6 → Fin 6
  | ⟨4, _⟩ => 5
  | ⟨5, _⟩ => 4
  | k => k

private def kleinFwd (t : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) (p : ZMod 2 × ZMod 2) :
    ZMod 2 × ZMod 2 :=
  (t.1 * p.1 + t.2.1 * p.2, t.2.2.1 * p.1 + t.2.2.2 * p.2)

private def kleinMulAut (k : Fin 6) : MulAut (Multiplicative (ZMod 2 × ZMod 2)) where
  toFun x := Multiplicative.ofAdd (kleinFwd (kleinTuple k) x.toAdd)
  invFun y := Multiplicative.ofAdd (kleinFwd (kleinTuple (kleinInvIdx k)) y.toAdd)
  left_inv x := by
    have hall : ∀ (k : Fin 6) (p : ZMod 2 × ZMod 2),
        kleinFwd (kleinTuple (kleinInvIdx k)) (kleinFwd (kleinTuple k) p) = p := by decide
    exact congrArg Multiplicative.ofAdd (hall k x.toAdd)
  right_inv y := by
    have hall : ∀ (k : Fin 6) (p : ZMod 2 × ZMod 2),
        kleinFwd (kleinTuple k) (kleinFwd (kleinTuple (kleinInvIdx k)) p) = p := by decide
    exact congrArg Multiplicative.ofAdd (hall k y.toAdd)
  map_mul' x y := by
    change Multiplicative.ofAdd (kleinFwd (kleinTuple k) (x.toAdd + y.toAdd)) =
      Multiplicative.ofAdd (kleinFwd (kleinTuple k) x.toAdd + kleinFwd (kleinTuple k) y.toAdd)
    congr 1; ext <;> dsimp [kleinFwd] <;> ring

private def kleinIdx (u v : ZMod 2 × ZMod 2) : Fin 6 :=
  if u = (1, 0) then if v = (0, 1) then 0 else 2
  else if u = (0, 1) then if v = (1, 0) then 1 else 4
  else if v = (0, 1) then 3 else 5

private def mulAutKleinEquiv : MulAut (Multiplicative (ZMod 2 × ZMod 2)) ≃ Fin 6 where
  toFun φ := kleinIdx (φ (Multiplicative.ofAdd (1, 0))).toAdd
    (φ (Multiplicative.ofAdd (0, 1))).toAdd
  invFun := kleinMulAut
  left_inv φ := by
    let u := (φ (Multiplicative.ofAdd (1, 0))).toAdd
    let v := (φ (Multiplicative.ofAdd (0, 1))).toAdd
    have hmatch : ∀ a b : ZMod 2 × ZMod 2, a ≠ 0 → b ≠ 0 → a ≠ b →
        kleinTuple (kleinIdx a b) = (a.1, b.1, a.2, b.2) := by decide
    have hkt := hmatch u v (mulAut_ofAdd_ne_zero φ (by decide))
      (mulAut_ofAdd_ne_zero φ (by decide)) (mulAut_ofAdd_ne φ (by decide))
    have h10 : kleinMulAut (kleinIdx u v) (Multiplicative.ofAdd (1, 0)) =
        φ (Multiplicative.ofAdd (1, 0)) := by
      apply Multiplicative.toAdd.injective
      change kleinFwd (kleinTuple (kleinIdx u v)) (1, 0) = u
      rw [hkt]; simp [kleinFwd]
    have h01 : kleinMulAut (kleinIdx u v) (Multiplicative.ofAdd (0, 1)) =
        φ (Multiplicative.ofAdd (0, 1)) := by
      apply Multiplicative.toAdd.injective
      change kleinFwd (kleinTuple (kleinIdx u v)) (0, 1) = v
      rw [hkt]; simp [kleinFwd]
    apply MulEquiv.ext; intro x
    obtain ⟨a, b, hx⟩ : ∃ a b : ZMod 2, x = Multiplicative.ofAdd (a, b) :=
      ⟨x.toAdd.1, x.toAdd.2, rfl⟩
    subst hx
    have hdecomp : Multiplicative.ofAdd (a, b) =
        Multiplicative.ofAdd (1, 0) ^ a.val * Multiplicative.ofAdd (0, 1) ^ b.val := by
      fin_cases a <;> fin_cases b <;> decide
    change (kleinMulAut (kleinIdx u v)) (Multiplicative.ofAdd (a, b)) =
      φ (Multiplicative.ofAdd (a, b))
    rw [hdecomp, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, h10, h01]
  right_inv k := by fin_cases k <;> decide

private lemma elemSolCount_klein (k : Fin 6) :
    elemSolCount ![2, 2] (autMatrix (prodZModEquivPi 2 2) (kleinMulAut k)) 1 =
      Fintype.card {p : ZMod 2 × ZMod 2 // kleinFwd (kleinTuple k) p = p} := by
  have hm : ∀ i : Fin 2, 1 ≤ (![2, 2] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  rw [elemSolCount_eq_card_fixedElem hm (prodZModEquivPi 2 2) (isAutMatrix_autMatrix _ _) 1,
    pow_one, Nat.card_eq_fintype_card]
  refine Fintype.card_congr (Equiv.subtypeEquiv Multiplicative.toAdd fun x ↦ ?_)
  change (Multiplicative.ofAdd (kleinFwd (kleinTuple k) x.toAdd) = x) ↔ _
  exact ⟨fun h ↦ congrArg Multiplicative.toAdd h, fun h ↦ Multiplicative.toAdd.injective h⟩

private lemma litSolCount_klein_val (k : Fin 6) :
    Nat.card {l : Fin 2 → ZMod 4 // ∀ i : Fin 2,
      (∑ j : Fin 2, ((invAutTransposeMatrix (prodZModEquivPi 2 2) (kleinMulAut k) ^ (1 : ℕ) - 1 :
        Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) • l j) = 0} =
      if k = 0 then 16 else if k = 1 ∨ k = 2 ∨ k = 3 then 4 else 1 := by
  rw [Nat.card_eq_fintype_card]
  let eqv : (Fin 2 → ZMod 4) ≃ ZMod 4 × ZMod 4 :=
    { toFun := fun l ↦ (l 0, l 1)
      invFun := fun p i ↦ match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
      left_inv := fun l ↦ funext fun i ↦ match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      right_inv := fun _ ↦ rfl }
  have hinv : ∀ j i : Fin 2,
      invAutTransposeMatrix (prodZModEquivPi 2 2) (kleinMulAut k) j i =
        (match j, i with
        | ⟨0, _⟩, ⟨0, _⟩ => (kleinTuple (kleinInvIdx k)).1.val
        | ⟨0, _⟩, ⟨1, _⟩ => (kleinTuple (kleinInvIdx k)).2.2.1.val
        | ⟨1, _⟩, ⟨0, _⟩ => (kleinTuple (kleinInvIdx k)).2.1.val
        | ⟨1, _⟩, ⟨1, _⟩ => (kleinTuple (kleinInvIdx k)).2.2.2.val : ℤ) := by
    intro j i; fin_cases k <;> fin_cases j <;> fin_cases i <;> decide
  have hmat (M : Matrix (Fin 2) (Fin 2) ℤ) (l : Fin 2 → ZMod 4) :
      (∀ i : Fin 2,
        (∑ j : Fin 2, ((M ^ (1 : ℕ) - 1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) • l j) = 0) ↔
        (M 0 0 • l 0 + M 0 1 • l 1 = l 0 ∧ M 1 0 • l 0 + M 1 1 • l 1 = l 1) := by
    rw [pow_one, Fin.forall_fin_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero, sub_smul, one_zsmul]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linear_combination h0, by linear_combination h1⟩,
      fun ⟨h0, h1⟩ ↦ ⟨by linear_combination h0, by linear_combination h1⟩⟩
  have hred :
      Fintype.card {l : Fin 2 → ZMod 4 // ∀ i : Fin 2,
        (∑ j : Fin 2, ((invAutTransposeMatrix (prodZModEquivPi 2 2) (kleinMulAut k) ^ (1 : ℕ) -
          1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) • l j) = 0} =
        Fintype.card {p : ZMod 4 × ZMod 4 //
          let t := kleinTuple (kleinInvIdx k)
          ((t.1.val : ℤ) • p.1 + (t.2.2.1.val : ℤ) • p.2 = p.1) ∧
          ((t.2.1.val : ℤ) • p.1 + (t.2.2.2.val : ℤ) • p.2 = p.2)} := by
    refine Fintype.card_congr (Equiv.subtypeEquiv eqv fun l ↦ ?_)
    rw [hmat, hinv 0 0, hinv 0 1, hinv 1 0, hinv 1 1]
    simp [eqv]
  rw [hred]
  fin_cases k <;> simp only [kleinTuple, kleinInvIdx, ZMod.val_zero, ZMod.val_one] <;> decide

/-- **Erratum 2 (part 3 — literal `(ZMod m)^s` Burnside sum disagrees with `escCount`)**:
using canonical `{0, 1}` matrix lifts `autMatrix` and `invAutTransposeMatrix` on
`G = Multiplicative (ZMod 2 × ZMod 2)` over `F = ZMod 5` at `n = 1`, the literal
`(Fin 2 → ZMod 4)` Burnside sum evaluates to `15`, whereas `CommGroup.escCount G (ZMod 5) 1 = 5`.
-/
theorem erratum_sec4_literal_formula_false :
    let G := Multiplicative (ZMod 2 × ZMod 2)
    let b := prodZModEquivPi 2 2
    let A : MulAut G → Matrix (Fin 2) (Fin 2) ℤ := autMatrix b
    let B : MulAut G → Matrix (Fin 2) (Fin 2) ℤ := invAutTransposeMatrix b
    (∀ φ i j, 0 ≤ A φ i j ∧ A φ i j ≤ 1 ∧ 0 ≤ B φ i j ∧ B φ i j ≤ 1) ∧
    (∀ φ, IsAutMatrix b φ (A φ) ∧ IsInvAutTransposeMatrix b φ (B φ)) ∧
    ((1 / (Nat.card (MulAut G) : ℚ)) *
      ∑ᶠ φ : MulAut G,
        ∑ lam : Equiv.Perm.CyclePartition 1,
          ∏ i ∈ Finset.Icc 1 1,
            ((elemSolCount ![2, 2] (A φ) i *
              Nat.card {l : Fin 2 → ZMod 4 //
                ∀ k : Fin 2, (∑ j : Fin 2, ((B φ ^ i - 1) k j : ℤ) • l j) = 0} : ℚ) ^
                (lam i)) /
              (((lam i).factorial : ℚ) * (i : ℚ) ^ (lam i)) = 15) ∧
    escCount G (ZMod 5) 1 = 5 ∧
    (15 : ℚ) ≠ (escCount G (ZMod 5) 1 : ℚ) := by
  intro G b A B
  have hcard_aut : Nat.card (MulAut G) = 6 := by
    rw [Nat.card_congr mulAutKleinEquiv, Nat.card_fin]
  have hF : ∃ ω : ZMod 5, IsPrimitiveRoot ω (Fintype.card G) := by
    refine ⟨2, ?_⟩
    rw [Fintype.card_multiplicative, Fintype.card_prod, ZMod.card]
    simpa using isPrimitiveRoot_two_zmod_five
  have h01 : ∀ φ i j, 0 ≤ A φ i j ∧ A φ i j ≤ 1 ∧ 0 ≤ B φ i j ∧ B φ i j ≤ 1 := by
    intro φ i j
    have hbound {k : Fin 2} (x : ZMod (![2, 2] k)) :
        (0 : ℤ) ≤ (x.cast : ℤ) ∧ (x.cast : ℤ) ≤ 1 := by
      have hne : NeZero (![2, 2] k) := ⟨by fin_cases k <;> decide⟩
      have hk : (![2, 2] : Fin 2 → ℕ) k = 2 := by fin_cases k <;> rfl
      rw [ZMod.cast_eq_val (R := ℤ)]; have hlt : x.val < ![2, 2] k := ZMod.val_lt x; omega
    exact ⟨by dsimp [A, autMatrix]; exact (hbound _).1,
      by dsimp [A, autMatrix]; exact (hbound _).2,
      by dsimp [B, invAutTransposeMatrix]; exact (hbound _).1,
      by dsimp [B, invAutTransposeMatrix]; exact (hbound _).2⟩
  have hrep : ∀ φ, IsAutMatrix b φ (A φ) ∧ IsInvAutTransposeMatrix b φ (B φ) :=
    fun φ ↦ ⟨isAutMatrix_autMatrix b φ, isInvAutTransposeMatrix_invAutTransposeMatrix b φ⟩
  let lam0 := Equiv.Perm.cyclePartition (1 : Equiv.Perm (Fin 1))
  have hlam0 : lam0 1 = 1 := by simpa using lam0.sum_mul_apply_eq
  have hIcc : (Finset.Icc 1 1 : Finset ℕ) = {1} := rfl
  have hfint : Fintype (MulAut G) := Fintype.ofEquiv (Fin 6) mulAutKleinEquiv.symm
  have hlit :
      ((1 / (Nat.card (MulAut G) : ℚ)) *
        ∑ᶠ φ : MulAut G,
          ∑ lam : Equiv.Perm.CyclePartition 1,
            ∏ i ∈ Finset.Icc 1 1,
              ((elemSolCount ![2, 2] (A φ) i *
                Nat.card {l : Fin 2 → ZMod 4 //
                  ∀ k : Fin 2, (∑ j : Fin 2, ((B φ ^ i - 1) k j : ℤ) • l j) = 0} : ℚ) ^
                  (lam i)) /
                (((lam i).factorial : ℚ) * (i : ℚ) ^ (lam i))) = 15 := by
    rw [hcard_aut, finsum_eq_sum_of_fintype, ← Equiv.sum_comp mulAutKleinEquiv.symm]
    have hterm (k : Fin 6) :
        (∑ lam : Equiv.Perm.CyclePartition 1,
          ∏ i ∈ Finset.Icc 1 1,
            ((elemSolCount ![2, 2] (A (mulAutKleinEquiv.symm k)) i *
              Nat.card {l : Fin 2 → ZMod 4 // ∀ m : Fin 2,
                (∑ j : Fin 2, ((B (mulAutKleinEquiv.symm k) ^ i - 1) m j : ℤ) • l j) = 0} : ℚ) ^
                (lam i)) /
              (((lam i).factorial : ℚ) * (i : ℚ) ^ (lam i))) =
          ((Fintype.card {p : ZMod 2 × ZMod 2 // kleinFwd (kleinTuple k) p = p} *
            (if k = 0 then 16 else if k = 1 ∨ k = 2 ∨ k = 3 then 4 else 1) : ℕ) : ℚ) := by
      rw [sum_cyclePartition_one, hIcc, Finset.prod_singleton, hlam0]
      simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one, div_one]
      have hB1 :
          Nat.card {l : Fin 2 → ZMod 4 // ∀ m : Fin 2,
            (∑ j : Fin 2, ((B (mulAutKleinEquiv.symm k) - 1) m j : ℤ) • l j) = 0} =
            if k = 0 then 16 else if k = 1 ∨ k = 2 ∨ k = 3 then 4 else 1 := by
        simpa [B, mulAutKleinEquiv] using litSolCount_klein_val k
      change (elemSolCount ![2, 2] (autMatrix b (kleinMulAut k)) 1 : ℚ) *
          (Nat.card {l : Fin 2 → ZMod 4 // ∀ m : Fin 2,
            (∑ j : Fin 2, ((B (mulAutKleinEquiv.symm k) - 1) m j : ℤ) • l j) = 0} : ℚ) = _
      rw [elemSolCount_klein k, hB1]; push_cast; rfl
    simp_rw [hterm]
    have hsumQ :
        (∑ k : Fin 6,
          ((Fintype.card {p : ZMod 2 × ZMod 2 // kleinFwd (kleinTuple k) p = p} *
            (if k = 0 then 16 else if k = 1 ∨ k = 2 ∨ k = 3 then 4 else 1) : ℕ) : ℚ)) = 90 := by
      exact_mod_cast (by rw [Fin.sum_univ_six]; decide :
        (∑ k : Fin 6, Fintype.card {p : ZMod 2 × ZMod 2 // kleinFwd (kleinTuple k) p = p} *
          (if k = 0 then 16 else if k = 1 ∨ k = 2 ∨ k = 3 then 4 else 1)) = 90)
    rw [hsumQ]; norm_num
  have htrue : escCount G (ZMod 5) 1 = 5 := by
    have hm2 : ∀ i : Fin 2, 1 ≤ (![2, 2] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> decide
    have hburn := escCount_rat_eq_burnside_double_sum (G := G) (F := ZMod 5) 1
    have hrat : (escCount G (ZMod 5) 1 : ℚ) = 5 := by
      rw [hburn, Nat.factorial_one, mul_one, hcard_aut, finsum_eq_sum_of_fintype,
        ← Equiv.sum_comp mulAutKleinEquiv.symm]
      have hterm (k : Fin 6) :
          (∑ σ : Equiv.Perm (Fin 1),
            (Nat.card (MulAction.fixedBy (Group.ESC G (ZMod 5) (Fin 1))
              (mulAutKleinEquiv.symm k, σ)) : ℚ)) =
            ((Fintype.card {p : ZMod 2 × ZMod 2 // kleinFwd (kleinTuple k) p = p} ^ 2 : ℕ) :
              ℚ) := by
        have huniq : ∀ σ : Equiv.Perm (Fin 1), σ = 1 := fun σ ↦ Subsingleton.elim σ 1
        rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 1))
          (fun σ _ hne ↦ absurd (huniq σ) hne) (fun h ↦ absurd (Finset.mem_univ _) h)]
        rw [card_fixedBy_esc_eq_prod_fullCycleType_of_exists_isPrimitiveRoot hF, hIcc,
          Finset.prod_singleton, Equiv.Perm.fullCycleType_one, Multiset.count_replicate,
          ite_eq_left rfl, Fintype.card_fin, mul_one, pow_one]
        have hfix1 :
            Nat.card {g : G // mulAutKleinEquiv.symm k g = g} =
              Nat.card {g : G // (mulAutKleinEquiv.symm k ^ 1) g = g} := by simp
        rw [hfix1, ← elemSolCount_eq_card_fixedElem hm2 b
          (isAutMatrix_autMatrix b (mulAutKleinEquiv.symm k)) 1]
        change ((elemSolCount ![2, 2] (autMatrix b (kleinMulAut k)) 1 : ℕ) : ℚ) ^ 2 = _
        rw [elemSolCount_klein k]; push_cast; rfl
      simp_rw [hterm]
      have hsumQ :
          (∑ k : Fin 6,
            ((Fintype.card {p : ZMod 2 × ZMod 2 // kleinFwd (kleinTuple k) p = p} ^ 2 : ℕ) :
              ℚ)) = 30 := by
        exact_mod_cast (by rw [Fin.sum_univ_six]; decide :
          (∑ k : Fin 6,
            (Fintype.card {p : ZMod 2 × ZMod 2 // kleinFwd (kleinTuple k) p = p}) ^ 2) = 30)
      rw [hsumQ]; norm_num
    exact_mod_cast hrat
  refine ⟨h01, hrep, hlit, htrue, ?_⟩
  rw [htrue]; norm_num

/-! ### Concrete non-degenerate evaluation on `Multiplicative (ZMod 2 × ZMod 4)` over `ZMod 17` -/

private def fwdTwoFour (c b d : ZMod 2) (p : ZMod 2 × ZMod 4) : ZMod 2 × ZMod 4 :=
  (p.1 + b * ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) p.2,
    (p.1.val : ZMod 4) * (2 * (c.val : ZMod 4)) + p.2 * (1 + 2 * (d.val : ZMod 4)))

private def bwdTwoFour (c b d : ZMod 2) (p : ZMod 2 × ZMod 4) : ZMod 2 × ZMod 4 :=
  (p.1 + b * ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) p.2,
    (p.1.val : ZMod 4) * (2 * (c.val : ZMod 4)) +
      p.2 * (1 + 2 * (d.val : ZMod 4) + 2 * (c.val : ZMod 4) * (b.val : ZMod 4)))

private lemma fwdTwoFour_add (c b d : ZMod 2) (p q : ZMod 2 × ZMod 4) :
    fwdTwoFour c b d (p + q) = fwdTwoFour c b d p + fwdTwoFour c b d q := by
  have hlin : ∀ a₁ a₂ k : ZMod 2,
      ((a₁ + a₂).val : ZMod 4) * (2 * (k.val : ZMod 4)) =
        (a₁.val : ZMod 4) * (2 * (k.val : ZMod 4)) +
          (a₂.val : ZMod 4) * (2 * (k.val : ZMod 4)) := by decide
  rcases p with ⟨x1, y1⟩; rcases q with ⟨x2, y2⟩
  ext
  · dsimp [fwdTwoFour]; rw [ZMod.cast_add (by decide : 2 ∣ 4)]; ring
  · dsimp [fwdTwoFour]; rw [hlin x1 x2 c]; ring

private def mulAutTwoFourOfParam (x : ZMod 2 × ZMod 2 × ZMod 2) :
    MulAut (Multiplicative (ZMod 2 × ZMod 4)) where
  toFun g := Multiplicative.ofAdd (fwdTwoFour x.1 x.2.1 x.2.2 g.toAdd)
  invFun g := Multiplicative.ofAdd (bwdTwoFour x.1 x.2.1 x.2.2 g.toAdd)
  left_inv g := by
    have hall : ∀ (c b d : ZMod 2) (p : ZMod 2 × ZMod 4),
        bwdTwoFour c b d (fwdTwoFour c b d p) = p := by decide
    exact congrArg Multiplicative.ofAdd (hall x.1 x.2.1 x.2.2 g.toAdd)
  right_inv g := by
    have hall : ∀ (c b d : ZMod 2) (p : ZMod 2 × ZMod 4),
        fwdTwoFour c b d (bwdTwoFour c b d p) = p := by decide
    exact congrArg Multiplicative.ofAdd (hall x.1 x.2.1 x.2.2 g.toAdd)
  map_mul' g₁ g₂ :=
    congrArg Multiplicative.ofAdd (fwdTwoFour_add x.1 x.2.1 x.2.2 g₁.toAdd g₂.toAdd)

private def mulAutTwoFourEquiv :
    MulAut (Multiplicative (ZMod 2 × ZMod 4)) ≃ ZMod 2 × ZMod 2 × ZMod 2 where
  toFun φ :=
    let u := (φ (Multiplicative.ofAdd (1, 0))).toAdd
    let v := (φ (Multiplicative.ofAdd (0, 1))).toAdd
    (if u.2 = 0 then 0 else 1, v.1, if v.2 = 1 then 0 else 1)
  invFun := mulAutTwoFourOfParam
  left_inv φ := by
    let u := (φ (Multiplicative.ofAdd (1, 0))).toAdd
    let v := (φ (Multiplicative.ofAdd (0, 1))).toAdd
    have hu_double : u + u = 0 := by
      have h0 : (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 4))) ^ 2 = 1 := by decide
      have h1 := congrArg (fun g ↦ (φ g).toAdd) h0
      rw [map_pow, sq, toAdd_mul, map_one, toAdd_one] at h1; exact h1
    have hv_double_ne : v + v ≠ 0 := by
      have h0 : (Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 4))) ^ 2 ≠ 1 := by decide
      intro hv0; apply h0; apply φ.injective; rw [map_pow, sq, map_one]
      exact Multiplicative.toAdd.injective (by simpa [v] using hv0)
    have hu_ne_vv : u ≠ v + v := by
      intro h
      have h1 : φ (Multiplicative.ofAdd (1, 0)) =
          φ (Multiplicative.ofAdd (0, 1) * Multiplicative.ofAdd (0, 1)) :=
        Multiplicative.toAdd.injective (by rw [map_mul, toAdd_mul]; exact h)
      exact absurd (congrArg Multiplicative.toAdd (φ.injective h1)) (by decide)
    have hu_shape : ∀ a : ZMod 2 × ZMod 4, a + a = 0 → a ≠ 0 → a ≠ (0, 2) →
        a = (1, 0) ∨ a = (1, 2) := by decide
    have hv_shape : ∀ b : ZMod 2 × ZMod 4, b + b ≠ 0 → b + b = (0, 2) := by decide
    have hu_eq := hu_shape u hu_double (mulAut_ofAdd_ne_zero φ (by decide))
      (hv_shape v hv_double_ne ▸ hu_ne_vv)
    have hgen1 : mulAutTwoFourOfParam
        (if u.2 = 0 then 0 else 1, v.1, if v.2 = 1 then 0 else 1)
          (Multiplicative.ofAdd (1, 0)) = Multiplicative.ofAdd u := by
      apply congrArg Multiplicative.ofAdd
      change fwdTwoFour (if u.2 = 0 then 0 else 1) v.1 (if v.2 = 1 then 0 else 1) (1, 0) = u
      have hfwd10 : ∀ b d : ZMod 2,
          fwdTwoFour 0 b d (1, 0) = (1, 0) ∧ fwdTwoFour 1 b d (1, 0) = (1, 2) := by decide
      rcases hu_eq with hu10 | hu12
      · rw [hu10]; exact (hfwd10 _ _).1
      · rw [hu12]; exact (hfwd10 _ _).2
    have hgen2 : mulAutTwoFourOfParam
        (if u.2 = 0 then 0 else 1, v.1, if v.2 = 1 then 0 else 1)
          (Multiplicative.ofAdd (0, 1)) = Multiplicative.ofAdd v := by
      apply congrArg Multiplicative.ofAdd
      change fwdTwoFour (if u.2 = 0 then 0 else 1) v.1 (if v.2 = 1 then 0 else 1) (0, 1) = v
      have hv_opts : ∀ b : ZMod 2 × ZMod 4, b + b ≠ 0 →
          b = (0, 1) ∨ b = (0, 3) ∨ b = (1, 1) ∨ b = (1, 3) := by decide
      have hfwd01 : ∀ c : ZMod 2,
          fwdTwoFour c 0 0 (0, 1) = (0, 1) ∧ fwdTwoFour c 0 1 (0, 1) = (0, 3) ∧
          fwdTwoFour c 1 0 (0, 1) = (1, 1) ∧ fwdTwoFour c 1 1 (0, 1) = (1, 3) := by decide
      rcases hv_opts v hv_double_ne with h | h | h | h
      · rw [h]; exact (hfwd01 _).1
      · rw [h]; exact (hfwd01 _).2.1
      · rw [h]; exact (hfwd01 _).2.2.1
      · rw [h]; exact (hfwd01 _).2.2.2
    apply MulEquiv.ext; intro x
    obtain ⟨a, b, hx⟩ : ∃ a : ZMod 2, ∃ b : ZMod 4, x = Multiplicative.ofAdd (a, b) :=
      ⟨x.toAdd.1, x.toAdd.2, rfl⟩
    subst hx
    have hdecomp : Multiplicative.ofAdd (a, b) =
        Multiplicative.ofAdd (1, 0) ^ a.val * Multiplicative.ofAdd (0, 1) ^ b.val := by
      fin_cases a <;> fin_cases b <;> decide
    rw [hdecomp, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, hgen1, hgen2]; rfl
  right_inv x := by rcases x with ⟨c, b, d⟩; fin_cases c <;> fin_cases b <;> fin_cases d <;> decide

/-- Concrete non-degenerate mixed-exponent evaluation of `CommGroup.escCount_finiteCommGroup`:
for `G = Multiplicative (ZMod 2 × ZMod 4)` over `F = ZMod 17` and `n = 1`,
`CommGroup.escCount G (ZMod 17) 1 = 19`. -/
theorem escCount_zmod_two_prod_zmod_four :
    escCount (Multiplicative (ZMod 2 × ZMod 4)) (ZMod 17) 1 = 19 := by
  let G := Multiplicative (ZMod 2 × ZMod 4)
  have hF : ∃ ω : ZMod 17, IsPrimitiveRoot ω (Fintype.card G) := by
    refine ⟨2, ?_⟩
    rw [Fintype.card_multiplicative, Fintype.card_prod, ZMod.card, ZMod.card]
    exact isPrimitiveRoot_two_zmod_seventeen
  let p : Fin 2 → ℕ := fun _ ↦ 2
  let e : Fin 2 → ℕ := ![1, 2]
  let b : G ≃* ∀ i : Fin 2, Multiplicative (ZMod (p i ^ e i)) :=
    { toFun := fun x i ↦ match i with
        | ⟨0, _⟩ => Multiplicative.ofAdd x.toAdd.1
        | ⟨1, _⟩ => Multiplicative.ofAdd x.toAdd.2
      invFun := fun f ↦ Multiplicative.ofAdd ((f 0).toAdd, (f 1).toAdd)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ funext fun i ↦ match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      map_mul' := fun _ _ ↦ funext fun i ↦ match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl }
  have hp : ∀ i : Fin 2, (p i).Prime := fun _ ↦ Nat.prime_two
  have he : ∀ i : Fin 2, 1 ≤ e i := fun i ↦ by fin_cases i <;> decide
  have hm : ∀ i : Fin 2, 1 ≤ p i ^ e i := fun i ↦ Nat.one_le_pow (e i) (p i) (hp i).pos
  have hcard_eq : Fintype.card G = ∏ i : Fin 2, p i ^ e i := by decide
  obtain ⟨ω, hω⟩ := hF
  have hωp : IsPrimitiveRoot ω (∏ i : Fin 2, p i ^ e i) := hcard_eq ▸ hω
  have hmain := escCount_finiteCommGroup (G := G) (F := ZMod 17) ⟨ω, hω⟩ (le_refl 1) hp he b
    (fun φ ↦ isAutMatrix_autMatrix b φ) (fun φ ↦ isInvAutTransposeMatrix_invAutTransposeMatrix b φ)
  have hcard_aut : Nat.card (MulAut G) = 8 := by
    rw [Nat.card_congr mulAutTwoFourEquiv, Nat.card_eq_fintype_card]; decide
  let lam0 := Equiv.Perm.cyclePartition (1 : Equiv.Perm (Fin 1))
  have hlam0 : lam0 1 = 1 := by simpa using lam0.sum_mul_apply_eq
  have hIcc : (Finset.Icc 1 1 : Finset ℕ) = {1} := rfl
  have hsumQ :
      (∑ x : ZMod 2 × ZMod 2 × ZMod 2,
        ((Fintype.card {q : ZMod 2 × ZMod 4 // fwdTwoFour x.1 x.2.1 x.2.2 q = q} ^ 2 : ℕ) : ℚ)) =
        152 := by
    have h2 : ∀ f : ZMod 2 → ℕ, (∑ x : ZMod 2, f x) = f 0 + f 1 := fun f ↦ Fin.sum_univ_two f
    exact_mod_cast (by
      rw [Fintype.sum_prod_type, h2]; simp_rw [Fintype.sum_prod_type, h2]; decide :
      (∑ x : ZMod 2 × ZMod 2 × ZMod 2,
        (Fintype.card {q : ZMod 2 × ZMod 4 // fwdTwoFour x.1 x.2.1 x.2.2 q = q}) ^ 2) = 152)
  have hfint : Fintype (MulAut G) :=
    Fintype.ofEquiv (ZMod 2 × ZMod 2 × ZMod 2) mulAutTwoFourEquiv.symm
  have hrat : (escCount G (ZMod 17) 1 : ℚ) = 19 := by
    rw [hmain, hcard_aut, finsum_eq_sum_of_fintype, ← Equiv.sum_comp mulAutTwoFourEquiv.symm]
    have hterm (x : ZMod 2 × ZMod 2 × ZMod 2) :
        (∑ lam : Equiv.Perm.CyclePartition 1,
          ∏ i ∈ Finset.Icc 1 1,
            ((elemSolCount (fun j ↦ p j ^ e j) (autMatrix b (mulAutTwoFourEquiv.symm x)) i *
              charSolCount (fun j ↦ p j ^ e j)
                (invAutTransposeMatrix b (mulAutTwoFourEquiv.symm x)) i : ℚ) ^ (lam i)) /
              (((lam i).factorial : ℚ) * (i : ℚ) ^ (lam i))) =
          ((Fintype.card {q : ZMod 2 × ZMod 4 // fwdTwoFour x.1 x.2.1 x.2.2 q = q} ^ 2 : ℕ) :
            ℚ) := by
      rw [sum_cyclePartition_one, hIcc, Finset.prod_singleton, hlam0]
      simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one, div_one]
      let φ := mulAutTwoFourEquiv.symm x
      rw [elemSolCount_eq_card_fixedElem hm b (isAutMatrix_autMatrix b φ) 1,
        charSolCount_eq_card_fixedChar hm b hωp
          (isInvAutTransposeMatrix_invAutTransposeMatrix b φ) 1,
        card_fixedChar_eq_card_fixedElem ⟨ω, hω⟩ (φ.symm ^ 1), card_fixedElem_symm_pow φ 1,
        pow_one]
      have hcard_fix :
          Nat.card {g : G // φ g = g} =
            Fintype.card {q : ZMod 2 × ZMod 4 // fwdTwoFour x.1 x.2.1 x.2.2 q = q} := by
        rw [Nat.card_eq_fintype_card]
        refine Fintype.card_congr (Equiv.subtypeEquiv Multiplicative.toAdd fun g ↦ ?_)
        change (Multiplicative.ofAdd (fwdTwoFour x.1 x.2.1 x.2.2 g.toAdd) = g) ↔ _
        exact ⟨fun h ↦ congrArg Multiplicative.toAdd h, fun h ↦ Multiplicative.toAdd.injective h⟩
      rw [← sq]; exact_mod_cast congrArg (· ^ 2) hcard_fix
    simp_rw [hterm, hsumQ]; norm_num
  exact_mod_cast hrat

end ErratumAndConcrete

end CommGroup

end Papers.arxiv_math_0612500

end
