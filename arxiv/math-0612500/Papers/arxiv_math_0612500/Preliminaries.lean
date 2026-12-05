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

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import TauCeti.GroupTheory.Perm.Partition

import Mathlib.GroupTheory.Perm.Centralizer

/-!
# Preliminaries for Element Systems over Finite Commutative Groups

This module formalizes the combinatorial, number-theoretic, and group-action preliminaries used
in the classification of element systems with characters over finite commutative groups
(`arXiv:math/0612500v3`, Section 1).

## Main declarations

All declarations reside in `namespace Papers.arxiv_math_0612500`:

- **Cycle-type multiplicity partitions**:
  `Equiv.Perm.IsCyclePartition`, `Equiv.Perm.isCyclePartition_def`,
  `Equiv.Perm.isCyclePartition_iff`, `Equiv.Perm.CyclePartition`,
  `Equiv.Perm.CyclePartition.ext_on_Icc`, `Equiv.Perm.CyclePartition.toFun_eq_coe`,
  `Equiv.Perm.CyclePartition.mk_apply`, `Equiv.Perm.CyclePartition.apply_eq_zero_of_notMem`,
  `Equiv.Perm.CyclePartition.sum_mul_apply_eq`, `Equiv.Perm.CyclePartition.isCyclePartition`,
  `Equiv.Perm.partitionEquivCyclePartition`,
  `Equiv.Perm.partitionEquivCyclePartition_apply`,
  `Equiv.Perm.partitionEquivCyclePartition_symm_apply_parts`,
  `Equiv.Perm.count_partitionEquivCyclePartition_symm_parts`,
  `Equiv.Perm.cycleTypeDenom`, `Equiv.Perm.cycleTypeDenom_def`,
  `Equiv.Perm.cycleTypeDenom_pos`, `Equiv.Perm.cyclePartition`,
  `Equiv.Perm.cyclePartition_apply`, `Equiv.Perm.cyclePartition_conj`,
  `Equiv.Perm.cyclePartition_eq_iff_isConj`.
- **Cycle-type permutation counts**:
  `Equiv.Perm.card_filter_cyclePartition_mul_cycleTypeDenom`,
  `Equiv.Perm.card_filter_cyclePartition`,
  `Equiv.Perm.card_filter_cyclePartition_eq_div`,
  `Equiv.Perm.sum_inv_cycleTypeDenom_eq_one`,
  `Equiv.Perm.sum_inv_cycleTypeDenom_eq_one_of_pos`.
- **Euler totient identities**:
  `Nat.totient_eq_mul_prod_prime_sub_one_rat`, `Nat.totient_prime_pow_sub`,
  `Nat.sum_totient_divisors_eq`.
- **Burnside's lemma**:
  `MulAction.card_orbitRelQuotient_eq_burnside`.

## Source correspondence

Corresponds to Section 1 (*Preliminaries*) of `main.tex` (`arXiv:math/0612500v3`):
- Lemma 1.1(i): `Equiv.Perm.IsCyclePartition`, `Equiv.Perm.CyclePartition`,
  `Equiv.Perm.partitionEquivCyclePartition`, `Equiv.Perm.cycleTypeDenom`,
  `Equiv.Perm.cyclePartition`, `Equiv.Perm.card_filter_cyclePartition_mul_cycleTypeDenom`,
  `Equiv.Perm.card_filter_cyclePartition`, `Equiv.Perm.card_filter_cyclePartition_eq_div`.
- Lemma 1.1(ii): `Nat.totient_eq_mul_prod_prime_sub_one_rat`,
  `Nat.totient_prime_pow_sub`.
- Lemma 1.1(iii): `Nat.sum_totient_divisors_eq`.
- Lemma 1.1(iv): `Equiv.Perm.sum_inv_cycleTypeDenom_eq_one`,
  `Equiv.Perm.sum_inv_cycleTypeDenom_eq_one_of_pos`.
- Theorem 1.2: `MulAction.card_orbitRelQuotient_eq_burnside`.
-/

@[expose] public section

open scoped Finset Nat

namespace Papers.arxiv_math_0612500

namespace Equiv.Perm

/-! ### Cycle-type multiplicity partitions -/

/-- A multiplicity function `lam : ℕ → ℕ` represents a cycle partition of `n` if it vanishes
outside `Finset.Icc 1 n` and satisfies `∑ i ∈ Finset.Icc 1 n, i * lam i = n`. -/
def IsCyclePartition (n : ℕ) (lam : ℕ → ℕ) : Prop :=
  (∀ i, i ∉ Finset.Icc 1 n → lam i = 0) ∧ ∑ i ∈ Finset.Icc 1 n, i * lam i = n

/-- Definitional unfolding of `Equiv.Perm.IsCyclePartition`. -/
theorem isCyclePartition_def (n : ℕ) (lam : ℕ → ℕ) :
    IsCyclePartition n lam ↔
      (∀ i, i ∉ Finset.Icc 1 n → lam i = 0) ∧ ∑ i ∈ Finset.Icc 1 n, i * lam i = n :=
  Iff.rfl

/-- Characterization of `Equiv.Perm.IsCyclePartition`. -/
@[simp, grind =]
theorem isCyclePartition_iff {n : ℕ} {lam : ℕ → ℕ} :
    IsCyclePartition n lam ↔
      (∀ i, i ∉ Finset.Icc 1 n → lam i = 0) ∧ ∑ i ∈ Finset.Icc 1 n, i * lam i = n :=
  Iff.rfl

/-- A cycle-type multiplicity partition of `n`, recording the multiplicity `toFun i` of cycles
of length `i` for each `i ∈ Finset.Icc 1 n`, with `∑ i ∈ Finset.Icc 1 n, i * toFun i = n`. -/
@[ext]
structure CyclePartition (n : ℕ) where
  /-- The multiplicity of parts of size `i`. -/
  toFun : ℕ → ℕ
  /-- Multiplicities vanish outside `Finset.Icc 1 n`. -/
  eq_zero_of_notMem : ∀ i, i ∉ Finset.Icc 1 n → toFun i = 0
  /-- The weighted sum of multiplicities equals `n`. -/
  sum_mul_eq : ∑ i ∈ Finset.Icc 1 n, i * toFun i = n

/-- Coercion from `Equiv.Perm.CyclePartition n` to multiplicity functions `ℕ → ℕ`. -/
instance (n : ℕ) : FunLike (CyclePartition n) ℕ ℕ where
  coe p := p.toFun
  coe_injective p q h := by
    cases p
    cases q
    congr

namespace CyclePartition

/-- Extensionality for `CyclePartition n` from agreement on `Finset.Icc 1 n`. -/
theorem ext_on_Icc {n : ℕ} {p q : CyclePartition n}
    (h : ∀ i ∈ Finset.Icc 1 n, p i = q i) : p = q := by
  refine DFunLike.coe_injective (funext fun i ↦ ?_)
  by_cases hi : i ∈ Finset.Icc 1 n
  · exact h i hi
  · exact (p.eq_zero_of_notMem i hi).trans (q.eq_zero_of_notMem i hi).symm

/-- Coercing `CyclePartition.toFun` to a function agrees with `DFunLike.coe`. -/
@[simp]
theorem toFun_eq_coe {n : ℕ} (p : CyclePartition n) : p.toFun = p :=
  rfl

/-- Evaluation of a constructed `CyclePartition`. -/
@[simp]
theorem mk_apply {n : ℕ} (f : ℕ → ℕ) (h0 : ∀ i, i ∉ Finset.Icc 1 n → f i = 0)
    (hsum : ∑ i ∈ Finset.Icc 1 n, i * f i = n) (i : ℕ) :
    (⟨f, h0, hsum⟩ : CyclePartition n) i = f i :=
  rfl

/-- A `CyclePartition n` vanishes outside `Finset.Icc 1 n`. -/
theorem apply_eq_zero_of_notMem {n : ℕ} (p : CyclePartition n) {i : ℕ}
    (hi : i ∉ Finset.Icc 1 n) : p i = 0 :=
  p.eq_zero_of_notMem i hi

/-- The weighted sum of multiplicities of a `CyclePartition n` equals `n`. -/
theorem sum_mul_apply_eq {n : ℕ} (p : CyclePartition n) :
    ∑ i ∈ Finset.Icc 1 n, i * p i = n :=
  p.sum_mul_eq

/-- Every `CyclePartition n` satisfies `Equiv.Perm.IsCyclePartition n`. -/
theorem isCyclePartition {n : ℕ} (p : CyclePartition n) : IsCyclePartition n p :=
  ⟨p.eq_zero_of_notMem, p.sum_mul_eq⟩

/-- Decidable equality on `Equiv.Perm.CyclePartition n` via agreement on `Finset.Icc 1 n`. -/
instance (n : ℕ) : DecidableEq (CyclePartition n) := fun p q ↦
  decidable_of_iff (∀ i ∈ Finset.Icc 1 n, p i = q i)
    ⟨fun h ↦ ext_on_Icc h, fun h _ _ ↦ h ▸ rfl⟩

end CyclePartition

private theorem count_sum_replicate {α : Type*} [DecidableEq α] (s : Finset α) (g : α → ℕ)
    (k : α) :
    (∑ i ∈ s, Multiset.replicate (g i) i).count k = if k ∈ s then g k else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.count_add, ih, Multiset.count_replicate]
    by_cases hka : k = a
    · subst hka
      simp [ha]
    · simp [hka, Ne.symm hka]

private theorem sum_sum_replicate (s : Finset ℕ) (g : ℕ → ℕ) :
    (∑ i ∈ s, Multiset.replicate (g i) i).sum = ∑ i ∈ s, i * g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.sum_add, ih,
      Multiset.sum_replicate, smul_eq_mul, mul_comm]

/-- Equivalence between `Nat.Partition n` and `Equiv.Perm.CyclePartition n`, sending a
partition to its multiplicity function and a multiplicity vector to the sum of replicated
parts. -/
def partitionEquivCyclePartition (n : ℕ) : Nat.Partition n ≃ CyclePartition n where
  toFun p :=
    { toFun := fun i ↦ p.parts.count i
      eq_zero_of_notMem := fun i hi ↦ by
        apply Multiset.count_eq_zero_of_notMem
        intro hmem
        exact hi (Finset.mem_Icc.mpr ⟨p.parts_pos hmem, Nat.Partition.le_of_mem_parts hmem⟩)
      sum_mul_eq := by
        have hsub : p.parts.toFinset ⊆ Finset.Icc 1 n := by
          intro i hi
          have hmem := Multiset.mem_toFinset.mp hi
          exact Finset.mem_Icc.mpr ⟨p.parts_pos hmem, Nat.Partition.le_of_mem_parts hmem⟩
        calc
          ∑ i ∈ Finset.Icc 1 n, i * p.parts.count i
              = ∑ i ∈ p.parts.toFinset, i * p.parts.count i := by
                symm
                refine Finset.sum_subset hsub fun i _ hi ↦ ?_
                rw [Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr hi), mul_zero]
          _ = ∑ i ∈ p.parts.toFinset, p.parts.count i * i := by
                refine Finset.sum_congr rfl fun i _ ↦ mul_comm i _
          _ = p.parts.sum := (Finset.sum_multiset_count p.parts).symm
          _ = n := p.parts_sum }
  invFun lam :=
    { parts := ∑ i ∈ Finset.Icc 1 n, Multiset.replicate (lam i) i
      parts_pos := by
        intro k hk
        have hpos : 0 < (∑ i ∈ Finset.Icc 1 n, Multiset.replicate (lam i) i).count k :=
          Multiset.count_pos.mpr hk
        rw [count_sum_replicate] at hpos
        split_ifs at hpos with hkIcc
        · exact (Finset.mem_Icc.mp hkIcc).1
        · exact absurd hpos (lt_irrefl 0)
      parts_sum := by
        rw [sum_sum_replicate]
        exact lam.sum_mul_eq }
  left_inv p := by
    rw [Nat.Partition.ext_iff, Multiset.ext]
    intro i
    dsimp only
    rw [count_sum_replicate]
    split_ifs with hi
    · rfl
    · symm
      apply Multiset.count_eq_zero_of_notMem
      intro hmem
      exact hi (Finset.mem_Icc.mpr ⟨p.parts_pos hmem, Nat.Partition.le_of_mem_parts hmem⟩)
  right_inv lam := by
    refine DFunLike.coe_injective (funext fun i ↦ ?_)
    change (∑ j ∈ Finset.Icc 1 n, Multiset.replicate (lam j) j).count i = lam i
    rw [count_sum_replicate]
    split_ifs with hi
    · rfl
    · exact (lam.eq_zero_of_notMem i hi).symm

/-- Evaluation of `partitionEquivCyclePartition n p` at `i`. -/
@[simp]
theorem partitionEquivCyclePartition_apply (n : ℕ) (p : Nat.Partition n) (i : ℕ) :
    partitionEquivCyclePartition n p i = p.parts.count i :=
  rfl

/-- Parts of the inverse of `partitionEquivCyclePartition n`. -/
@[simp]
theorem partitionEquivCyclePartition_symm_apply_parts (n : ℕ) (lam : CyclePartition n) :
    ((partitionEquivCyclePartition n).symm lam).parts =
      ∑ i ∈ Finset.Icc 1 n, Multiset.replicate (lam i) i :=
  rfl

/-- Multiplicity of `i` in the partition corresponding to `lam : CyclePartition n`. -/
theorem count_partitionEquivCyclePartition_symm_parts (n : ℕ) (lam : CyclePartition n) (i : ℕ) :
    ((partitionEquivCyclePartition n).symm lam).parts.count i = lam i := by
  rw [partitionEquivCyclePartition_symm_apply_parts, count_sum_replicate]
  split_ifs with hi
  · rfl
  · exact (lam.eq_zero_of_notMem i hi).symm

/-- Finiteness of `Equiv.Perm.CyclePartition n` transported from `Nat.Partition n`. -/
noncomputable instance (n : ℕ) : Fintype (CyclePartition n) :=
  Fintype.ofEquiv (Nat.Partition n) (partitionEquivCyclePartition n)

/-- The centralizer-size denominator `∏ i ∈ Finset.Icc 1 n, (lam i)! * i ^ (lam i)`
associated with a cycle-type multiplicity function `lam`. -/
def cycleTypeDenom (n : ℕ) (lam : ℕ → ℕ) : ℕ :=
  ∏ i ∈ Finset.Icc 1 n, (lam i)! * i ^ lam i

/-- Definitional unfolding of `Equiv.Perm.cycleTypeDenom`. -/
theorem cycleTypeDenom_def (n : ℕ) (lam : ℕ → ℕ) :
    cycleTypeDenom n lam = ∏ i ∈ Finset.Icc 1 n, (lam i)! * i ^ lam i :=
  rfl

/-- The denominator `Equiv.Perm.cycleTypeDenom n lam` is always strictly positive. -/
theorem cycleTypeDenom_pos (n : ℕ) (lam : ℕ → ℕ) : 0 < cycleTypeDenom n lam := by
  refine Finset.prod_pos fun i hi ↦ Nat.mul_pos (Nat.factorial_pos _) ?_
  exact Nat.pow_pos (Finset.mem_Icc.mp hi).1

private theorem parts_cast {m n : ℕ} (h : m = n) (p : Nat.Partition m) :
    (h ▸ p).parts = p.parts := by
  subst h
  rfl

/-- The cycle-type multiplicity partition of a permutation `σ : Equiv.Perm (Fin n)`. -/
def cyclePartition {n : ℕ} (σ : Equiv.Perm (Fin n)) : CyclePartition n :=
  partitionEquivCyclePartition n (Fintype.card_fin n ▸ σ.partition)

/-- At any length `i`, `cyclePartition σ i` equals the multiplicity of `i` in
`σ.fullCycleType`. -/
@[simp]
theorem cyclePartition_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : ℕ) :
    cyclePartition σ i = σ.fullCycleType.count i := by
  rw [cyclePartition, partitionEquivCyclePartition_apply, parts_cast (Fintype.card_fin n),
    _root_.Equiv.Perm.fullCycleType_def]

/-- Conjugating a permutation preserves its `cyclePartition`. -/
@[simp]
theorem cyclePartition_conj {n : ℕ} (g σ : Equiv.Perm (Fin n)) :
    cyclePartition (g * σ * g⁻¹) = cyclePartition σ := by
  refine DFunLike.coe_injective (funext fun i ↦ ?_)
  rw [cyclePartition_apply, cyclePartition_apply, _root_.Equiv.Perm.fullCycleType_conj]

/-- Two permutations on `Fin n` are conjugate if and only if they have the same
`cyclePartition`. -/
theorem cyclePartition_eq_iff_isConj {n : ℕ} {σ τ : Equiv.Perm (Fin n)} :
    cyclePartition σ = cyclePartition τ ↔ IsConj σ τ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine _root_.Equiv.Perm.partition_eq_of_isConj.mpr ?_
    have hinj := (partitionEquivCyclePartition n).injective h
    have hparts : σ.partition.parts = τ.partition.parts := by
      have hp := congrArg Nat.Partition.parts hinj
      rwa [parts_cast (Fintype.card_fin n), parts_cast (Fintype.card_fin n)] at hp
    exact Nat.Partition.ext hparts
  · rw [cyclePartition, cyclePartition, _root_.Equiv.Perm.partition_eq_of_isConj.mp h]

/-! ### Cycle-type counting and cycle-partition denominator sum -/

private theorem filter_not_two_le_parts {n : ℕ} (p : Nat.Partition n) :
    p.parts.filter (¬2 ≤ ·) = Multiset.replicate (p.parts.count 1) 1 := by
  have hcard : p.parts.filter (¬2 ≤ ·) = Multiset.replicate (p.parts.filter (¬2 ≤ ·)).card 1 :=
    Multiset.eq_replicate_card.mpr fun x hx ↦ by
      have hx1 := p.parts_pos (Multiset.mem_filter.mp hx).1
      have hx2 := (Multiset.mem_filter.mp hx).2
      omega
  have hsplit : p.parts = p.parts.filter (2 ≤ ·) + p.parts.filter (¬2 ≤ ·) :=
    (Multiset.filter_add_not (2 ≤ ·) p.parts).symm
  have hcnt : p.parts.count 1 = (p.parts.filter (¬2 ≤ ·)).card := by
    have h1 := congrArg (Multiset.count 1) hsplit
    rw [Multiset.count_add, Multiset.count_filter_of_neg (by omega), zero_add] at h1
    conv_rhs at h1 => rw [hcard, Multiset.count_replicate_self]
    exact h1
  rwa [← hcnt] at hcard

private theorem cyclePartition_eq_iff_cycleType_eq {n : ℕ} (σ : Equiv.Perm (Fin n))
    (lam : CyclePartition n) :
    cyclePartition σ = lam ↔
      σ.cycleType = ((partitionEquivCyclePartition n).symm lam).parts.filter (2 ≤ ·) := by
  let p := (partitionEquivCyclePartition n).symm lam
  have hiff : cyclePartition σ = lam ↔ σ.partition.parts = p.parts := by
    constructor
    · intro h
      have hlam : partitionEquivCyclePartition n (Fintype.card_fin n ▸ σ.partition) = lam := h
      have hp := congrArg Nat.Partition.parts
        ((partitionEquivCyclePartition n).eq_symm_apply.mpr hlam)
      rwa [parts_cast (Fintype.card_fin n)] at hp
    · intro h
      have hcast : (Fintype.card_fin n ▸ σ.partition) = p := by
        rw [Nat.Partition.ext_iff, parts_cast (Fintype.card_fin n)]
        exact h
      exact (partitionEquivCyclePartition n).eq_symm_apply.mp hcast
  rw [hiff]
  constructor
  · intro h
    rw [← _root_.Equiv.Perm.filter_parts_partition_eq_cycleType, h]
  · intro h
    rw [_root_.Equiv.Perm.parts_partition, h]
    have hsplit : p.parts = p.parts.filter (2 ≤ ·) + p.parts.filter (¬2 ≤ ·) :=
      (Multiset.filter_add_not (2 ≤ ·) p.parts).symm
    have hones := filter_not_two_le_parts p
    have hsum : (p.parts.filter (2 ≤ ·)).sum + p.parts.count 1 = n := by
      have hsum0 := p.parts_sum
      conv_lhs at hsum0 => rw [hsplit, hones]
      simpa [Multiset.sum_add, Multiset.sum_replicate] using hsum0
    have hcard : Fintype.card (Fin n) - σ.support.card = p.parts.count 1 := by
      rw [Fintype.card_fin, ← _root_.Equiv.Perm.sum_cycleType, h]
      dsimp only [p] at hsum ⊢
      omega
    rw [hcard, ← hones, ← hsplit]

private theorem denom_eq_cycleTypeDenom (n : ℕ) (lam : CyclePartition n) :
    let m := ((partitionEquivCyclePartition n).symm lam).parts.filter (2 ≤ ·)
    (Fintype.card (Fin n) - m.sum)! * m.prod * (∏ k ∈ m.toFinset, (m.count k)!) =
      cycleTypeDenom n lam := by
  classical
  intro m
  let p := (partitionEquivCyclePartition n).symm lam
  change (Fintype.card (Fin n) - m.sum)! * m.prod * (∏ k ∈ m.toFinset, (m.count k)!) =
    cycleTypeDenom n lam
  have hp_parts : p.parts = m + p.parts.filter (¬2 ≤ ·) :=
    (Multiset.filter_add_not (2 ≤ ·) p.parts).symm
  have hones := filter_not_two_le_parts p
  have hsum_split : m.sum + p.parts.count 1 = n := by
    have h0 := p.parts_sum
    conv_lhs at h0 => rw [hp_parts, hones]
    simpa [Multiset.sum_add, Multiset.sum_replicate] using h0
  have hdiff : Fintype.card (Fin n) - m.sum = lam 1 := by
    rw [Fintype.card_fin]
    have hcnt1 : p.parts.count 1 = lam 1 := count_partitionEquivCyclePartition_symm_parts n lam 1
    omega
  rw [hdiff]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hm0 : m = 0 := by simp [m]
    have hlam1 : lam 1 = 0 := lam.eq_zero_of_notMem 1 (by simp)
    simp [hm0, hlam1, cycleTypeDenom]
  · have h1mem : (1 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
    have hm_sub : m.toFinset ⊆ (Finset.Icc 1 n).erase 1 := by
      intro k hk
      rw [Multiset.mem_toFinset] at hk
      obtain ⟨hk1, hk2⟩ := Multiset.mem_filter.mp hk
      rw [Finset.mem_erase, Finset.mem_Icc]
      exact ⟨by omega, p.parts_pos hk1, Nat.Partition.le_of_mem_parts hk1⟩
    have hm_count : ∀ k ∈ (Finset.Icc 1 n).erase 1, m.count k = lam k := by
      intro k hk
      have hk2 : 2 ≤ k := by
        rw [Finset.mem_erase, Finset.mem_Icc] at hk
        omega
      rw [Multiset.count_filter_of_pos hk2]
      exact count_partitionEquivCyclePartition_symm_parts n lam k
    have hm_prod : m.prod = ∏ k ∈ (Finset.Icc 1 n).erase 1, k ^ lam k := by
      rw [Finset.prod_multiset_count_of_subset m ((Finset.Icc 1 n).erase 1) hm_sub]
      exact Finset.prod_congr rfl fun k hk ↦ by rw [hm_count k hk]
    have hm_fac : ∏ k ∈ m.toFinset, (m.count k)! =
        ∏ k ∈ (Finset.Icc 1 n).erase 1, (lam k)! := by
      have heq : ∏ k ∈ m.toFinset, (m.count k)! =
          ∏ k ∈ (Finset.Icc 1 n).erase 1, (m.count k)! := by
        refine Finset.prod_subset hm_sub fun k _ hk ↦ ?_
        rw [Multiset.mem_toFinset] at hk
        rw [Multiset.count_eq_zero_of_notMem hk, Nat.factorial_zero]
      rw [heq]
      exact Finset.prod_congr rfl fun k hk ↦ by rw [hm_count k hk]
    rw [hm_prod, hm_fac, cycleTypeDenom, ← Finset.mul_prod_erase (Finset.Icc 1 n) _ h1mem]
    rw [one_pow, mul_one, mul_assoc, mul_comm (∏ k ∈ (Finset.Icc 1 n).erase 1, k ^ lam k),
      ← Finset.prod_mul_distrib]

/-- Multiplicative form of the cycle-type permutation count: the number of permutations in
`Equiv.Perm (Fin n)` with cycle partition `lam` multiplied by `Equiv.Perm.cycleTypeDenom n lam`
equals `n !`. -/
theorem card_filter_cyclePartition_mul_cycleTypeDenom (n : ℕ) (lam : CyclePartition n) :
    #{σ : Equiv.Perm (Fin n) | cyclePartition σ = lam} * cycleTypeDenom n lam = n ! := by
  classical
  let m := ((partitionEquivCyclePartition n).symm lam).parts.filter (2 ≤ ·)
  have hfilter : #{σ : Equiv.Perm (Fin n) | cyclePartition σ = lam} =
      #{σ : Equiv.Perm (Fin n) | σ.cycleType = m} := by
    congr 1
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact cyclePartition_eq_iff_cycleType_eq σ lam
  have hm_le : m.sum ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin, ← ((partitionEquivCyclePartition n).symm lam).parts_sum]
    obtain ⟨k, hk⟩ := Multiset.le_iff_exists_add.mp (Multiset.filter_le (2 ≤ ·)
      ((partitionEquivCyclePartition n).symm lam).parts)
    rw [hk, Multiset.sum_add]
    exact Nat.le_add_right _ _
  have hm_two : ∀ a ∈ m, 2 ≤ a := fun a ha ↦ (Multiset.mem_filter.mp ha).2
  have hmul := _root_.Equiv.Perm.card_of_cycleType_mul_eq (Fin n) m
  split_ifs at hmul with hcond
  · rw [Fintype.card_fin] at hmul
    rw [hfilter, ← denom_eq_cycleTypeDenom n lam, Fintype.card_fin]
    exact hmul
  · exact absurd ⟨hm_le, hm_two⟩ hcond

/-- Rational division form of the cycle-type permutation count: the number of permutations in
`Equiv.Perm (Fin n)` with cycle partition `lam` equals `n ! / cycleTypeDenom n lam` in `ℚ`. -/
theorem card_filter_cyclePartition (n : ℕ) (lam : CyclePartition n) :
    (#{σ : Equiv.Perm (Fin n) | cyclePartition σ = lam} : ℚ) =
      (n ! : ℚ) / (cycleTypeDenom n lam : ℚ) := by
  have hden : (cycleTypeDenom n lam : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (cycleTypeDenom_pos n lam).ne'
  refine eq_div_of_mul_eq hden ?_
  exact_mod_cast card_filter_cyclePartition_mul_cycleTypeDenom n lam

/-- Natural number division form of the cycle-type permutation count: the number of permutations
in `Equiv.Perm (Fin n)` with cycle partition `lam` equals `n ! / cycleTypeDenom n lam` in `ℕ`. -/
theorem card_filter_cyclePartition_eq_div (n : ℕ) (lam : CyclePartition n) :
    #{σ : Equiv.Perm (Fin n) | cyclePartition σ = lam} = n ! / cycleTypeDenom n lam :=
  (Nat.div_eq_of_eq_mul_left (cycleTypeDenom_pos n lam)
    (card_filter_cyclePartition_mul_cycleTypeDenom n lam).symm).symm

private theorem factorial_eq_factorial_mul_sum_inv_cycleTypeDenom (n : ℕ) :
    (n ! : ℚ) =
      (n ! : ℚ) * ∑ lam : CyclePartition n, (1 : ℚ) / (cycleTypeDenom n lam : ℚ) := by
  classical
  have hcard :
      n ! = ∑ lam : CyclePartition n, #{σ : Equiv.Perm (Fin n) | cyclePartition σ = lam} := by
    calc
      n ! = Fintype.card (Equiv.Perm (Fin n)) := by rw [Fintype.card_perm, Fintype.card_fin]
      _ = (Finset.univ : Finset (Equiv.Perm (Fin n))).card := (Finset.card_univ).symm
      _ = ∑ lam ∈ (Finset.univ : Finset (CyclePartition n)),
            #{σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))) | cyclePartition σ = lam} := by
            refine Finset.card_eq_sum_card_fiberwise fun σ _ ↦ Finset.mem_univ _
      _ = ∑ lam : CyclePartition n, #{σ : Equiv.Perm (Fin n) | cyclePartition σ = lam} := rfl
  have hrat : (n ! : ℚ) =
      ∑ lam : CyclePartition n, (#{σ : Equiv.Perm (Fin n) | cyclePartition σ = lam} : ℚ) := by
    exact_mod_cast hcard
  nth_rw 1 [hrat]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [card_filter_cyclePartition n lam, div_eq_mul_one_div]

/-- Summing `(1 : ℚ) / cycleTypeDenom n lam` over all cycle partitions `lam` of `n` equals `1`. -/
theorem sum_inv_cycleTypeDenom_eq_one (n : ℕ) :
    ∑ lam : CyclePartition n, (1 : ℚ) / (cycleTypeDenom n lam : ℚ) = 1 := by
  have hfac : (n ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h := factorial_eq_factorial_mul_sum_inv_cycleTypeDenom n
  apply mul_left_cancel₀ hfac
  rw [mul_one, ← h]

/-- For `0 < n`, summing `(1 : ℚ) / cycleTypeDenom n lam` over all cycle partitions `lam` of `n`
equals `1`. -/
theorem sum_inv_cycleTypeDenom_eq_one_of_pos {n : ℕ} (hn : 0 < n) :
    ∑ lam : CyclePartition n, (1 : ℚ) / (cycleTypeDenom n lam : ℚ) = 1 := by
  have hfac : (n ! : ℚ) = (n : ℚ) * ((n - 1)! : ℚ) := by
    exact_mod_cast (Nat.mul_factorial_pred hn.ne').symm
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpred : ((n - 1)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
  have h := factorial_eq_factorial_mul_sum_inv_cycleTypeDenom n
  rw [hfac] at h
  apply mul_left_cancel₀ (mul_ne_zero hnQ hpred)
  rw [mul_one, ← h]

end Equiv.Perm

namespace Nat

/-! ### Euler totient identities -/

private theorem primeFactors_prod_prime_pow (s : Finset ℕ) (p e : ℕ → ℕ)
    (hp : ∀ i ∈ s, (p i).Prime) (he : ∀ i ∈ s, 0 < e i) :
    (∏ i ∈ s, p i ^ e i).primeFactors = s.image p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hpa : (p a).Prime := hp a (Finset.mem_insert_self a s)
    have hea : 0 < e a := he a (Finset.mem_insert_self a s)
    have hpow : p a ^ e a ≠ 0 := pow_ne_zero _ hpa.ne_zero
    have hprod : (∏ i ∈ s, p i ^ e i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦
        pow_ne_zero _ (hp i (Finset.mem_insert_of_mem hi)).ne_zero
    rw [Finset.prod_insert ha, Nat.primeFactors_mul hpow hprod,
      Nat.primeFactors_prime_pow hea.ne' hpa,
      ih (fun i hi ↦ hp i (Finset.mem_insert_of_mem hi))
         (fun i hi ↦ he i (Finset.mem_insert_of_mem hi)),
      Finset.image_insert, Finset.insert_eq]

/-- Euler's product formula for a prime-power factorization: if
`n = ∏ i ∈ Finset.range s, p i ^ e i` where `p` takes pairwise distinct prime values on
`Finset.range s` and every exponent `e i` is positive, then
`(n.totient : ℚ) = (n : ℚ) * ∏ i ∈ Finset.range s, (1 - 1 / (p i : ℚ))`. -/
theorem totient_eq_mul_prod_prime_sub_one_rat {n s : ℕ} {p e : ℕ → ℕ}
    (hn : n = ∏ i ∈ Finset.range s, p i ^ e i)
    (hp : ∀ i < s, (p i).Prime)
    (hp_inj : ∀ i < s, ∀ j < s, i ≠ j → p i ≠ p j)
    (he : ∀ i < s, 0 < e i) :
    (n.totient : ℚ) = (n : ℚ) * ∏ i ∈ Finset.range s, (1 - 1 / (p i : ℚ)) := by
  rw [Nat.totient_eq_mul_prod_factors]
  congr 1
  have hpf : n.primeFactors = (Finset.range s).image p := by
    rw [hn]
    exact primeFactors_prod_prime_pow (Finset.range s) p e
      (fun i hi ↦ hp i (Finset.mem_range.mp hi))
      (fun i hi ↦ he i (Finset.mem_range.mp hi))
  have hinj : Set.InjOn p (Finset.range s) := by
    intro i hi j hj hpij
    by_contra hne
    exact hp_inj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hne hpij
  rw [hpf, Finset.prod_image hinj]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [one_div]

/-- For a prime `p` and `0 < e`, `(p ^ e).totient = p ^ e - p ^ (e - 1)`. -/
theorem totient_prime_pow_sub {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    (p ^ e).totient = p ^ e - p ^ (e - 1) := by
  rw [Nat.totient_prime_pow hp he, Nat.mul_sub_left_distrib, mul_one, ← Nat.pow_succ,
    Nat.succ_eq_add_one, Nat.sub_add_cancel he]

/-- For any positive integer `n`, the sum of `d.totient` over all divisors `d` of `n` equals
`n`. -/
theorem sum_totient_divisors_eq {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, d.totient = n := by
  rw [← Nat.sum_div_divisors n Nat.totient]
  have hfib : n = ∑ d ∈ n.divisors, #{k ∈ Finset.range n | n.gcd k = d} := by
    nth_rw 1 [← Finset.card_range n]
    exact Finset.card_eq_sum_card_fiberwise fun k _ ↦
      Nat.mem_divisors.2 ⟨Nat.gcd_dvd_left n k, hn.ne'⟩
  nth_rw 3 [hfib]
  exact Finset.sum_congr rfl fun d hd ↦ Nat.totient_div_of_dvd (Nat.dvd_of_mem_divisors hd)

end Nat

namespace MulAction

/-! ### Burnside's lemma -/

/-- **Burnside's lemma**: for a finite group `G` acting on a finite type `Ω`, the number of
orbits equals `(∑ g : G, |fixedBy Ω g|) / |G|` over `ℚ`. -/
theorem card_orbitRelQuotient_eq_burnside {G Ω : Type*} [Group G] [Fintype G]
    [MulAction G Ω] [Finite Ω] :
    (Nat.card (MulAction.orbitRel.Quotient G Ω) : ℚ) =
      (∑ g : G, (Nat.card (MulAction.fixedBy Ω g) : ℚ)) / (Fintype.card G : ℚ) := by
  classical
  have : Fintype Ω := Fintype.ofFinite Ω
  have : Fintype (MulAction.orbitRel.Quotient G Ω) := Fintype.ofFinite _
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G Ω
  have hburnQ :
      (∑ g : G, (Fintype.card (MulAction.fixedBy Ω g) : ℚ)) =
        (Fintype.card (MulAction.orbitRel.Quotient G Ω) : ℚ) * (Fintype.card G : ℚ) := by
    exact_mod_cast hburn
  have hG : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  symm
  refine div_eq_of_eq_mul hG ?_
  simp_rw [Nat.card_eq_fintype_card]
  exact hburnQ

end MulAction

end Papers.arxiv_math_0612500

end
