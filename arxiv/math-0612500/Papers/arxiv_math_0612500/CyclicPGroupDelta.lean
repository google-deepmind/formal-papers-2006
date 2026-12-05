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

public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import TauCeti.RingTheory.ZMod.UnitsTwoPow

import TauCeti.Data.ZMod.OrderOf
import TauCeti.Data.ZMod.Units

/-!
# Multiplicative Order Vectors Modulo Prime Powers

Formalization of Definition 2.1, Lemma 2.2, and Lemma 2.3 (together with its Remark,
counterexamples,
repaired fiber counts, and exact `(d, k)`-bucket partition of `(ZMod (2 ^ e))ˣ`) from Section 2
(*Cycle `p`-group*) of Junqin Li, Shouchuan Zhang, Hengtai Wang, and Min Wu,
*Classification of Element Systems over Finite Commutative Groups* (`arXiv:math/0612500v3`,
`main.tex`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_math_0612500`:

- **Order vectors (Definition 2.1)**:
  - `ZMod.deltaOrder`, `ZMod.deltaOrder_def`, `ZMod.deltaOrder_cast_unit`,
    `ZMod.deltaOrder_eq_of_mul_eq_one`, `ZMod.deltaOrder_inv_of_isUnit`,
    `ZMod.deltaOrder_units_inv`, `ZMod.deltaOrder_unitsMap`, `ZMod.deltaOrder_unitsMap_inv`
  - `ZMod.vecDelta`, `ZMod.vecDelta_def`, `ZMod.vecDelta_apply`,
    `ZMod.vecDelta_eq_of_mul_eq_one`, `ZMod.vecDelta_inv_of_isUnit`
  - `ZMod.vecDeltaUnit`, `ZMod.vecDeltaUnit_def`, `ZMod.vecDeltaUnit_apply`,
    `ZMod.vecDeltaUnit_intCast`, `ZMod.vecDeltaUnit_unitOfIsCoprime`, `ZMod.vecDeltaUnit_inv`,
    `ZMod.vecDeltaUnit_last`
- **Generators of prime-power unit groups (Lemma 2.2)**:
  - `ZMod.exists_common_primitive_root_prime_pow`,
    `ZMod.exists_common_primitive_root_prime_pow_zpowers`
  - `ZMod.unitsTwoPowMulEquiv`, `ZMod.unitsTwoPowMulEquiv_apply`,
    `ZMod.unitsTwoPowMulEquiv_neg_one`, `ZMod.unitsTwoPowMulEquiv_unitFive`,
    `ZMod.unitsTwoPowMulEquiv_symm_apply`, `ZMod.unitsTwoPowMulEquiv_symm_ofAdd_natCast`,
    `ZMod.unitsTwoPowEquiv_five_neg_one`
- **Additive orders in `ZMod m` and odd/small prime-power fibers (Lemma 2.3(i)–(ii))**:
  - `ZMod.card_addOrderOf_eq_totient`
  - `ZMod.vecDeltaKD`, `ZMod.vecDeltaKD_def`, `ZMod.vecDeltaKD_apply`, `ZMod.vecDeltaKD_last`
  - `ZMod.exists_vecDeltaUnit_eq_vecDeltaKD`, `ZMod.vecDeltaUnit_eq_vecDeltaKD_iff_orderOf_eq`,
    `ZMod.card_vecDeltaUnit_eq_vecDeltaKD`
- **Two-power fibers, Remark, counterexamples, and bucket partition (Lemma 2.3(iii))**:
  - `ZMod.vecDeltaTwoKD`, `ZMod.vecDeltaTwoKD_def`, `ZMod.vecDeltaTwoKD_apply`,
    `ZMod.vecDeltaTwoKD_pred_two`, `ZMod.vecDeltaTwoKD_e_one`
  - `ZMod.twoPowUnitDeltaBucket`, `ZMod.twoPowUnitDeltaBucket_def`,
    `ZMod.mem_twoPowUnitDeltaBucket_iff`, `ZMod.twoPowUnitDeltaBucket_pairwiseDisjoint`,
    `ZMod.biUnion_twoPowUnitDeltaBucket`, `ZMod.biUnion_biUnion_twoPowUnitDeltaBucket`,
    `ZMod.sum_twoPowUnitDeltaBucket`, `ZMod.card_twoPowUnitDeltaBucket`,
    `ZMod.vecDeltaUnit_eq_of_mem_twoPowUnitDeltaBucket`
  - `ZMod.exists_vecDeltaUnit_two_eq_vecDeltaTwoKD`
  - `ZMod.erratum_lemma1_4_iii_fiber_two_e`, `ZMod.erratum_lemma1_4_iii_fiber_two_pred`
  - `ZMod.card_vecDeltaUnit_two_eq_vecDeltaTwoKD`

## Source correspondence

- `main.tex` (Section 2, *Cycle `p`-group*):
  - Definition 2.1 and Remark: `ZMod.deltaOrder`, `ZMod.vecDelta`, `ZMod.vecDeltaUnit`,
    `ZMod.vecDeltaUnit_intCast`, `ZMod.vecDeltaUnit_inv`, `ZMod.deltaOrder_units_inv`.
  - Lemma 2.2: `ZMod.exists_common_primitive_root_prime_pow`,
    `ZMod.exists_common_primitive_root_prime_pow_zpowers`, `ZMod.unitsTwoPowEquiv_five_neg_one`.
  - Lemma 2.3(i): `ZMod.card_addOrderOf_eq_totient`.
  - Lemma 2.3(ii) and Eq. (2.1): `ZMod.vecDeltaKD`,
    `ZMod.exists_vecDeltaUnit_eq_vecDeltaKD`, `ZMod.card_vecDeltaUnit_eq_vecDeltaKD`.
  - Lemma 2.3(iii) and Remark: `ZMod.vecDeltaTwoKD`,
    `ZMod.exists_vecDeltaUnit_two_eq_vecDeltaTwoKD`, `ZMod.vecDeltaTwoKD_pred_two`,
    `ZMod.vecDeltaTwoKD_e_one`, `ZMod.twoPowUnitDeltaBucket`,
    `ZMod.card_vecDeltaUnit_two_eq_vecDeltaTwoKD`.

## Formalization notes

- **Statement discrepancy in Lemma 2.3(iii)**: for `p = 2` and `e ≥ 3`, the converse statement of
  Lemma 2.3(iii) asserts that for every `d ∈ {1, 2}` and `2 ≤ k ≤ e`, there are exactly
  `φ(2^(e - k))` units `u ∈ (ℤ/2^e ℤ)ˣ` with `vecDeltaUnit u = vecDeltaTwoKD e k d`. However, as
  observed in the paper's Remark following Lemma 2.3,
  `vecDeltaTwoKD e (e - 1) 2 = vecDeltaTwoKD e e 2 = (1, 2, ..., 2)`, so the disjoint
  `(d, k)`-buckets for `(2, e - 1)` and `(2, e)` (each of size `1`) share the same order vector.
  Consequently the fiber has cardinality `2` rather than `Nat.totient (2 ^ (e - k)) = 1` for
  `d = 2` and `k ∈ {e - 1, e}` (`ZMod.erratum_lemma1_4_iii_fiber_two_e`,
  `ZMod.erratum_lemma1_4_iii_fiber_two_pred`). The repaired count is given in
  `ZMod.card_vecDeltaUnit_two_eq_vecDeltaTwoKD`, and the underlying disjoint `(d, k)`-partition of
  `(ZMod (2 ^ e))ˣ` with exact bucket sizes `Nat.totient (2 ^ (e - k))` is provided by
  `ZMod.twoPowUnitDeltaBucket`.
-/

@[expose] public section

namespace Papers.arxiv_math_0612500

namespace ZMod

section DefinitionOneOne

private lemma unitsMap_neg_one {m n : ℕ} (h : n ∣ m) :
    ZMod.unitsMap h (-1) = -1 := by
  rw [ZMod.unitsMap_def, Units.map_neg_one]

/-- The multiplicative order of an integer `i` modulo `p ^ s`. -/
noncomputable def deltaOrder (p s : ℕ) (i : ℤ) : ℕ :=
  orderOf (i : ZMod (p ^ s))

/-- Definitional unfolding of `ZMod.deltaOrder`. -/
theorem deltaOrder_def (p s : ℕ) (i : ℤ) :
    deltaOrder p s i = orderOf (i : ZMod (p ^ s)) :=
  rfl

/-- For any unit `u : (ZMod (p ^ s))ˣ`, `deltaOrder p s` evaluated at an integer representative
of `u` equals `orderOf u`. -/
theorem deltaOrder_cast_unit (p s : ℕ) (u : (ZMod (p ^ s))ˣ) :
    deltaOrder p s ((u : ZMod (p ^ s)).cast : ℤ) = orderOf u := by
  rw [deltaOrder_def, ZMod.intCast_cast, ZMod.cast_id, orderOf_units]

/-- Multiplicative inverses modulo `p ^ s` have equal `deltaOrder`. -/
theorem deltaOrder_eq_of_mul_eq_one {p s : ℕ} {i j : ℤ}
    (hij : (i : ZMod (p ^ s)) * (j : ZMod (p ^ s)) = 1) :
    deltaOrder p s j = deltaOrder p s i := by
  let u : (ZMod (p ^ s))ˣ := ⟨i, j, hij, mul_comm (i : ZMod (p ^ s)) j ▸ hij⟩
  have hiu : (u : ZMod (p ^ s)) = i := rfl
  have hju : ((u⁻¹ : (ZMod (p ^ s))ˣ) : ZMod (p ^ s)) = j := rfl
  rw [deltaOrder_def, deltaOrder_def, ← hju, ← hiu, orderOf_units, orderOf_units, orderOf_inv]

/-- An integer unit modulo `p ^ s` and its modular inverse have equal `deltaOrder`. -/
theorem deltaOrder_inv_of_isUnit {p s : ℕ} {i : ℤ} (hi : IsUnit (i : ZMod (p ^ s))) :
    deltaOrder p s (((i : ZMod (p ^ s))⁻¹).cast : ℤ) = deltaOrder p s i := by
  have hij : (i : ZMod (p ^ s)) * ((((i : ZMod (p ^ s))⁻¹).cast : ℤ) : ZMod (p ^ s)) = 1 := by
    rw [ZMod.intCast_cast, ZMod.cast_id]
    exact ZMod.intCast_mul_inv_eq_one ((ZMod.isUnit_intCast_iff_isCoprime i (p ^ s)).mp hi).symm
  exact deltaOrder_eq_of_mul_eq_one hij

/-- A unit `u : (ZMod (p ^ s))ˣ` and its inverse `u⁻¹` have equal `deltaOrder`. -/
theorem deltaOrder_units_inv (p s : ℕ) (u : (ZMod (p ^ s))ˣ) :
    deltaOrder p s (((u⁻¹ : (ZMod (p ^ s))ˣ) : ZMod (p ^ s)).cast : ℤ) =
      deltaOrder p s ((u : ZMod (p ^ s)).cast : ℤ) := by
  rw [deltaOrder_cast_unit, deltaOrder_cast_unit, orderOf_inv]

/-- For `s ≤ e` and `u : (ZMod (p ^ e))ˣ`, `deltaOrder p s` of an integer lift of `u` equals the
order of the reduced unit `ZMod.unitsMap (pow_dvd_pow p hs) u`. -/
theorem deltaOrder_unitsMap {p e s : ℕ} (hs : s ≤ e) (u : (ZMod (p ^ e))ˣ) :
    deltaOrder p s ((u : ZMod (p ^ e)).cast : ℤ) =
      orderOf (ZMod.unitsMap (pow_dvd_pow p hs) u) := by
  rw [deltaOrder_def, ← orderOf_units, ZMod.unitsMap_val, ZMod.intCast_cast]

/-- For `s ≤ e` and `u : (ZMod (p ^ e))ˣ`, the integer lifts of `u⁻¹` and `u` have the same
`deltaOrder` modulo `p ^ s`. -/
theorem deltaOrder_unitsMap_inv {p e s : ℕ} (hs : s ≤ e) (u : (ZMod (p ^ e))ˣ) :
    deltaOrder p s (((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)).cast : ℤ) =
      deltaOrder p s ((u : ZMod (p ^ e)).cast : ℤ) := by
  rw [deltaOrder_unitsMap hs u⁻¹, deltaOrder_unitsMap hs u, map_inv, orderOf_inv]

/-- The `e`-tuple `(deltaOrder p 1 i, ..., deltaOrder p e i)` of multiplicative orders of `i`
modulo `p ^ 1, ..., p ^ e`. -/
noncomputable def vecDelta (p e : ℕ) (i : ℤ) : Fin e → ℕ :=
  fun s ↦ deltaOrder p (s.1 + 1) i

/-- Definitional unfolding of `ZMod.vecDelta`. -/
theorem vecDelta_def (p e : ℕ) (i : ℤ) :
    vecDelta p e i = fun s ↦ deltaOrder p (s.1 + 1) i :=
  rfl

/-- Coordinate evaluation of `ZMod.vecDelta`. -/
@[simp]
theorem vecDelta_apply (p e : ℕ) (i : ℤ) (s : Fin e) :
    vecDelta p e i s = deltaOrder p (s.1 + 1) i :=
  rfl

/-- Multiplicative inverses modulo `p ^ e` have equal `vecDelta`. -/
theorem vecDelta_eq_of_mul_eq_one {p e : ℕ} {i j : ℤ}
    (hij : (i : ZMod (p ^ e)) * (j : ZMod (p ^ e)) = 1) :
    vecDelta p e j = vecDelta p e i := by
  ext s
  have hs : p ^ (s.1 + 1) ∣ p ^ e := pow_dvd_pow p (Nat.succ_le_of_lt s.2)
  have hred := congrArg (ZMod.castHom hs (ZMod (p ^ (s.1 + 1)))) hij
  simp only [map_mul, map_intCast, map_one] at hred
  exact deltaOrder_eq_of_mul_eq_one hred

/-- An integer unit modulo `p ^ e` and its modular inverse have equal `vecDelta`. -/
theorem vecDelta_inv_of_isUnit {p e : ℕ} {i : ℤ} (hi : IsUnit (i : ZMod (p ^ e))) :
    vecDelta p e (((i : ZMod (p ^ e))⁻¹).cast : ℤ) = vecDelta p e i := by
  have hij : (i : ZMod (p ^ e)) * ((((i : ZMod (p ^ e))⁻¹).cast : ℤ) : ZMod (p ^ e)) = 1 := by
    rw [ZMod.intCast_cast, ZMod.cast_id]
    exact ZMod.intCast_mul_inv_eq_one ((ZMod.isUnit_intCast_iff_isCoprime i (p ^ e)).mp hi).symm
  exact vecDelta_eq_of_mul_eq_one hij

/-- The `e`-tuple of multiplicative orders of the reductions of a unit `u : (ZMod (p ^ e))ˣ`
modulo `p ^ 1, ..., p ^ e`. -/
noncomputable def vecDeltaUnit {p e : ℕ} (u : (ZMod (p ^ e))ˣ) : Fin e → ℕ :=
  fun s ↦ orderOf (ZMod.unitsMap (pow_dvd_pow p (Nat.succ_le_of_lt s.2)) u)

/-- Definitional unfolding of `ZMod.vecDeltaUnit`. -/
theorem vecDeltaUnit_def {p e : ℕ} (u : (ZMod (p ^ e))ˣ) :
    vecDeltaUnit u =
      fun s ↦ orderOf (ZMod.unitsMap (pow_dvd_pow p (Nat.succ_le_of_lt s.2)) u) :=
  rfl

/-- Coordinate evaluation of `ZMod.vecDeltaUnit`. -/
@[simp]
theorem vecDeltaUnit_apply {p e : ℕ} (u : (ZMod (p ^ e))ˣ) (s : Fin e) :
    vecDeltaUnit u s = orderOf (ZMod.unitsMap (pow_dvd_pow p (Nat.succ_le_of_lt s.2)) u) :=
  rfl

/-- Bridging `ZMod.vecDeltaUnit` and `ZMod.vecDelta` when a unit `u : (ZMod (p ^ e))ˣ` is
represented by an integer `i`. -/
theorem vecDeltaUnit_intCast {p e : ℕ} {i : ℤ} {u : (ZMod (p ^ e))ˣ}
    (hu : (u : ZMod (p ^ e)) = i) :
    vecDeltaUnit u = vecDelta p e i := by
  ext s
  simp only [vecDeltaUnit_apply, vecDelta_apply, deltaOrder_def]
  rw [← orderOf_units, ZMod.unitsMap_val, hu,
    ZMod.cast_intCast (pow_dvd_pow p (Nat.succ_le_of_lt s.2))]

/-- Bridging `ZMod.vecDeltaUnit (ZMod.unitOfIsCoprime i hi)` and `ZMod.vecDelta p e i`. -/
theorem vecDeltaUnit_unitOfIsCoprime {p e : ℕ} (i : ℤ)
    (hi : IsCoprime i ((p ^ e : ℕ) : ℤ)) :
    vecDeltaUnit (ZMod.unitOfIsCoprime i hi) = vecDelta p e i :=
  vecDeltaUnit_intCast (ZMod.coe_unitOfIsCoprime i hi)

/-- A unit `u : (ZMod (p ^ e))ˣ` and its inverse `u⁻¹` have identical order vectors. -/
@[simp]
theorem vecDeltaUnit_inv {p e : ℕ} (u : (ZMod (p ^ e))ˣ) :
    vecDeltaUnit u⁻¹ = vecDeltaUnit u := by
  ext s
  simp only [vecDeltaUnit_apply, map_inv, orderOf_inv]

/-- For `1 ≤ e`, the final coordinate of `ZMod.vecDeltaUnit u` is `orderOf u`. -/
theorem vecDeltaUnit_last {p e : ℕ} (he : 1 ≤ e) (u : (ZMod (p ^ e))ˣ) :
    vecDeltaUnit u ⟨e - 1, Nat.sub_lt he Nat.one_pos⟩ = orderOf u := by
  simp only [vecDeltaUnit_apply]
  have hlast : p ^ ((e - 1) + 1) = p ^ e := congrArg (p ^ ·) (Nat.sub_add_cancel he)
  have hcast : ∀ a b : ℕ, (h : a = b) → ∀ x : (ZMod b)ˣ,
      orderOf (ZMod.unitsMap h.dvd x) = orderOf x := by
    rintro a _ rfl x
    simp
  exact hcast _ _ hlast u

end DefinitionOneOne

section LemmaOneThree

/-- For any odd prime `p`, there exists a single integer `α` that is a unit of `ZMod (p ^ s)` of
multiplicative order `(p ^ s).totient` simultaneously for all `s ≥ 1`. -/
theorem exists_common_primitive_root_prime_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ α : ℤ, ∀ s : ℕ, 1 ≤ s →
      IsUnit (α : ZMod (p ^ s)) ∧ orderOf (α : ZMod (p ^ s)) = (p ^ s).totient := by
  have hne2 : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hcyc2 : IsCyclic (ZMod (p ^ 2))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 2
  obtain ⟨g, hg⟩ := ZMod.exists_orderOf_natCast_eq_totient (n := p ^ 2)
  refine ⟨(g : ℤ), fun s _ ↦ ?_⟩
  have hnes : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
  have hord := ZMod.orderOf_natCast_prime_pow_eq_totient hp hp2 hg s
  simp only [Int.cast_natCast]
  exact ⟨ZMod.isUnit_of_orderOf_eq_totient hord, hord⟩

/-- For any odd prime `p`, there exists a common integer `α` generating `(ZMod (p ^ s))ˣ` for
every `s ≥ 1`. -/
theorem exists_common_primitive_root_prime_pow_zpowers {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ α : ℤ, ∀ s : ℕ, 1 ≤ s →
      IsUnit (α : ZMod (p ^ s)) ∧
        ∀ u : (ZMod (p ^ s))ˣ, (u : ZMod (p ^ s)) = α →
          orderOf u = (p ^ s).totient ∧ Subgroup.zpowers u = ⊤ := by
  obtain ⟨α, hα⟩ := exists_common_primitive_root_prime_pow hp hp2
  refine ⟨α, fun s hs ↦ ?_⟩
  have hnes : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
  obtain ⟨hu, hord⟩ := hα s hs
  refine ⟨hu, fun u huα ↦ ?_⟩
  have huord : orderOf u = (p ^ s).totient := by
    rw [← orderOf_units, huα, hord]
  exact ⟨huord, ZMod.zpowers_eq_top_of_orderOf_eq_totient huord⟩

/-- For `2 ≤ s`, the unit group `(ZMod (2 ^ s))ˣ` is isomorphic to
`Multiplicative (ZMod 2 × ZMod (2 ^ (s - 2)))`, obtained by transporting
`TauCeti.ZMod.unitsTwoPowEquiv (s - 2)` along `(s - 2) + 2 = s`. -/
noncomputable def unitsTwoPowMulEquiv {s : ℕ} (hs : 2 ≤ s) :
    (ZMod (2 ^ s))ˣ ≃* Multiplicative (ZMod 2 × ZMod (2 ^ (s - 2))) :=
  let hpow : 2 ^ ((s - 2) + 2) = 2 ^ s := congrArg (2 ^ ·) (Nat.sub_add_cancel hs)
  ({ toFun := ZMod.unitsMap hpow.dvd
     invFun := ZMod.unitsMap hpow.symm.dvd
     left_inv := fun u ↦ by
       rw [← MonoidHom.comp_apply, ZMod.unitsMap_comp, ZMod.unitsMap_self, MonoidHom.id_apply]
     right_inv := fun u ↦ by
       rw [← MonoidHom.comp_apply, ZMod.unitsMap_comp, ZMod.unitsMap_self, MonoidHom.id_apply]
     map_mul' := map_mul (ZMod.unitsMap hpow.dvd) } :
      (ZMod (2 ^ s))ˣ ≃* (ZMod (2 ^ ((s - 2) + 2)))ˣ).trans
    (TauCeti.ZMod.unitsTwoPowEquiv (s - 2))

/-- Expressing `ZMod.unitsTwoPowMulEquiv` directly in terms of `TauCeti.ZMod.unitsTwoPowEquiv`. -/
theorem unitsTwoPowMulEquiv_apply {s : ℕ} (hs : 2 ≤ s) (u : (ZMod (2 ^ s))ˣ) :
    unitsTwoPowMulEquiv hs u =
      TauCeti.ZMod.unitsTwoPowEquiv (s - 2)
        (ZMod.unitsMap (pow_dvd_pow 2 (Nat.sub_add_cancel hs).le) u) :=
  rfl

/-- `ZMod.unitsTwoPowMulEquiv` sends `-1` to `Multiplicative.ofAdd (1, 0)`. -/
@[simp]
theorem unitsTwoPowMulEquiv_neg_one {s : ℕ} (hs : 2 ≤ s) :
    unitsTwoPowMulEquiv hs (-1) = Multiplicative.ofAdd (1, 0) := by
  rw [unitsTwoPowMulEquiv_apply, unitsMap_neg_one, TauCeti.ZMod.unitsTwoPowEquiv_neg_one]

/-- `ZMod.unitsTwoPowMulEquiv` sends `ZMod.unitFive` to `Multiplicative.ofAdd (0, 1)`. -/
@[simp]
theorem unitsTwoPowMulEquiv_unitFive {s : ℕ} (hs : 2 ≤ s) :
    unitsTwoPowMulEquiv hs ZMod.unitFive = Multiplicative.ofAdd (0, 1) := by
  rw [unitsTwoPowMulEquiv_apply,
    ZMod.unitsMap_unitFive (pow_dvd_pow 2 (Nat.sub_add_cancel hs).le),
    TauCeti.ZMod.unitsTwoPowEquiv_five]

/-- The inverse of `ZMod.unitsTwoPowMulEquiv` sends `(a, b)` to
`(-1) ^ a.val * unitFive ^ b.val`. -/
@[simp]
theorem unitsTwoPowMulEquiv_symm_apply {s : ℕ} (hs : 2 ≤ s) (x : ZMod 2 × ZMod (2 ^ (s - 2))) :
    (unitsTwoPowMulEquiv hs).symm (Multiplicative.ofAdd x) =
      (-1) ^ x.1.val * ZMod.unitFive ^ x.2.val := by
  have hge : 2 ^ s ∣ 2 ^ ((s - 2) + 2) := (congrArg (2 ^ ·) (Nat.sub_add_cancel hs)).symm.dvd
  change ZMod.unitsMap hge ((TauCeti.ZMod.unitsTwoPowEquiv (s - 2)).symm (Multiplicative.ofAdd x)) =
    (-1) ^ x.1.val * ZMod.unitFive ^ x.2.val
  rw [TauCeti.ZMod.unitsTwoPowEquiv_symm_apply, map_mul, map_pow, map_pow, unitsMap_neg_one,
    ZMod.unitsMap_unitFive hge]

/-- The inverse of `ZMod.unitsTwoPowMulEquiv` sends natural residue pairs `(a, b)` to
`(-1) ^ a * unitFive ^ b`. -/
theorem unitsTwoPowMulEquiv_symm_ofAdd_natCast {s : ℕ} (hs : 2 ≤ s) (a b : ℕ) :
    (unitsTwoPowMulEquiv hs).symm (Multiplicative.ofAdd ((a : ZMod 2), (b : ZMod (2 ^ (s - 2))))) =
      (-1) ^ a * ZMod.unitFive ^ b := by
  have hge : 2 ^ s ∣ 2 ^ ((s - 2) + 2) := (congrArg (2 ^ ·) (Nat.sub_add_cancel hs)).symm.dvd
  change ZMod.unitsMap hge
      ((TauCeti.ZMod.unitsTwoPowEquiv (s - 2)).symm
        (Multiplicative.ofAdd ((a : ZMod 2), (b : ZMod (2 ^ (s - 2)))))) =
    (-1) ^ a * ZMod.unitFive ^ b
  rw [TauCeti.ZMod.unitsTwoPowEquiv_symm_ofAdd_natCast, map_mul, map_pow, map_pow,
    unitsMap_neg_one, ZMod.unitsMap_unitFive hge]

/-- For `2 < s`, the integer `5` represents `ZMod.unitFive` in `(ZMod (2 ^ s))ˣ`, and
`TauCeti.ZMod.unitsTwoPowEquiv (s - 2)` (via `ZMod.unitsTwoPowMulEquiv`) sends `-1` to
`Multiplicative.ofAdd (1, 0)` and `ZMod.unitFive` to `Multiplicative.ofAdd (0, 1)`. -/
theorem unitsTwoPowEquiv_five_neg_one (s : ℕ) (hs : 2 < s) :
    ∃ β : ℤ, β = 5 ∧ IsUnit (β : ZMod (2 ^ s)) ∧
      (∀ u : (ZMod (2 ^ s))ˣ, (u : ZMod (2 ^ s)) = β →
        u = ZMod.unitFive ∧
        unitsTwoPowMulEquiv hs.le (-1) = Multiplicative.ofAdd (1, 0) ∧
        unitsTwoPowMulEquiv hs.le u = Multiplicative.ofAdd (0, 1)) ∧
      (∀ u : (ZMod (2 ^ s))ˣ,
        unitsTwoPowMulEquiv hs.le u =
          TauCeti.ZMod.unitsTwoPowEquiv (s - 2)
            (ZMod.unitsMap (pow_dvd_pow 2 (Nat.sub_add_cancel hs.le).le) u)) := by
  refine ⟨5, rfl, ZMod.isUnit_intCast_two_pow_of_odd s (by decide), ?_, ?_⟩
  · intro u hu
    have hu5 : u = ZMod.unitFive := by
      ext
      rw [hu, ZMod.coe_unitFive]
      norm_num
    exact ⟨hu5, unitsTwoPowMulEquiv_neg_one hs.le, hu5 ▸ unitsTwoPowMulEquiv_unitFive hs.le⟩
  · intro u
    exact unitsTwoPowMulEquiv_apply hs.le u

end LemmaOneThree

section LemmaOneFourIAndII

/-- For `0 < m` and `d ∣ m`, there are exactly `Nat.totient d` elements of additive order `d`
in `ZMod m`. -/
theorem card_addOrderOf_eq_totient {d m : ℕ} (hm : 0 < m) (hd : d ∣ m) :
    Nat.card {x : ZMod m // addOrderOf x = d} = Nat.totient d := by
  have hne : NeZero m := ⟨hm.ne'⟩
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact IsAddCyclic.card_addOrderOf_eq_totient (by simpa [ZMod.card] using hd)

/-- The canonical order-vector pattern `(d, ..., d, p * d, ..., p ^ (e - k) * d)` of length `e`
for odd prime powers or `e ≤ 2`. -/
def vecDeltaKD (p e k d : ℕ) : Fin e → ℕ :=
  fun s ↦ if s.1 + 1 ≤ k then d else p ^ (s.1 + 1 - k) * d

/-- Definitional unfolding of `ZMod.vecDeltaKD`. -/
theorem vecDeltaKD_def (p e k d : ℕ) :
    vecDeltaKD p e k d = fun s ↦ if s.1 + 1 ≤ k then d else p ^ (s.1 + 1 - k) * d :=
  rfl

/-- Coordinate evaluation of `ZMod.vecDeltaKD`. -/
@[simp]
theorem vecDeltaKD_apply (p e k d : ℕ) (s : Fin e) :
    vecDeltaKD p e k d s = if s.1 + 1 ≤ k then d else p ^ (s.1 + 1 - k) * d :=
  rfl

/-- For `1 ≤ e` and `k ≤ e`, the final coordinate of `ZMod.vecDeltaKD p e k d` is
`p ^ (e - k) * d`. -/
theorem vecDeltaKD_last {p e k d : ℕ} (he : 1 ≤ e) (hke : k ≤ e) :
    vecDeltaKD p e k d ⟨e - 1, Nat.sub_lt he Nat.one_pos⟩ = p ^ (e - k) * d := by
  simp only [vecDeltaKD_apply]
  have hsub : e - 1 + 1 = e := Nat.sub_add_cancel he
  split_ifs with h
  · have hkeq : k = e := le_antisymm hke (hsub ▸ h)
    subst hkeq
    simp
  · rw [hsub]

private lemma gcd_prime_pow_mul_eq {p x y a c : ℕ} (hp : p.Prime)
    (hpy : ¬ p ∣ y) (hpc : ¬ p ∣ c) :
    Nat.gcd (p ^ x * y) (p ^ a * c) = p ^ min x a * Nat.gcd y c := by
  have hcopY : p.Coprime y := hp.coprime_iff_not_dvd.mpr hpy
  have hcopC : p.Coprime c := hp.coprime_iff_not_dvd.mpr hpc
  rcases le_or_gt x a with hxa | hax
  · have hpow : p ^ a = p ^ x * p ^ (a - x) := by
      rw [← pow_add, Nat.add_sub_of_le hxa]
    rw [min_eq_left hxa, hpow, mul_assoc, Nat.gcd_mul_left,
      (hcopY.pow_left (a - x)).gcd_mul_left_cancel_right]
  · have hpow : p ^ x = p ^ a * p ^ (x - a) := by
      rw [← pow_add, Nat.add_sub_of_le hax.le]
    rw [min_eq_right hax.le, hpow, mul_assoc, Nat.gcd_mul_left,
      (hcopC.pow_left (x - a)).gcd_mul_left_cancel]

private lemma eq_of_prime_pow_mul_eq {p a d a' d' : ℕ} (hp : p.Prime)
    (hpd : ¬ p ∣ d) (hpd' : ¬ p ∣ d') (heq : p ^ a * d = p ^ a' * d') :
    a = a' ∧ d = d' := by
  have ha : a = a' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdvd : p ^ (a + 1) ∣ p ^ a * d := by
        rw [heq]
        exact (pow_dvd_pow p hlt).trans (dvd_mul_right _ _)
      rw [pow_succ, mul_dvd_mul_iff_left (pow_pos hp.pos a).ne'] at hdvd
      exact hpd hdvd
    · have hdvd : p ^ (a' + 1) ∣ p ^ a' * d' := by
        rw [← heq]
        exact (pow_dvd_pow p hgt).trans (dvd_mul_right _ _)
      rw [pow_succ, mul_dvd_mul_iff_left (pow_pos hp.pos a').ne'] at hdvd
      exact hpd' hdvd
  subst ha
  exact ⟨rfl, Nat.mul_left_cancel (pow_pos hp.pos _) heq⟩

private lemma isCyclic_units_of_odd_or_le_two {p e : ℕ} (hp : p.Prime)
    (hpe : p ≠ 2 ∨ e ≤ 2) :
    IsCyclic (ZMod (p ^ e))ˣ := by
  rcases hpe with hp2 | he2
  · exact ZMod.isCyclic_units_of_prime_pow p hp hp2 e
  · have hp_eq : p = 2 ∨ p ≠ 2 := eq_or_ne p 2
    rcases hp_eq with rfl | hp2
    · exact (ZMod.isCyclic_units_two_pow_iff e).mpr he2
    · exact ZMod.isCyclic_units_of_prime_pow p hp hp2 e

private lemma exists_generator_units_prime_pow {p e : ℕ} (hp : p.Prime)
    (hpe : p ≠ 2 ∨ e ≤ 2) :
    ∃ u₀ : (ZMod (p ^ e))ˣ, orderOf u₀ = (p ^ e).totient ∧ Subgroup.zpowers u₀ = ⊤ := by
  have hcyc : IsCyclic (ZMod (p ^ e))ˣ := isCyclic_units_of_odd_or_le_two hp hpe
  have hne : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  obtain ⟨u₀, hu₀⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hcyc
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at hu₀
  exact ⟨u₀, hu₀, ZMod.zpowers_eq_top_of_orderOf_eq_totient hu₀⟩

/-- For an odd prime `p` or `e ≤ 2` (with `1 ≤ e`), every unit `u : (ZMod (p ^ e))ˣ` has
`vecDeltaUnit u = vecDeltaKD p e k d` for some `1 ≤ k ≤ e` and `d ∣ p - 1`. -/
theorem exists_vecDeltaUnit_eq_vecDeltaKD {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hpe : p ≠ 2 ∨ e ≤ 2) (u : (ZMod (p ^ e))ˣ) :
    ∃ k d, 1 ≤ k ∧ k ≤ e ∧ d ∣ p - 1 ∧ vecDeltaUnit u = vecDeltaKD p e k d := by
  obtain ⟨u₀, hu₀, htop⟩ := exists_generator_units_prime_pow hp hpe
  have hu_mem : u ∈ Subgroup.zpowers u₀ := htop ▸ Subgroup.mem_top u
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hu_mem
  have htot_pos : 0 < (p ^ e).totient := Nat.totient_pos.mpr (pow_pos hp.pos e)
  let m : ℕ := (z % ((p ^ e).totient : ℤ)).toNat
  have hm_pow : u₀ ^ m = u := by
    have hz_nonneg : 0 ≤ z % ((p ^ e).totient : ℤ) :=
      Int.emod_nonneg z (Int.natCast_ne_zero.mpr htot_pos.ne')
    have hmod_zpow : u₀ ^ (z % ((p ^ e).totient : ℤ)) = u₀ ^ z := by
      conv_rhs => rw [← Int.emod_add_mul_ediv z ((p ^ e).totient : ℤ)]
      rw [zpow_add, zpow_mul, zpow_natCast, ← hu₀, pow_orderOf_eq_one, one_zpow, mul_one]
    rw [← hz, ← hmod_zpow, ← zpow_natCast, Int.toNat_of_nonneg hz_nonneg]
  let ν : ℕ := if m = 0 then (p ^ e).totient else m
  have hν_pos : ν ≠ 0 := by
    dsimp [ν]
    split_ifs with hm0
    · exact htot_pos.ne'
    · exact hm0
  have hν_pow : u₀ ^ ν = u := by
    dsimp [ν]
    split_ifs with hm0
    · rw [← hu₀, pow_orderOf_eq_one, ← hm_pow, hm0, pow_zero]
    · exact hm_pow
  obtain ⟨a, c, hc, hν_eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hν_pos p hp.ne_one
  refine ⟨min (a + 1) e, (p - 1) / Nat.gcd (p - 1) c, le_min (by omega) he,
    min_le_right _ _, Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _), ?_⟩
  ext s
  simp only [vecDeltaUnit_apply, vecDeltaKD_apply]
  have hs_le : s.1 + 1 ≤ e := Nat.succ_le_of_lt s.2
  have hnes : NeZero (p ^ (s.1 + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hne_e : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let π := ZMod.unitsMap (pow_dvd_pow p hs_le)
  have hπ_top : Subgroup.zpowers (π u₀) = ⊤ := by
    rw [← MonoidHom.map_zpowers, htop, ← MonoidHom.range_eq_map,
      MonoidHom.range_eq_top.mpr (ZMod.unitsMap_surjective _)]
  have hπ_ord : orderOf (π u₀) = p ^ s.1 * (p - 1) := by
    rw [orderOf_eq_card_of_zpowers_eq_top hπ_top, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (Nat.succ_pos s.1),
      Nat.succ_sub_one]
  have hp_sub : ¬ p ∣ p - 1 := Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.one_lt)
    (Nat.sub_lt hp.pos Nat.one_pos)
  rw [← hν_pow, map_pow, orderOf_pow, hπ_ord, hν_eq, gcd_prime_pow_mul_eq hp hp_sub hc]
  have hmin_pow : p ^ min s.1 a ∣ p ^ s.1 := pow_dvd_pow p (min_le_left _ _)
  have hgcd_dvd : Nat.gcd (p - 1) c ∣ p - 1 := Nat.gcd_dvd_left _ _
  rw [Nat.mul_div_mul_comm hmin_pow hgcd_dvd, Nat.pow_div (min_le_left _ _) hp.pos]
  split_ifs with hs_k
  · have hsa : s.1 ≤ a := by omega
    rw [min_eq_left hsa, Nat.sub_self, pow_zero, one_mul]
  · have hak : min (a + 1) e = a + 1 := by omega
    have has : a ≤ s.1 := by omega
    rw [min_eq_right has, hak, show s.1 + 1 - (a + 1) = s.1 - a by omega]

/-- For odd primes `p` or `e ≤ 2` (with `1 ≤ e`), `vecDeltaUnit u = vecDeltaKD p e k d` holds
if and only if `orderOf u = p ^ (e - k) * d`. -/
theorem vecDeltaUnit_eq_vecDeltaKD_iff_orderOf_eq {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hpe : p ≠ 2 ∨ e ≤ 2) {k d : ℕ} (hke : k ≤ e) (hd : d ∣ p - 1)
    (u : (ZMod (p ^ e))ˣ) :
    vecDeltaUnit u = vecDeltaKD p e k d ↔ orderOf u = p ^ (e - k) * d := by
  constructor
  · intro hvec
    have hlast := congrArg (fun f ↦ f ⟨e - 1, Nat.sub_lt he Nat.one_pos⟩) hvec
    rwa [vecDeltaUnit_last he, vecDeltaKD_last he hke] at hlast
  · intro hord
    obtain ⟨k', d', _, hke', hd', hvec'⟩ :=
      exists_vecDeltaUnit_eq_vecDeltaKD hp he hpe u
    have hord' : orderOf u = p ^ (e - k') * d' := by
      rw [← vecDeltaUnit_last he, hvec', vecDeltaKD_last he hke']
    have hp_sub : ¬ p ∣ p - 1 := Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.one_lt)
      (Nat.sub_lt hp.pos Nat.one_pos)
    have hpd : ¬ p ∣ d := fun h ↦ hp_sub (h.trans hd)
    have hpd' : ¬ p ∣ d' := fun h ↦ hp_sub (h.trans hd')
    obtain ⟨hexp, hd_eq⟩ := eq_of_prime_pow_mul_eq hp hpd hpd' (hord.symm.trans hord')
    have hk_eq : k = k' := by omega
    rwa [hk_eq, hd_eq]

/-- For an odd prime `p` or `e ≤ 2` (with `1 ≤ e`), and `1 ≤ k ≤ e`, `d ∣ p - 1`, the number of
units `u : (ZMod (p ^ e))ˣ` satisfying `vecDeltaUnit u = vecDeltaKD p e k d` is
`Nat.totient (p ^ (e - k) * d)`. -/
theorem card_vecDeltaUnit_eq_vecDeltaKD {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hpe : p ≠ 2 ∨ e ≤ 2) (k d : ℕ) (hk : 1 ≤ k) (hke : k ≤ e) (hd : d ∣ p - 1) :
    Nat.card {u : (ZMod (p ^ e))ˣ // vecDeltaUnit u = vecDeltaKD p e k d} =
      Nat.totient (p ^ (e - k) * d) := by
  have hcyc : IsCyclic (ZMod (p ^ e))ˣ := isCyclic_units_of_odd_or_le_two hp hpe
  have hne : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  classical
  have hcongr :
      {u : (ZMod (p ^ e))ˣ // vecDeltaUnit u = vecDeltaKD p e k d} ≃
      {u : (ZMod (p ^ e))ˣ // orderOf u = p ^ (e - k) * d} :=
    Equiv.subtypeEquivRight fun u ↦
      vecDeltaUnit_eq_vecDeltaKD_iff_orderOf_eq hp he hpe hke hd u
  rw [Nat.card_congr hcongr, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hdvd : p ^ (e - k) * d ∣ Fintype.card (ZMod (p ^ e))ˣ := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow hp he]
    exact mul_dvd_mul (pow_dvd_pow p (by omega)) hd
  exact IsCyclic.card_orderOf_eq_totient hdvd

end LemmaOneFourIAndII

section LemmaOneFourIIIAndErratum

/-- The canonical order-vector pattern `(1, d, ..., d, 2, 4, ..., 2 ^ (e - k))` of length `e`
for powers of `2` with `e ≥ 3`. -/
def vecDeltaTwoKD (e k d : ℕ) : Fin e → ℕ :=
  fun s ↦ if s.1 = 0 then 1 else if s.1 + 1 ≤ k then d else 2 ^ (s.1 + 1 - k)

/-- Definitional unfolding of `ZMod.vecDeltaTwoKD`. -/
theorem vecDeltaTwoKD_def (e k d : ℕ) :
    vecDeltaTwoKD e k d =
      fun s ↦ if s.1 = 0 then 1 else if s.1 + 1 ≤ k then d else 2 ^ (s.1 + 1 - k) :=
  rfl

/-- Coordinate evaluation of `ZMod.vecDeltaTwoKD`. -/
@[simp]
theorem vecDeltaTwoKD_apply (e k d : ℕ) (s : Fin e) :
    vecDeltaTwoKD e k d s =
      if s.1 = 0 then 1 else if s.1 + 1 ≤ k then d else 2 ^ (s.1 + 1 - k) :=
  rfl

/-- Degeneracy identity `vecDeltaTwoKD e (e - 1) 2 = vecDeltaTwoKD e e 2` (both equal
`(1, 2, ..., 2)`). -/
theorem vecDeltaTwoKD_pred_two (e : ℕ) :
    vecDeltaTwoKD e (e - 1) 2 = vecDeltaTwoKD e e 2 := by
  ext s
  simp only [vecDeltaTwoKD_apply]
  split_ifs with hs0 hs_pred hs_e hs_e'
  · rfl
  · rfl
  · omega
  · have hsub : s.1 + 1 - (e - 1) = 1 := by omega
    rw [hsub, pow_one]
  · omega

/-- Trivial-order identity `vecDeltaTwoKD e e 1 = fun _ ↦ 1`. -/
theorem vecDeltaTwoKD_e_one (e : ℕ) :
    vecDeltaTwoKD e e 1 = fun _ ↦ 1 := by
  ext s
  simp only [vecDeltaTwoKD_apply]
  split_ifs with hs0 hse
  · rfl
  · rfl
  · exact absurd (Nat.succ_le_of_lt s.2) hse

private lemma orderOf_mul_eq_lcm_of_disjoint {G : Type*} [Group G] {x y : G}
    (hcomm : Commute x y) (hdisj : Disjoint (Subgroup.zpowers x) (Subgroup.zpowers y)) :
    orderOf (x * y) = Nat.lcm (orderOf x) (orderOf y) := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    rw [hcomm.mul_pow, orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_left _ _),
      orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right _ _), one_mul]
  · refine Nat.lcm_dvd ?_ ?_
    · rw [orderOf_dvd_iff_pow_eq_one]
      have hxy : (x * y) ^ orderOf (x * y) = 1 := pow_orderOf_eq_one _
      rw [hcomm.mul_pow, mul_eq_one_iff_eq_inv] at hxy
      have hmem : x ^ orderOf (x * y) ∈ Subgroup.zpowers x ⊓ Subgroup.zpowers y :=
        ⟨Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _, hxy ▸
          Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers y) _)⟩
      rw [hdisj.eq_bot, Subgroup.mem_bot] at hmem
      exact hmem
    · rw [orderOf_dvd_iff_pow_eq_one]
      have hxy : (x * y) ^ orderOf (x * y) = 1 := pow_orderOf_eq_one _
      rw [hcomm.mul_pow, mul_eq_one_iff_inv_eq] at hxy
      have hmem : y ^ orderOf (x * y) ∈ Subgroup.zpowers x ⊓ Subgroup.zpowers y :=
        ⟨hxy ▸ Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _),
          Subgroup.pow_mem _ (Subgroup.mem_zpowers y) _⟩
      rw [hdisj.eq_bot, Subgroup.mem_bot] at hmem
      exact hmem

private lemma two_pow_div_gcd_of_eq {a b c n : ℕ} (hba : b ≤ a) (hca : c ≤ a)
    (hdiv : 2 ^ a / Nat.gcd (2 ^ a) n = 2 ^ c) :
    2 ^ b / Nat.gcd (2 ^ b) n = if b ≤ a - c then 1 else 2 ^ (b - (a - c)) := by
  obtain ⟨v, hva, hga⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_left (2 ^ a) n)
  rw [hga, Nat.pow_div hva two_pos] at hdiv
  have hvc : a - v = c := Nat.pow_right_injective le_rfl hdiv
  have hv_eq : v = a - c := by omega
  subst hv_eq
  have hvn : 2 ^ (a - c) ∣ n := hga ▸ Nat.gcd_dvd_right (2 ^ a) n
  split_ifs with hbv
  · have hbn : 2 ^ b ∣ n := (pow_dvd_pow 2 hbv).trans hvn
    rw [Nat.gcd_eq_left hbn, Nat.div_self (pow_pos two_pos b)]
  · have hvb : a - c ≤ b := by omega
    obtain ⟨w, hwb, hgb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_left (2 ^ b) n)
    have hwa : w ≤ a - c := by
      by_contra hw_gt
      have hw_le_a : w ≤ a := hwb.trans hba
      have hwn : 2 ^ w ∣ n := hgb ▸ Nat.gcd_dvd_right (2 ^ b) n
      have hwg : 2 ^ w ∣ Nat.gcd (2 ^ a) n := Nat.dvd_gcd (pow_dvd_pow 2 hw_le_a) hwn
      rw [hga] at hwg
      have hw_le : w ≤ a - c := (Nat.pow_dvd_pow_iff_le_right Nat.one_lt_two).mp hwg
      exact hw_gt hw_le
    have hvg : 2 ^ (a - c) ∣ Nat.gcd (2 ^ b) n := Nat.dvd_gcd (pow_dvd_pow 2 hvb) hvn
    have hgw : Nat.gcd (2 ^ b) n ∣ 2 ^ (a - c) := hgb ▸ pow_dvd_pow 2 hwa
    have hgcd_eq : Nat.gcd (2 ^ b) n = 2 ^ (a - c) := Nat.dvd_antisymm hgw hvg
    rw [hgcd_eq, Nat.pow_div hvb two_pos]

/-- The `(k, d)`-bucket of units in `(ZMod (2 ^ e))ˣ` (for `3 ≤ e`, `2 ≤ k ≤ e`, `d ∈ {1, 2}`),
consisting of units corresponding under `ZMod.unitsTwoPowMulEquiv` to `(s, j)` where `s = 0` for
`d = 1` or `s = 1` for `d = 2`, and `addOrderOf j = 2 ^ (e - k)`. Outside the parameter domain,
the bucket is empty. -/
noncomputable def twoPowUnitDeltaBucket (e k d : ℕ) : Finset (ZMod (2 ^ e))ˣ :=
  if he : 3 ≤ e then
    if hk : 2 ≤ k ∧ k ≤ e then
      Finset.univ.filter fun u ↦
        let p := (unitsTwoPowMulEquiv (by omega : 2 ≤ e) u).toAdd
        ((d = 1 ∧ p.1 = 0) ∨ (d = 2 ∧ p.1 = 1)) ∧ addOrderOf p.2 = 2 ^ (e - k)
    else ∅
  else ∅

/-- Definitional unfolding of `ZMod.twoPowUnitDeltaBucket`. -/
theorem twoPowUnitDeltaBucket_def (e k d : ℕ) :
    twoPowUnitDeltaBucket e k d =
      if he : 3 ≤ e then
        if hk : 2 ≤ k ∧ k ≤ e then
          Finset.univ.filter fun u ↦
            let p := (unitsTwoPowMulEquiv (by omega : 2 ≤ e) u).toAdd
            ((d = 1 ∧ p.1 = 0) ∨ (d = 2 ∧ p.1 = 1)) ∧ addOrderOf p.2 = 2 ^ (e - k)
        else ∅
      else ∅ :=
  rfl

/-- Membership characterization for `ZMod.twoPowUnitDeltaBucket`. -/
theorem mem_twoPowUnitDeltaBucket_iff {e k d : ℕ} (he : 3 ≤ e) (hk : 2 ≤ k) (hke : k ≤ e)
    (u : (ZMod (2 ^ e))ˣ) :
    u ∈ twoPowUnitDeltaBucket e k d ↔
      ((d = 1 ∧ (unitsTwoPowMulEquiv (by omega : 2 ≤ e) u).toAdd.1 = 0) ∨
        (d = 2 ∧ (unitsTwoPowMulEquiv (by omega : 2 ≤ e) u).toAdd.1 = 1)) ∧
      addOrderOf (unitsTwoPowMulEquiv (by omega : 2 ≤ e) u).toAdd.2 = 2 ^ (e - k) := by
  rw [twoPowUnitDeltaBucket_def, dite_eq_left he, dite_eq_left ⟨hk, hke⟩, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

private lemma mem_twoPowUnitDeltaBucket_params {e k d : ℕ} (he : 3 ≤ e)
    {u : (ZMod (2 ^ e))ˣ} (hu : u ∈ twoPowUnitDeltaBucket e k d) :
    2 ≤ k ∧ k ≤ e ∧ (d = 1 ∨ d = 2) := by
  rw [twoPowUnitDeltaBucket_def, dite_eq_left he] at hu
  split_ifs at hu with hk
  · rw [Finset.mem_filter] at hu
    rcases hu.2.1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact ⟨hk.1, hk.2, Or.inl rfl⟩
    · exact ⟨hk.1, hk.2, Or.inr rfl⟩
  · exact absurd hu (Finset.notMem_empty u)

/-- For `3 ≤ e`, the buckets `ZMod.twoPowUnitDeltaBucket e k d` indexed by
`(d, k) ∈ {1, 2} × Icc 2 e` are pairwise disjoint. -/
theorem twoPowUnitDeltaBucket_pairwiseDisjoint {e : ℕ} (he : 3 ≤ e) :
    Set.PairwiseDisjoint (↑(({1, 2} : Finset ℕ) ×ˢ Finset.Icc 2 e) : Set (ℕ × ℕ))
      fun p ↦ twoPowUnitDeltaBucket e p.2 p.1 := by
  rintro ⟨d₁, k₁⟩ h₁ ⟨d₂, k₂⟩ h₂ hne
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_Icc] at h₁ h₂
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  rw [mem_twoPowUnitDeltaBucket_iff he h₁.2.1 h₁.2.2] at hu₁
  rw [mem_twoPowUnitDeltaBucket_iff he h₂.2.1 h₂.2.2] at hu₂
  have hd : d₁ = d₂ := by
    rcases hu₁.1 with ⟨rfl, hs₁⟩ | ⟨rfl, hs₁⟩ <;>
      rcases hu₂.1 with ⟨rfl, hs₂⟩ | ⟨rfl, hs₂⟩
    · rfl
    · exact absurd (hs₁.symm.trans hs₂) (by decide)
    · exact absurd (hs₁.symm.trans hs₂) (by decide)
    · rfl
  have hpow : 2 ^ (e - k₁) = 2 ^ (e - k₂) := hu₁.2.symm.trans hu₂.2
  have hexp : e - k₁ = e - k₂ := Nat.pow_right_injective le_rfl hpow
  have hk : k₁ = k₂ := by omega
  exact hne (Prod.ext hd hk)

/-- For `3 ≤ e`, the buckets `ZMod.twoPowUnitDeltaBucket e k d` over `(d, k) ∈ {1, 2} × Icc 2 e`
cover `Finset.univ : Finset (ZMod (2 ^ e))ˣ`. -/
theorem biUnion_twoPowUnitDeltaBucket {e : ℕ} (he : 3 ≤ e) :
    (({1, 2} : Finset ℕ) ×ˢ Finset.Icc 2 e).biUnion (fun p ↦ twoPowUnitDeltaBucket e p.2 p.1) =
      Finset.univ := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_Icc, Finset.mem_univ, iff_true, Prod.exists]
  set p := (unitsTwoPowMulEquiv (by omega : 2 ≤ e) u).toAdd with hp_def
  have hne2 : NeZero (2 ^ (e - 2)) := ⟨pow_ne_zero _ two_ne_zero⟩
  have hord_dvd : addOrderOf p.2 ∣ 2 ^ (e - 2) := by
    simpa [ZMod.card] using addOrderOf_dvd_card (x := p.2)
  obtain ⟨m, hm_le, hm_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd
  have hk_mem : 2 ≤ e - m ∧ e - m ≤ e := by omega
  have hm_sub : e - (e - m) = m := by omega
  rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) p.1 with hp0 | hp1
  · refine ⟨1, e - m, ⟨Or.inl rfl, hk_mem⟩, ?_⟩
    rw [mem_twoPowUnitDeltaBucket_iff he hk_mem.1 hk_mem.2, hm_sub]
    exact ⟨Or.inl ⟨rfl, hp0⟩, hm_eq⟩
  · refine ⟨2, e - m, ⟨Or.inr rfl, hk_mem⟩, ?_⟩
    rw [mem_twoPowUnitDeltaBucket_iff he hk_mem.1 hk_mem.2, hm_sub]
    exact ⟨Or.inr ⟨rfl, hp1⟩, hm_eq⟩

/-- Nested `biUnion` partition of `Finset.univ : Finset (ZMod (2 ^ e))ˣ` over `d ∈ {1, 2}` and
`k ∈ Icc 2 e`. -/
theorem biUnion_biUnion_twoPowUnitDeltaBucket {e : ℕ} (he : 3 ≤ e) :
    ({1, 2} : Finset ℕ).biUnion
        (fun d ↦ (Finset.Icc 2 e).biUnion (fun k ↦ twoPowUnitDeltaBucket e k d)) =
      Finset.univ := by
  rw [← biUnion_twoPowUnitDeltaBucket he]
  ext u
  simp [and_assoc]

/-- Splitting a sum over `(ZMod (2 ^ e))ˣ` into the disjoint `(d, k)`-buckets
`ZMod.twoPowUnitDeltaBucket e k d`. -/
theorem sum_twoPowUnitDeltaBucket {M : Type*} [AddCommMonoid M] {e : ℕ} (he : 3 ≤ e)
    (f : (ZMod (2 ^ e))ˣ → M) :
    ∑ u : (ZMod (2 ^ e))ˣ, f u =
      ∑ d ∈ ({1, 2} : Finset ℕ), ∑ k ∈ Finset.Icc 2 e,
        ∑ u ∈ twoPowUnitDeltaBucket e k d, f u := by
  calc
    ∑ u : (ZMod (2 ^ e))ˣ, f u
        = ∑ u ∈ (({1, 2} : Finset ℕ) ×ˢ Finset.Icc 2 e).biUnion
            (fun p ↦ twoPowUnitDeltaBucket e p.2 p.1), f u := by
          rw [biUnion_twoPowUnitDeltaBucket he]
    _ = ∑ p ∈ ({1, 2} : Finset ℕ) ×ˢ Finset.Icc 2 e,
          ∑ u ∈ twoPowUnitDeltaBucket e p.2 p.1, f u :=
          Finset.sum_biUnion (twoPowUnitDeltaBucket_pairwiseDisjoint he)
    _ = ∑ d ∈ ({1, 2} : Finset ℕ), ∑ k ∈ Finset.Icc 2 e,
          ∑ u ∈ twoPowUnitDeltaBucket e k d, f u :=
          Finset.sum_product _ _ _

/-- Each `(k, d)`-bucket `ZMod.twoPowUnitDeltaBucket e k d` (for `3 ≤ e`, `2 ≤ k ≤ e`,
`d ∈ {1, 2}`) has exact cardinality `Nat.totient (2 ^ (e - k))`. -/
theorem card_twoPowUnitDeltaBucket {e : ℕ} (he : 3 ≤ e) {k d : ℕ} (hk : 2 ≤ k)
    (hke : k ≤ e) (hd : d = 1 ∨ d = 2) :
    (twoPowUnitDeltaBucket e k d).card = Nat.totient (2 ^ (e - k)) := by
  classical
  have hm_pos : 0 < 2 ^ (e - 2) := pow_pos two_pos _
  have hne2 : NeZero (2 ^ (e - 2)) := ⟨hm_pos.ne'⟩
  have hdiv : 2 ^ (e - k) ∣ 2 ^ (e - 2) := pow_dvd_pow 2 (by omega)
  let s₀ : ZMod 2 := if d = 1 then 0 else 1
  have hs₀ : (d = 1 ∧ s₀ = 0) ∨ (d = 2 ∧ s₀ = 1) := by
    rcases hd with rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, ite_eq_right (by decide)⟩
  have hcard_j :
      (Finset.univ.filter fun j : ZMod (2 ^ (e - 2)) ↦ addOrderOf j = 2 ^ (e - k)).card =
        Nat.totient (2 ^ (e - k)) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact card_addOrderOf_eq_totient hm_pos hdiv
  rw [← hcard_j]
  refine Finset.card_bij
    (fun u _ ↦ (unitsTwoPowMulEquiv (by omega : 2 ≤ e) u).toAdd.2)
    (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ hju ↦ ?_) (fun j hj ↦ ?_)
  · rw [mem_twoPowUnitDeltaBucket_iff he hk hke] at hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hu.2]
  · rw [mem_twoPowUnitDeltaBucket_iff he hk hke] at hu₁ hu₂
    have hs_eq :
        (unitsTwoPowMulEquiv (by omega : 2 ≤ e) u₁).toAdd.1 =
          (unitsTwoPowMulEquiv (by omega : 2 ≤ e) u₂).toAdd.1 := by
      rcases hu₁.1 with ⟨hd1, h₁⟩ | ⟨hd2, h₁⟩ <;>
        rcases hu₂.1 with ⟨hd1', h₂⟩ | ⟨hd2', h₂⟩
      · exact h₁.trans h₂.symm
      · omega
      · omega
      · exact h₁.trans h₂.symm
    apply (unitsTwoPowMulEquiv (by omega : 2 ≤ e)).injective
    apply Multiplicative.toAdd.injective
    exact Prod.ext hs_eq hju
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨(unitsTwoPowMulEquiv (by omega : 2 ≤ e)).symm (Multiplicative.ofAdd (s₀, j)), ?_, ?_⟩
    · rw [mem_twoPowUnitDeltaBucket_iff he hk hke]
      simp only [MulEquiv.apply_symm_apply, toAdd_ofAdd]
      exact ⟨hs₀, hj⟩
    · simp

/-- Every unit `u` in `ZMod.twoPowUnitDeltaBucket e k d` has order vector
`ZMod.vecDeltaTwoKD e k d`. -/
theorem vecDeltaUnit_eq_of_mem_twoPowUnitDeltaBucket {e k d : ℕ} (he : 3 ≤ e)
    {u : (ZMod (2 ^ e))ˣ} (hu : u ∈ twoPowUnitDeltaBucket e k d) :
    vecDeltaUnit u = vecDeltaTwoKD e k d := by
  obtain ⟨hk, hke, _⟩ := mem_twoPowUnitDeltaBucket_params he hu
  rw [mem_twoPowUnitDeltaBucket_iff he hk hke] at hu
  set e₂ := unitsTwoPowMulEquiv (by omega : 2 ≤ e)
  set s := (e₂ u).toAdd.1 with hs_def
  set j := (e₂ u).toAdd.2 with hj_def
  have hu_repr : u = (-1) ^ s.val * ZMod.unitFive ^ j.val := by
    have hinv := (unitsTwoPowMulEquiv_symm_apply (by omega : 2 ≤ e) (e₂ u).toAdd).symm
    simpa [e₂, s, j] using hinv.symm
  have hne2 : NeZero (2 ^ (e - 2)) := ⟨pow_ne_zero _ two_ne_zero⟩
  have hj_ord : 2 ^ (e - 2) / Nat.gcd (2 ^ (e - 2)) j.val = 2 ^ (e - k) := by
    have hcoe := ZMod.addOrderOf_coe j.val (pow_ne_zero (e - 2) two_ne_zero)
    rw [ZMod.natCast_zmod_val j] at hcoe
    rw [← hcoe]
    exact hu.2
  ext r
  simp only [vecDeltaUnit_apply, vecDeltaTwoKD_apply]
  have hr_le : r.1 + 1 ≤ e := Nat.succ_le_of_lt r.2
  have hrm : ZMod.unitsMap (pow_dvd_pow 2 hr_le) u =
      (-1 : (ZMod (2 ^ (r.1 + 1)))ˣ) ^ s.val *
        (ZMod.unitFive : (ZMod (2 ^ (r.1 + 1)))ˣ) ^ j.val := by
    conv_lhs => rw [hu_repr]
    rw [map_mul, map_pow, map_pow, unitsMap_neg_one, ZMod.unitsMap_unitFive (pow_dvd_pow 2 hr_le)]
  rw [hrm]
  rcases eq_or_ne r.1 0 with hr0 | hr0
  · rw [ite_eq_left hr0, hr0]
    have hsub : Subsingleton (ZMod (2 ^ (0 + 1)))ˣ := by
      have : Fintype.card (ZMod (2 ^ (0 + 1)))ˣ = 1 := by
        rw [ZMod.card_units_eq_totient]
        decide
      exact Fintype.card_le_one_iff_subsingleton.mp this.le
    exact orderOf_eq_one_iff.mpr (Subsingleton.elim _ 1)
  · rw [ite_eq_right hr0]
    have hm2 : 2 ≤ r.1 + 1 := by omega
    have hdisj : Disjoint
        (Subgroup.zpowers ((-1 : (ZMod (2 ^ (r.1 + 1)))ˣ) ^ s.val))
        (Subgroup.zpowers ((ZMod.unitFive : (ZMod (2 ^ (r.1 + 1)))ˣ) ^ j.val)) :=
      (ZMod.disjoint_zpowers_unitFive_neg_one (r.1 + 1)).symm.mono
        (Subgroup.zpowers_le_of_mem (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _))
        (Subgroup.zpowers_le_of_mem (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _))
    rw [orderOf_mul_eq_lcm_of_disjoint (Commute.all _ _) hdisj]
    have h5_ord : orderOf ((ZMod.unitFive : (ZMod (2 ^ (r.1 + 1)))ˣ) ^ j.val) =
        if r.1 + 1 ≤ k then 1 else 2 ^ (r.1 + 1 - k) := by
      rw [orderOf_pow, ZMod.orderOf_unitFive]
      have hdiv_sub := two_pow_div_gcd_of_eq (b := r.1 + 1 - 2) (a := e - 2) (c := e - k)
        (n := j.val) (by omega) (by omega) hj_ord
      have hiff : r.1 + 1 - 2 ≤ e - 2 - (e - k) ↔ r.1 + 1 ≤ k := by omega
      have hsub_eq : r.1 + 1 - 2 - (e - 2 - (e - k)) = r.1 + 1 - k := by omega
      simp only [hiff, hsub_eq] at hdiv_sub
      exact hdiv_sub
    rw [h5_ord]
    rcases hu.1 with ⟨rfl, hs0⟩ | ⟨rfl, hs1⟩
    · have hsval : s.val = 0 := by rw [hs0, ZMod.val_zero]
      rw [hsval, pow_zero, orderOf_one, Nat.lcm_one_left]
    · have hsval : s.val = 1 := by rw [hs1, ZMod.val_one'' (by decide)]
      have h4le : 4 ≤ 2 ^ (r.1 + 1) := by
        calc
          4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (r.1 + 1) := Nat.pow_le_pow_right two_pos hm2
      have hneg_ord : orderOf (-1 : (ZMod (2 ^ (r.1 + 1)))ˣ) = 2 := by
        have hnt : Nontrivial (ZMod (2 ^ (r.1 + 1))) := ZMod.nontrivial_iff.mpr (by omega)
        rw [Units.orderOf_neg_one, ZMod.ringChar_zmod_n, ite_eq_right (by omega)]
      rw [hsval, pow_one, hneg_ord]
      split_ifs with hrk
      · exact Nat.lcm_one_right 2
      · have hdvd2 : 2 ∣ 2 ^ (r.1 + 1 - k) := dvd_pow_self 2 (by omega)
        exact Nat.lcm_eq_right hdvd2

/-- For `3 ≤ e`, every unit `u : (ZMod (2 ^ e))ˣ` satisfies
`vecDeltaUnit u = vecDeltaTwoKD e k d` for some `2 ≤ k ≤ e` and `d ∈ {1, 2}`. -/
theorem exists_vecDeltaUnit_two_eq_vecDeltaTwoKD {e : ℕ} (he : 3 ≤ e)
    (u : (ZMod (2 ^ e))ˣ) :
    ∃ k d, 2 ≤ k ∧ k ≤ e ∧ (d = 1 ∨ d = 2) ∧ vecDeltaUnit u = vecDeltaTwoKD e k d := by
  have huniv : u ∈ ({1, 2} : Finset ℕ).biUnion
      (fun d ↦ (Finset.Icc 2 e).biUnion (fun k ↦ twoPowUnitDeltaBucket e k d)) := by
    rw [biUnion_biUnion_twoPowUnitDeltaBucket he]
    exact Finset.mem_univ u
  simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at huniv
  obtain ⟨d, hd, k, ⟨hk, hke⟩, hu⟩ := huniv
  exact ⟨k, d, hk, hke, hd, vecDeltaUnit_eq_of_mem_twoPowUnitDeltaBucket he hu⟩

private lemma vecDeltaTwoKD_eq_iff {e : ℕ} (he : 3 ≤ e)
    {k₁ d₁ k₂ d₂ : ℕ} (hk₁ : 2 ≤ k₁) (hke₁ : k₁ ≤ e) (hd₁ : d₁ = 1 ∨ d₁ = 2)
    (hk₂ : 2 ≤ k₂) (hke₂ : k₂ ≤ e) (hd₂ : d₂ = 1 ∨ d₂ = 2) :
    vecDeltaTwoKD e k₁ d₁ = vecDeltaTwoKD e k₂ d₂ ↔
      d₁ = d₂ ∧ (k₁ = k₂ ∨
        (d₁ = 2 ∧ (k₁ = e - 1 ∨ k₁ = e) ∧ (k₂ = e - 1 ∨ k₂ = e))) := by
  constructor
  · intro heq
    have hcoord2 := congrArg (fun f ↦ f ⟨1, by omega⟩) heq
    simp only [vecDeltaTwoKD_apply] at hcoord2
    have hd_eq : d₁ = d₂ := by
      simpa [show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) + 1 ≤ k₁ by omega,
        show (1 : ℕ) + 1 ≤ k₂ by omega] using hcoord2
    subst hd_eq
    refine ⟨rfl, ?_⟩
    have hlast := congrArg (fun f ↦ f ⟨e - 1, by omega⟩) heq
    simp only [vecDeltaTwoKD_apply, show e - 1 ≠ 0 by omega, ↓reduceIte,
      show e - 1 + 1 = e by omega] at hlast
    rcases hd₁ with rfl | rfl
    · left
      by_cases h₁ : e ≤ k₁ <;> by_cases h₂ : e ≤ k₂
      · omega
      · rw [ite_eq_left h₁, ite_eq_right h₂] at hlast
        have hlt : 1 < 2 ^ (e - k₂) := one_lt_pow₀ (by decide) (by omega)
        omega
      · rw [ite_eq_right h₁, ite_eq_left h₂] at hlast
        have hlt : 1 < 2 ^ (e - k₁) := one_lt_pow₀ (by decide) (by omega)
        omega
      · rw [ite_eq_right h₁, ite_eq_right h₂] at hlast
        have hexp : e - k₁ = e - k₂ := Nat.pow_right_injective le_rfl hlast
        omega
    · by_cases h₁ : k₁ = e - 1 ∨ k₁ = e
      · have lhs_eq : (if e ≤ k₁ then 2 else 2 ^ (e - k₁)) = 2 := by
          rcases h₁ with hk1 | hk1
          · rw [ite_eq_right (by omega), show e - k₁ = 1 by omega, pow_one]
          · rw [ite_eq_left (by omega)]
        rw [lhs_eq] at hlast
        have h₂ : k₂ = e - 1 ∨ k₂ = e := by
          by_cases he2 : e ≤ k₂
          · right; omega
          · rw [ite_eq_right he2] at hlast
            have hpow : 2 ^ (e - k₂) = 2 ^ 1 := hlast.symm.trans (pow_one 2).symm
            have hexp := Nat.pow_right_injective le_rfl hpow
            left; omega
        exact Or.inr ⟨rfl, h₁, h₂⟩
      · left
        have lhs_eq : (if e ≤ k₁ then 2 else 2 ^ (e - k₁)) = 2 ^ (e - k₁) :=
          ite_eq_right (by omega)
        have h₄ : 4 ≤ 2 ^ (e - k₁) := by
          calc
            4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (e - k₁) := Nat.pow_le_pow_right two_pos (by omega)
        have h₂ : ¬ (k₂ = e - 1 ∨ k₂ = e) := by
          rintro (hk2 | hk2)
          · rw [lhs_eq, ite_eq_right (by omega), show e - k₂ = 1 by omega, pow_one] at hlast
            omega
          · rw [lhs_eq, ite_eq_left (by omega)] at hlast
            omega
        rw [lhs_eq, ite_eq_right (by omega)] at hlast
        have hexp := Nat.pow_right_injective le_rfl hlast
        omega
  · rintro ⟨rfl, hkk⟩
    rcases hkk with rfl | ⟨rfl, h₁, h₂⟩
    · rfl
    · rcases h₁ with hk1 | hk1 <;> rcases h₂ with hk2 | hk2
      · rw [hk1, hk2]
      · rw [hk1, hk2]; exact vecDeltaTwoKD_pred_two e
      · rw [hk1, hk2]; exact (vecDeltaTwoKD_pred_two e).symm
      · rw [hk1, hk2]

private lemma filter_vecDeltaUnit_eq_bucket {e : ℕ} (he : 3 ≤ e) {k d : ℕ}
    (hk : 2 ≤ k) (hke : k ≤ e) (hd : d = 1 ∨ d = 2)
    (hnot : ¬ (d = 2 ∧ (k = e - 1 ∨ k = e))) :
    Finset.univ.filter (fun u : (ZMod (2 ^ e))ˣ ↦ vecDeltaUnit u = vecDeltaTwoKD e k d) =
      twoPowUnitDeltaBucket e k d := by
  ext u
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨_, hvec⟩
    have huniv : u ∈ ({1, 2} : Finset ℕ).biUnion
        (fun d' ↦ (Finset.Icc 2 e).biUnion (fun k' ↦ twoPowUnitDeltaBucket e k' d')) := by
      rw [biUnion_biUnion_twoPowUnitDeltaBucket he]
      exact Finset.mem_univ u
    simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at huniv
    obtain ⟨d', hd', k', ⟨hk', hke'⟩, hu'⟩ := huniv
    have hvec' := vecDeltaUnit_eq_of_mem_twoPowUnitDeltaBucket he hu'
    have heq := (vecDeltaTwoKD_eq_iff he hk' hke' hd' hk hke hd).mp (hvec'.symm.trans hvec)
    rcases heq with ⟨rfl, rfl | ⟨rfl, _, hbad⟩⟩
    · exact hu'
    · exact absurd ⟨rfl, hbad⟩ hnot
  · intro hu
    exact ⟨Finset.mem_univ u, vecDeltaUnit_eq_of_mem_twoPowUnitDeltaBucket he hu⟩

private lemma filter_vecDeltaUnit_eq_two_pred_union {e : ℕ} (he : 3 ≤ e) :
    Finset.univ.filter (fun u : (ZMod (2 ^ e))ˣ ↦ vecDeltaUnit u = vecDeltaTwoKD e e 2) =
      twoPowUnitDeltaBucket e (e - 1) 2 ∪ twoPowUnitDeltaBucket e e 2 := by
  ext u
  rw [Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨_, hvec⟩
    have huniv : u ∈ ({1, 2} : Finset ℕ).biUnion
        (fun d' ↦ (Finset.Icc 2 e).biUnion (fun k' ↦ twoPowUnitDeltaBucket e k' d')) := by
      rw [biUnion_biUnion_twoPowUnitDeltaBucket he]
      exact Finset.mem_univ u
    simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at huniv
    obtain ⟨d', hd', k', ⟨hk', hke'⟩, hu'⟩ := huniv
    have hvec' := vecDeltaUnit_eq_of_mem_twoPowUnitDeltaBucket he hu'
    have heq := (vecDeltaTwoKD_eq_iff he hk' hke' hd' (by omega : 2 ≤ e) le_rfl (Or.inr rfl)).mp
      (hvec'.symm.trans hvec)
    rcases heq with ⟨rfl, rfl | ⟨_, hk'_or, _⟩⟩
    · exact Or.inr hu'
    · rcases hk'_or with hk'_pred | hk'_e
      · rw [hk'_pred] at hu'; exact Or.inl hu'
      · rw [hk'_e] at hu'; exact Or.inr hu'
  · rintro (hu | hu)
    · refine ⟨Finset.mem_univ u, ?_⟩
      rw [vecDeltaUnit_eq_of_mem_twoPowUnitDeltaBucket he hu, vecDeltaTwoKD_pred_two]
    · exact ⟨Finset.mem_univ u, vecDeltaUnit_eq_of_mem_twoPowUnitDeltaBucket he hu⟩

/-- For `3 ≤ e`, `2 ≤ k ≤ e`, and `d ∈ {1, 2}`, the exact number of units
`u : (ZMod (2 ^ e))ˣ` satisfying `vecDeltaUnit u = vecDeltaTwoKD e k d` is `2` when
`d = 2 ∧ (k = e - 1 ∨ k = e)` and `Nat.totient (2 ^ (e - k))` otherwise. -/
theorem card_vecDeltaUnit_two_eq_vecDeltaTwoKD {e : ℕ} (he : 3 ≤ e) (k d : ℕ)
    (hk : 2 ≤ k) (hke : k ≤ e) (hd : d = 1 ∨ d = 2) :
    Nat.card {u : (ZMod (2 ^ e))ˣ // vecDeltaUnit u = vecDeltaTwoKD e k d} =
      if d = 2 ∧ (k = e - 1 ∨ k = e) then 2 else Nat.totient (2 ^ (e - k)) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  split_ifs with hspecial
  · rcases hspecial with ⟨rfl, hk_or⟩
    have hvec_eq : vecDeltaTwoKD e k 2 = vecDeltaTwoKD e e 2 := by
      rcases hk_or with rfl | rfl
      · exact vecDeltaTwoKD_pred_two e
      · rfl
    rw [hvec_eq, filter_vecDeltaUnit_eq_two_pred_union he]
    have hdisj : Disjoint (twoPowUnitDeltaBucket e (e - 1) 2) (twoPowUnitDeltaBucket e e 2) := by
      refine @twoPowUnitDeltaBucket_pairwiseDisjoint e he (2, e - 1) ?_ (2, e) ?_ ?_
      · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_Icc]
        exact ⟨Or.inr trivial, by omega, by omega⟩
      · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_Icc]
        exact ⟨Or.inr trivial, by omega, le_rfl⟩
      · intro h
        have h2 := congrArg Prod.snd h
        dsimp at h2
        omega
    rw [Finset.card_union_of_disjoint hdisj,
      card_twoPowUnitDeltaBucket he (by omega : 2 ≤ e - 1) (by omega) (Or.inr rfl),
      card_twoPowUnitDeltaBucket he (by omega : 2 ≤ e) le_rfl (Or.inr rfl),
      show e - (e - 1) = 1 by omega, Nat.sub_self, pow_zero, pow_one]
    decide
  · rw [filter_vecDeltaUnit_eq_bucket he hk hke hd hspecial]
    exact card_twoPowUnitDeltaBucket he hk hke hd

/-- **Erratum 1 counterexample (`k = e`, `d = 2`)**: for every `e ≥ 3`, the fiber of
`vecDeltaTwoKD e e 2` in `(ZMod (2 ^ e))ˣ` has cardinality `2` (comprising both `-1` and
`-5 ^ (2 ^ (e - 3))`), whereas the literal formula predicts `Nat.totient (2 ^ (e - e)) = 1`. -/
theorem erratum_lemma1_4_iii_fiber_two_e {e : ℕ} (he : 3 ≤ e) :
    Nat.card {u : (ZMod (2 ^ e))ˣ // vecDeltaUnit u = vecDeltaTwoKD e e 2} = 2 ∧
      Nat.card {u : (ZMod (2 ^ e))ˣ // vecDeltaUnit u = vecDeltaTwoKD e e 2} ≠
        Nat.totient (2 ^ (e - e)) := by
  have hcard := card_vecDeltaUnit_two_eq_vecDeltaTwoKD he e 2 (by omega) le_rfl (Or.inr rfl)
  rw [ite_eq_left ⟨rfl, Or.inr rfl⟩] at hcard
  refine ⟨hcard, ?_⟩
  rw [hcard, Nat.sub_self, pow_zero, Nat.totient_one]
  decide

/-- **Erratum 1 counterexample (`k = e - 1`, `d = 2`)**: for every `e ≥ 3`, the fiber of
`vecDeltaTwoKD e (e - 1) 2` in `(ZMod (2 ^ e))ˣ` has cardinality `2`, whereas the literal
formula predicts `Nat.totient (2 ^ (e - (e - 1))) = 1`. -/
theorem erratum_lemma1_4_iii_fiber_two_pred {e : ℕ} (he : 3 ≤ e) :
    Nat.card {u : (ZMod (2 ^ e))ˣ // vecDeltaUnit u = vecDeltaTwoKD e (e - 1) 2} = 2 ∧
      Nat.card {u : (ZMod (2 ^ e))ˣ // vecDeltaUnit u = vecDeltaTwoKD e (e - 1) 2} ≠
        Nat.totient (2 ^ (e - (e - 1))) := by
  have hcard :=
    card_vecDeltaUnit_two_eq_vecDeltaTwoKD he (e - 1) 2 (by omega) (by omega) (Or.inr rfl)
  rw [ite_eq_left ⟨rfl, Or.inl rfl⟩] at hcard
  refine ⟨hcard, ?_⟩
  rw [hcard, show e - (e - 1) = 1 by omega, pow_one, show Nat.totient 2 = 1 by decide]
  decide

end LemmaOneFourIIIAndErratum

end ZMod

end Papers.arxiv_math_0612500
