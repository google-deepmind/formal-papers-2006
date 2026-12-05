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

public import Papers.arxiv_math_0612500.CyclicPGroupDelta
public import Papers.arxiv_math_0612500.Defs
public import Papers.arxiv_math_0612500.Preliminaries

import Mathlib.Algebra.Field.GeomSum

/-!
# Element Systems over Finite Cyclic `p`-Groups

Formalization of the second half of Section 2 (*Cycle `p`-group*) of Junqin Li, Shouchuan Zhang,
Hengtai Wang, and Min Wu, *Classification of Element Systems over Finite Commutative Groups*
(`arXiv:math/0612500v3`, `main.tex`): the exponent functions `f_p` and `f_2`, the fixed-point
count formulas via modular unit order vectors, per-cycle-partition automorphism averages,
Theorem 2.4, and Corollaries 2.5, 2.6, and 2.7.

## Main declarations

All declarations reside in `namespace Papers.arxiv_math_0612500`:

- Exponent functions: `ZMod.fPrimePow` (`_def`, `_e_eq`, `_eq_zero_of_lt`), `ZMod.fTwoPow` (`_def`,
  `_one_right`, `_e_one`, `_e_of_ne_one`, `_e_two`, `_of_ne_one_of_ne`).
- Automorphisms, fixed points, and averages: `MulAut.zmodUnitsEquiv` (`_def`, `_symm_apply`,
  `_apply_mul`, `pow_zmodUnitsEquiv_symm_apply`), `ZMod.card_mul_eq_zero`,
  `ZMod.prod_card_fixedBy_eq_pow_fPrimePow`, `ZMod.prod_card_fixedBy_eq_pow_fTwoPow`,
  `CommGroup.card_fixedBy_esc_cyclicPrimePow_of_vecDeltaUnit_eq`,
  `CommGroup.card_fixedBy_esc_cyclicTwoPow_of_mem_bucket`,
  `CommGroup.sum_mulAut_card_fixedBy_cyclicPrimePow_odd`,
  `CommGroup.sum_mulAut_card_fixedBy_cyclicPrimePow_two`.
- Main counting formulas: `CommGroup.escCount_cyclic_primePow_of_odd_or_le_two` (`_eq`),
  `CommGroup.escCount_cyclic_twoPow_three_le` (`_eq`),
  `CommGroup.escCount_cyclic_primePow_one_of_odd_or_le_two`, `CommGroup.escCount_cyclic_twoPow_one`,
  `CommGroup.escCount_cyclic_primePow_two_of_odd`, `CommGroup.escCount_cyclic_four_two`,
  `CommGroup.escCount_cyclic_two_two`, `CommGroup.escCount_cyclic_twoPow_two`,
  `CommGroup.escCount_cyclic_prime`.

## Source correspondence (`main.tex`, Section 2)

- Fixed-point setup (Eqs. (2.2)–(2.5')):
  `MulAut.zmodUnitsEquiv`, `ZMod.prod_card_fixedBy_eq_pow_fPrimePow`,
  `ZMod.prod_card_fixedBy_eq_pow_fTwoPow`,
  `CommGroup.card_fixedBy_esc_cyclicPrimePow_of_vecDeltaUnit_eq`,
  `CommGroup.card_fixedBy_esc_cyclicTwoPow_of_mem_bucket`.
- Exponents (Eqs. (2.8), (2.11)–(2.13)):
  `ZMod.fPrimePow`, `ZMod.fTwoPow`.
- Theorem 2.4: `CommGroup.escCount_cyclic_primePow_of_odd_or_le_two`,
  `CommGroup.escCount_cyclic_primePow_of_odd_or_le_two_eq`,
  `CommGroup.escCount_cyclic_twoPow_three_le`, `CommGroup.escCount_cyclic_twoPow_three_le_eq`.
- Corollaries 2.5, 2.6, 2.7:
  `CommGroup.escCount_cyclic_primePow_one_of_odd_or_le_two`, `CommGroup.escCount_cyclic_twoPow_one`,
  `CommGroup.escCount_cyclic_primePow_two_of_odd`, `CommGroup.escCount_cyclic_four_two`,
  `CommGroup.escCount_cyclic_two_two`, `CommGroup.escCount_cyclic_twoPow_two`,
  `CommGroup.escCount_cyclic_prime`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_math_0612500

namespace ZMod

/-! ### Exponent functions `f_p` and `f_2` -/

/-- Exponent function `f_p(lam, vecDelta_e^{(k, d)})` appearing in the fixed-point count for
cyclic `p`-groups when `p` is an odd prime or `e ≤ 2`. -/
def fPrimePow (p e n : ℕ) (lam : ℕ → ℕ) (k d : ℕ) : ℕ :=
  (∑ s ∈ Finset.range (e - k),
      (k + s) * ∑ t ∈ (Finset.Icc 1 (n / (p ^ s * d))).filter (fun t ↦ Nat.Coprime t p),
        lam (t * p ^ s * d)) +
    e * ∑ t ∈ Finset.Icc 1 (n / (p ^ (e - k) * d)), lam (t * (p ^ (e - k) * d))

/-- Definitional unfolding of `ZMod.fPrimePow`. -/
theorem fPrimePow_def (p e n : ℕ) (lam : ℕ → ℕ) (k d : ℕ) :
    fPrimePow p e n lam k d =
      (∑ s ∈ Finset.range (e - k),
          (k + s) * ∑ t ∈ (Finset.Icc 1 (n / (p ^ s * d))).filter (fun t ↦ Nat.Coprime t p),
            lam (t * p ^ s * d)) +
        e * ∑ t ∈ Finset.Icc 1 (n / (p ^ (e - k) * d)), lam (t * (p ^ (e - k) * d)) := rfl

/-- At `k = e`, `ZMod.fPrimePow p e n lam e d` simplifies to `e * ∑ t ∈ Icc 1 (n / d), lam (t * d)`.
-/
@[simp] theorem fPrimePow_e_eq (p e n : ℕ) (lam : ℕ → ℕ) (d : ℕ) :
    fPrimePow p e n lam e d = e * ∑ t ∈ Finset.Icc 1 (n / d), lam (t * d) := by simp [fPrimePow_def]

private lemma div_pow_mul_eq_zero_of_lt {p n d s : ℕ} (hd : n < d) : n / (p ^ s * d) = 0 := by
  rcases Nat.eq_zero_or_pos (p ^ s * d) with h0 | hpos; · rw [h0, Nat.div_zero]
  · refine Nat.div_eq_of_lt (lt_of_lt_of_le hd (Nat.le_mul_of_pos_left d ?_))
    rcases Nat.eq_zero_or_pos s with rfl | _; · simp
    · exact Nat.one_le_iff_ne_zero.mpr (fun h ↦ by simp [h] at hpos)

/-- Whenever `n < d`, `ZMod.fPrimePow p e n lam k d` vanishes. -/
theorem fPrimePow_eq_zero_of_lt {p e n : ℕ} (lam : ℕ → ℕ) {k d : ℕ} (hd : n < d) :
    fPrimePow p e n lam k d = 0 := by
  rw [fPrimePow_def]; simp only [div_pow_mul_eq_zero_of_lt hd]; simp

/-- Exponent function `f_2(lam, vecDelta_e^{(k, d)})` appearing in the fixed-point count for
cyclic `2`-groups with `e ≥ 3`. -/
def fTwoPow (e n : ℕ) (lam : ℕ → ℕ) (k d : ℕ) : ℕ :=
  if d = 1 then fPrimePow 2 e n lam k 1
  else if k = e then
    (∑ t ∈ (Finset.Icc 1 n).filter (fun t ↦ Nat.Coprime t 2), lam t) +
      e * ∑ t ∈ Finset.Icc 1 (n / 2), lam (2 * t)
  else
    (∑ t ∈ (Finset.Icc 1 n).filter (fun t ↦ Nat.Coprime t 2), lam t) +
      (∑ s ∈ Finset.Ico 1 (e - k),
        (k + s) * ∑ t ∈ (Finset.Icc 1 (n / 2 ^ s)).filter (fun t ↦ Nat.Coprime t 2),
          lam (t * 2 ^ s)) +
      e * ∑ t ∈ Finset.Icc 1 (n / 2 ^ (e - k)), lam (t * 2 ^ (e - k))

/-- Definitional unfolding of `ZMod.fTwoPow`. -/
theorem fTwoPow_def (e n : ℕ) (lam : ℕ → ℕ) (k d : ℕ) :
    fTwoPow e n lam k d =
      if d = 1 then fPrimePow 2 e n lam k 1
      else if k = e then
        (∑ t ∈ (Finset.Icc 1 n).filter (fun t ↦ Nat.Coprime t 2), lam t) +
          e * ∑ t ∈ Finset.Icc 1 (n / 2), lam (2 * t)
      else
        (∑ t ∈ (Finset.Icc 1 n).filter (fun t ↦ Nat.Coprime t 2), lam t) +
          (∑ s ∈ Finset.Ico 1 (e - k),
            (k + s) * ∑ t ∈ (Finset.Icc 1 (n / 2 ^ s)).filter (fun t ↦ Nat.Coprime t 2),
              lam (t * 2 ^ s)) +
          e * ∑ t ∈ Finset.Icc 1 (n / 2 ^ (e - k)), lam (t * 2 ^ (e - k)) := rfl

/-- Evaluation of `ZMod.fTwoPow` at `d = 1`. -/
@[simp] theorem fTwoPow_one_right (e n : ℕ) (lam : ℕ → ℕ) (k : ℕ) :
    fTwoPow e n lam k 1 = fPrimePow 2 e n lam k 1 := ite_eq_left rfl

/-- At `k = e` and `d = 1`, `ZMod.fTwoPow e n lam e 1` equals `e * ∑ t ∈ Icc 1 n, lam t`. -/
theorem fTwoPow_e_one (e n : ℕ) (lam : ℕ → ℕ) :
    fTwoPow e n lam e 1 = e * ∑ t ∈ Finset.Icc 1 n, lam t := by
  simp [fTwoPow_one_right, fPrimePow_e_eq]

/-- Evaluation of `ZMod.fTwoPow` at `k = e` and `d ≠ 1`. -/
theorem fTwoPow_e_of_ne_one (e n : ℕ) (lam : ℕ → ℕ) {d : ℕ} (hd : d ≠ 1) :
    fTwoPow e n lam e d =
      (∑ t ∈ (Finset.Icc 1 n).filter (fun t ↦ Nat.Coprime t 2), lam t) +
        e * ∑ t ∈ Finset.Icc 1 (n / 2), lam (2 * t) := by
  rw [fTwoPow_def, ite_eq_right hd, ite_eq_left rfl]

/-- Evaluation of `ZMod.fTwoPow` at `k = e` and `d = 2`. -/
@[simp] theorem fTwoPow_e_two (e n : ℕ) (lam : ℕ → ℕ) :
    fTwoPow e n lam e 2 =
      (∑ t ∈ (Finset.Icc 1 n).filter (fun t ↦ Nat.Coprime t 2), lam t) +
        e * ∑ t ∈ Finset.Icc 1 (n / 2), lam (2 * t) := fTwoPow_e_of_ne_one e n lam (by decide)

/-- Evaluation of `ZMod.fTwoPow` at `d ≠ 1` and `k ≠ e`. -/
theorem fTwoPow_of_ne_one_of_ne (e n : ℕ) (lam : ℕ → ℕ) {k d : ℕ} (hd : d ≠ 1) (hk : k ≠ e) :
    fTwoPow e n lam k d =
      (∑ t ∈ (Finset.Icc 1 n).filter (fun t ↦ Nat.Coprime t 2), lam t) +
        (∑ s ∈ Finset.Ico 1 (e - k),
          (k + s) * ∑ t ∈ (Finset.Icc 1 (n / 2 ^ s)).filter (fun t ↦ Nat.Coprime t 2),
            lam (t * 2 ^ s)) +
        e * ∑ t ∈ Finset.Icc 1 (n / 2 ^ (e - k)), lam (t * 2 ^ (e - k)) := by
  rw [fTwoPow_def, ite_eq_right hd, ite_eq_right hk]

end ZMod

namespace MulAut

/-! ### Automorphisms of `Multiplicative (ZMod m)` -/

/-- Canonical multiplicative equivalence `MulAut (Multiplicative (ZMod m)) ≃* (ZMod m)ˣ`
identifying an automorphism of `Multiplicative (ZMod m)` with multiplication by a unit in
`ZMod m`. -/
def zmodUnitsEquiv (m : ℕ) : MulAut (Multiplicative (ZMod m)) ≃* (ZMod m)ˣ :=
  (MulAutMultiplicative (ZMod m)).trans (ZMod.AddAutEquivUnits m).toMultiplicative

/-- Definitional unfolding of `MulAut.zmodUnitsEquiv`. -/
theorem zmodUnitsEquiv_def (m : ℕ) :
    zmodUnitsEquiv m =
      (MulAutMultiplicative (ZMod m)).trans (ZMod.AddAutEquivUnits m).toMultiplicative := rfl

/-- Applying the inverse of `MulAut.zmodUnitsEquiv m` to a unit `u : (ZMod m)ˣ` acts as
multiplication by `(u : ZMod m)` on `ZMod m`. -/
@[simp] theorem zmodUnitsEquiv_symm_apply (m : ℕ) (u : (ZMod m)ˣ) (x : Multiplicative (ZMod m)) :
    (zmodUnitsEquiv m).symm u x = Multiplicative.ofAdd ((u : ZMod m) * x.toAdd) := rfl

/-- Applying `MulAut.zmodUnitsEquiv m ψ` multiplies `x.toAdd` by `(ψ x).toAdd`. -/
@[simp] theorem zmodUnitsEquiv_apply_mul (m : ℕ) (ψ : MulAut (Multiplicative (ZMod m)))
    (x : Multiplicative (ZMod m)) : (zmodUnitsEquiv m ψ : ZMod m) * x.toAdd = (ψ x).toAdd := by
  have h := congrArg (fun f : MulAut (Multiplicative (ZMod m)) ↦ (f x).toAdd)
    ((zmodUnitsEquiv m).symm_apply_apply ψ)
  simpa only [zmodUnitsEquiv_symm_apply, toAdd_ofAdd] using h

/-- Iterating `(MulAut.zmodUnitsEquiv m).symm u` `r` times acts as multiplication by
`(u : ZMod m) ^ r`. -/
theorem pow_zmodUnitsEquiv_symm_apply (m : ℕ) (u : (ZMod m)ˣ) (r : ℕ)
    (x : Multiplicative (ZMod m)) :
    ((zmodUnitsEquiv m).symm u ^ r) x = Multiplicative.ofAdd (((u : ZMod m) ^ r) * x.toAdd) := by
  rw [← map_pow (zmodUnitsEquiv m).symm u r, zmodUnitsEquiv_symm_apply, Units.val_pow_eq_pow_val]

end MulAut

namespace ZMod

/-! ### Fixed-point counts and exponent bridge: Eqs. (2.2)–(2.5'), (2.16), (2.17) -/

/-- For `0 < m` and `a : ZMod m`, the number of solutions `x : ZMod m` to `a * x = 0` is
`m.gcd a.val`. -/
theorem card_mul_eq_zero {m : ℕ} (hm : 0 < m) (a : ZMod m) :
    Nat.card {x : ZMod m // a * x = 0} = m.gcd a.val := by
  have hne : NeZero m := ⟨hm.ne'⟩
  have heq : {x : ZMod m // a * x = 0} ≃ (nsmulAddMonoidHom a.val : ZMod m →+ ZMod m).ker :=
    Equiv.subtypeEquivRight fun x ↦ by
      rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, nsmul_eq_mul, ZMod.natCast_zmod_val]
  rw [Nat.card_congr heq, IsAddCyclic.card_nsmulAddMonoidHom_ker, Nat.card_zmod]

private lemma card_fixedBy_pow_zmodUnitsEquiv_symm {m : ℕ} (hm : 0 < m) (u : (ZMod m)ˣ)
    (r : ℕ) : Nat.card {g : Multiplicative (ZMod m) // ((MulAut.zmodUnitsEquiv m).symm u ^ r) g =
      g} = m.gcd (((u : ZMod m) ^ r - 1 : ZMod m).val) := by
  have hfix : {g : Multiplicative (ZMod m) // ((MulAut.zmodUnitsEquiv m).symm u ^ r) g = g} ≃
      {x : ZMod m // ((u : ZMod m) ^ r - 1) * x = 0} :=
    { toFun := fun g ↦ ⟨g.1.toAdd, by
        have hg := congrArg Multiplicative.toAdd g.2
        rw [MulAut.pow_zmodUnitsEquiv_symm_apply, toAdd_ofAdd] at hg
        rw [sub_mul, one_mul, sub_eq_zero, hg]⟩
      invFun := fun x ↦ ⟨Multiplicative.ofAdd x.1, by
        rw [MulAut.pow_zmodUnitsEquiv_symm_apply, toAdd_ofAdd]
        congr 1; exact sub_eq_zero.mp (by simpa [sub_mul, one_mul] using x.2)⟩
      left_inv := fun g ↦ Subtype.ext (ofAdd_toAdd g.1)
      right_inv := fun x ↦ Subtype.ext (toAdd_ofAdd x.1) }
  rw [Nat.card_congr hfix, card_mul_eq_zero hm]

private lemma prime_pow_dvd_pow_sub_one_val_iff {p e j r : ℕ} (hp : p.Prime)
    (hj : 1 ≤ j) (hje : j ≤ e) (u : (ZMod (p ^ e))ˣ) :
    p ^ j ∣ (((u : ZMod (p ^ e)) ^ r - 1 : ZMod (p ^ e)).val) ↔
      vecDeltaUnit u ⟨j - 1, by omega⟩ ∣ r := by
  have hne_e : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have hne_j : NeZero (p ^ j) := ⟨pow_ne_zero j hp.ne_zero⟩
  have hdvd : p ^ j ∣ p ^ e := pow_dvd_pow p hje
  let a : ZMod (p ^ e) := (u : ZMod (p ^ e)) ^ r - 1
  have hcast : (p ^ j ∣ a.val) ↔ ((ZMod.castHom hdvd (ZMod (p ^ j)) a) = 0) := by
    rw [← ZMod.natCast_eq_zero_iff a.val (p ^ j), ← ZMod.cast_natCast hdvd a.val,
      ZMod.natCast_zmod_val, ZMod.castHom_apply]
  have hmap : ZMod.castHom hdvd (ZMod (p ^ j)) a =
      ((ZMod.unitsMap hdvd u ^ r : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)) - 1 := by
    simp only [a, map_sub, map_pow, map_one, Units.val_pow_eq_pow_val, ZMod.unitsMap_val,
      ZMod.castHom_apply]
  rw [hcast, hmap, sub_eq_zero, ← Units.val_one, ← Units.ext_iff, ← orderOf_dvd_iff_pow_eq_one]
  simp only [vecDeltaUnit_apply]
  have heq_map : ∀ {m : ℕ} (hm : m = j) (h : p ^ m ∣ p ^ e),
      orderOf (ZMod.unitsMap h u) = orderOf (ZMod.unitsMap hdvd u) := by rintro m rfl h; rfl
  exact (iff_of_eq (congrArg (· ∣ r)
    (heq_map (Nat.sub_add_cancel hj) (pow_dvd_pow p (by omega))))).symm

private lemma gcd_prime_pow_eq_pow_of_dvd_and_not_dvd {p e v x : ℕ} (hp : p.Prime)
    (hve : v ≤ e) (hdvd : p ^ v ∣ x) (hmax : v = e ∨ ¬ p ^ (v + 1) ∣ x) :
    (p ^ e).gcd x = p ^ v := by
  obtain ⟨w, hwe, hw⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p ^ e) x)
  have hvw : v ≤ w := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
    (hw ▸ Nat.dvd_gcd (pow_dvd_pow p hve) hdvd)
  have hwv : w ≤ v := by
    rcases hmax with rfl | hnot; · exact hwe
    · by_contra hlt
      exact hnot (((pow_dvd_pow p (by omega : v + 1 ≤ w)).trans hw.symm.dvd).trans
        (Nat.gcd_dvd_right (p ^ e) x))
  rw [hw, le_antisymm hwv hvw]

private lemma eq_of_prime_pow_mul_eq_local {p a d a' d' : ℕ} (hp : p.Prime)
    (hpd : ¬ p ∣ d) (hpd' : ¬ p ∣ d') (heq : p ^ a * d = p ^ a' * d') : a = a' ∧ d = d' := by
  have ha : a = a' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdvd : p ^ (a + 1) ∣ p ^ a * d := heq ▸ (pow_dvd_pow p hlt).trans (dvd_mul_right _ _)
      rw [pow_succ, mul_dvd_mul_iff_left (pow_pos hp.pos a).ne'] at hdvd; exact hpd hdvd
    · have hdvd : p ^ (a' + 1) ∣ p ^ a' * d' :=
        heq.symm ▸ (pow_dvd_pow p hgt).trans (dvd_mul_right _ _)
      rw [pow_succ, mul_dvd_mul_iff_left (pow_pos hp.pos a').ne'] at hdvd; exact hpd' hdvd
  subst ha; exact ⟨rfl, Nat.mul_left_cancel (pow_pos hp.pos _) heq⟩

private lemma not_pow_dvd_of_coprime {p t s hi d : ℕ} (hp : p.Prime) (hd : 0 < d)
    (hs : s < hi) (hcop : Nat.Coprime t p) : ¬ p ^ hi * d ∣ t * p ^ s * d := by
  intro hdiv
  have hpsd_pos : 0 < p ^ s * d := Nat.mul_pos (pow_pos hp.pos s) hd
  have hdiv' : p ^ (s + 1) * d ∣ (p ^ s * d) * t :=
    (mul_dvd_mul_right (pow_dvd_pow p (Nat.succ_le_of_lt hs)) d).trans
      ((by ring : t * p ^ s * d = (p ^ s * d) * t) ▸ hdiv)
  rw [(by rw [pow_succ]; ring : p ^ (s + 1) * d = (p ^ s * d) * p),
    mul_dvd_mul_iff_left hpsd_pos.ne'] at hdiv'
  exact hp.coprime_iff_not_dvd.mp hcop.symm hdiv'

private lemma factorization_mul_prime_pow {p t s : ℕ} (hp : p.Prime) (ht : 0 < t)
    (hcop : Nat.Coprime t p) : (t * p ^ s).factorization p = s := by
  rw [Nat.factorization_mul ht.ne' (pow_ne_zero s hp.ne_zero), Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one,
    Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hcop.symm), zero_add]

private lemma sum_filter_mul_dvd_eq_mul_sum {n D c : ℕ} (hD : 0 < D) (P : ℕ → Prop)
    [DecidablePred P] (v lam : ℕ → ℕ) (hv : ∀ t ∈ Finset.Icc 1 (n / D), v (t * D) = c)
    (hP : ∀ r, P r → D ∣ r) :
    ∑ r ∈ (Finset.Icc 1 n).filter P, v r * lam r =
      c * ∑ t ∈ (Finset.Icc 1 (n / D)).filter (fun t ↦ P (t * D)), lam (t * D) := by
  rw [Finset.mul_sum]
  refine (Finset.sum_bij (fun t _ ↦ t * D) (fun t ht ↦ ?_)
    (fun t₁ _ t₂ _ heq ↦ Nat.mul_right_cancel hD heq) (fun r hr ↦ ?_) (fun t ht ↦ ?_)).symm
  · simp only [Finset.mem_filter, Finset.mem_Icc] at ht ⊢
    exact ⟨⟨Nat.mul_pos ht.1.1 hD, (Nat.le_div_iff_mul_le hD).mp ht.1.2⟩, ht.2⟩
  · simp only [Finset.mem_filter, Finset.mem_Icc] at hr ⊢
    have hdr := hP r hr.2
    exact ⟨r / D, ⟨⟨Nat.div_pos (Nat.le_of_dvd hr.1.1 hdr) hD, Nat.div_le_div_right hr.1.2⟩,
      (Nat.div_mul_cancel hdr).symm ▸ hr.2⟩, Nat.div_mul_cancel hdr⟩
  · simp only [Finset.mem_filter] at ht; rw [hv t ht.1, mul_comm]

private lemma sum_sigma_prime_pow_mul_eq {p n d lo hi k : ℕ} (hp : p.Prime) (hd : 0 < d)
    (P : ℕ → Prop) [DecidablePred P] (v lam : ℕ → ℕ)
    (hP_iff : ∀ r, P r ↔ p ^ lo * d ∣ r ∧ ¬ p ^ hi * d ∣ r)
    (hv : ∀ s ∈ Finset.Ico lo hi,
      ∀ t ∈ (Finset.Icc 1 (n / (p ^ s * d))).filter (fun t ↦ Nat.Coprime t p),
        v (t * p ^ s * d) = k + s) :
    ∑ r ∈ (Finset.Icc 1 n).filter P, v r * lam r =
      ∑ s ∈ Finset.Ico lo hi, (k + s) *
        ∑ t ∈ (Finset.Icc 1 (n / (p ^ s * d))).filter (fun t ↦ Nat.Coprime t p),
          lam (t * p ^ s * d) := by
  have hsig :
      (∑ s ∈ Finset.Ico lo hi, (k + s) *
        ∑ t ∈ (Finset.Icc 1 (n / (p ^ s * d))).filter (fun t ↦ Nat.Coprime t p),
          lam (t * p ^ s * d)) =
        ∑ x ∈ (Finset.Ico lo hi).sigma (fun s ↦ (Finset.Icc 1 (n / (p ^ s * d))).filter
          (fun t ↦ Nat.Coprime t p)), (k + x.1) * lam (x.2 * p ^ x.1 * d) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_sigma' (Finset.Ico lo hi)
      (fun s ↦ (Finset.Icc 1 (n / (p ^ s * d))).filter (fun t ↦ Nat.Coprime t p))
      (fun s t ↦ (k + s) * lam (t * p ^ s * d))
  rw [hsig]
  refine (Finset.sum_bij (fun x _ ↦ x.2 * p ^ x.1 * d) ?_ ?_ ?_ ?_).symm
  · rintro ⟨s, t⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    obtain ⟨⟨hs_lo, hs_hi⟩, ⟨ht1, ht_le⟩, hcop⟩ := hx
    have hpsd_pos : 0 < p ^ s * d := Nat.mul_pos (pow_pos hp.pos s) hd
    exact ⟨⟨by rw [mul_assoc]; exact Nat.mul_pos ht1 hpsd_pos,
      by rw [mul_assoc]; exact (Nat.le_div_iff_mul_le hpsd_pos).mp ht_le⟩, (hP_iff _).mpr
      ⟨(mul_assoc t (p ^ s) d).symm ▸ dvd_mul_of_dvd_right (mul_dvd_mul_right
        (pow_dvd_pow p hs_lo) d) t, not_pow_dvd_of_coprime hp hd hs_hi hcop⟩⟩
  · rintro ⟨s₁, t₁⟩ h₁ ⟨s₂, t₂⟩ h₂ heq
    simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter, Finset.mem_Icc] at h₁ h₂
    have heq' : p ^ s₁ * t₁ = p ^ s₂ * t₂ := Nat.mul_right_cancel hd (by
      calc p ^ s₁ * t₁ * d = t₁ * p ^ s₁ * d := by ring
        _ = t₂ * p ^ s₂ * d := heq
        _ = p ^ s₂ * t₂ * d := by ring)
    obtain ⟨hs_eq, ht_eq⟩ := eq_of_prime_pow_mul_eq_local hp
      (hp.coprime_iff_not_dvd.mp h₁.2.2.symm) (hp.coprime_iff_not_dvd.mp h₂.2.2.symm) heq'
    exact Sigma.ext hs_eq (heq_of_eq ht_eq)
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_sigma, Finset.mem_Ico,
      Sigma.exists] at hr ⊢
    obtain ⟨⟨hr1, hrn⟩, hPr⟩ := hr; obtain ⟨hlo_r, hhi_r⟩ := (hP_iff r).mp hPr
    have hd_r : d ∣ r := (dvd_mul_left d (p ^ lo)).trans hlo_r
    obtain ⟨s, t, hnt, hm_eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd
      (Nat.div_pos (Nat.le_of_dvd hr1 hd_r) hd).ne' p hp.ne_one
    have hs_lo : lo ≤ s := by
      have hplo : p ^ lo ∣ p ^ s * t := by
        rw [← hm_eq, Nat.dvd_div_iff_mul_dvd hd_r, mul_comm]; exact hlo_r
      by_contra hlt
      have hps1 : p ^ (s + 1) ∣ p ^ s * t := (pow_dvd_pow p (Nat.lt_of_not_ge hlt)).trans hplo
      rw [pow_succ, mul_dvd_mul_iff_left (pow_pos hp.pos s).ne'] at hps1; exact hnt hps1
    have hs_hi : s < hi := by
      by_contra hge
      have hdiv : p ^ hi * d ∣ r := by
        rw [← Nat.div_mul_cancel hd_r, hm_eq]
        exact mul_dvd_mul_right
          ((pow_dvd_pow p (Nat.le_of_not_lt hge)).trans (dvd_mul_right _ _)) d
      exact hhi_r hdiv
    have hr_eq : t * p ^ s * d = r := by
      rw [mul_comm t (p ^ s), ← hm_eq, Nat.div_mul_cancel hd_r]
    have ht1 : 1 ≤ t := Nat.pos_of_ne_zero fun ht0 ↦ by simp [ht0] at hr_eq; omega
    have hpsd_pos : 0 < p ^ s * d := Nat.mul_pos (pow_pos hp.pos s) hd
    exact ⟨s, t, ⟨⟨hs_lo, hs_hi⟩, ⟨ht1, (Nat.le_div_iff_mul_le hpsd_pos).mpr
      (by rw [← mul_assoc, hr_eq]; exact hrn)⟩, (hp.coprime_iff_not_dvd.mpr hnt).symm⟩, hr_eq⟩
  · rintro ⟨s, t⟩ hx
    simp only [Finset.mem_sigma] at hx; rw [hv s hx.1 t hx.2, mul_comm]

private lemma card_fixedBy_pow_of_vecDeltaKD {p e k d r : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hk : 1 ≤ k) (hke : k ≤ e) (hd : 1 ≤ d) {u : (ZMod (p ^ e))ˣ}
    (hvec : vecDeltaUnit u = vecDeltaKD p e k d) :
    Nat.card {g : Multiplicative (ZMod (p ^ e)) //
        ((MulAut.zmodUnitsEquiv (p ^ e)).symm u ^ r) g = g} =
      if p ^ (e - k) * d ∣ r then p ^ e else if ¬ d ∣ r then 1
      else p ^ (k + Nat.factorization (r / d) p) := by
  rw [card_fixedBy_pow_zmodUnitsEquiv_symm (pow_pos hp.pos e)]
  let x := (((u : ZMod (p ^ e)) ^ r - 1 : ZMod (p ^ e)).val)
  have hdvd_iff : ∀ j (hj : 1 ≤ j) (hje : j ≤ e),
      p ^ j ∣ x ↔ (if j ≤ k then d else p ^ (j - k) * d) ∣ r := fun j hj hje ↦ by
    rw [prime_pow_dvd_pow_sub_one_val_iff hp hj hje, hvec, vecDeltaKD_apply]
    simp [Nat.sub_add_cancel hj]
  by_cases htop : p ^ (e - k) * d ∣ r
  · rw [ite_eq_left htop]
    have hxe : p ^ e ∣ x := by
      rw [hdvd_iff e he le_rfl]; split_ifs with hek
      · simpa [le_antisymm hke hek] using htop
      · exact htop
    exact gcd_prime_pow_eq_pow_of_dvd_and_not_dvd hp le_rfl hxe (Or.inl rfl)
  · rw [ite_eq_right htop]
    by_cases hdr : d ∣ r
    · rw [ite_eq_right (not_not.mpr hdr)]
      rcases eq_or_ne r 0 with rfl | hr0; · exact absurd (dvd_zero _) htop
      set m := r / d; set s := m.factorization p
      have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) hdr) hd
      have hr_eq : r = m * d := (Nat.div_mul_cancel hdr).symm
      have hs_lt : s < e - k := by
        by_contra hge; exact htop (hr_eq ▸ mul_dvd_mul_right
          ((pow_dvd_pow p (Nat.le_of_not_lt hge)).trans (Nat.ordProj_dvd m p)) d)
      have hps_dvd : p ^ s * d ∣ r := hr_eq ▸ mul_dvd_mul_right (Nat.ordProj_dvd m p) d
      have hxks : p ^ (k + s) ∣ x := by
        rw [hdvd_iff (k + s) (by omega) (by omega)]; split_ifs with hks
        · simpa [show s = 0 by omega] using hps_dvd
        · simpa [show k + s - k = s by omega] using hps_dvd
      have hxks1 : ¬ p ^ (k + s + 1) ∣ x := by
        rw [hdvd_iff (k + s + 1) (by omega) (by omega), ite_eq_right (by omega),
          show k + s + 1 - k = s + 1 by omega]
        exact fun hdiv ↦ Nat.pow_succ_factorization_not_dvd hm_pos.ne' hp
          (by rwa [hr_eq, mul_dvd_mul_iff_right (by omega : d ≠ 0)] at hdiv)
      exact gcd_prime_pow_eq_pow_of_dvd_and_not_dvd hp (by omega) hxks (Or.inr hxks1)
    · rw [ite_eq_left hdr]
      exact gcd_prime_pow_eq_pow_of_dvd_and_not_dvd hp (Nat.zero_le e) (one_dvd x)
        (Or.inr (by rw [hdvd_iff 1 le_rfl he, ite_eq_left hk]; exact hdr))

private lemma prod_card_eq_pow_sum {m n b : ℕ} (u : (ZMod m)ˣ) (lam v : ℕ → ℕ)
    (hcard : ∀ r ∈ Finset.Icc 1 n,
      Nat.card {g : Multiplicative (ZMod m) // ((MulAut.zmodUnitsEquiv m).symm u ^ r) g = g} =
        b ^ v r) :
    ∏ r ∈ Finset.Icc 1 n,
      (Nat.card {g : Multiplicative (ZMod m) //
        ((MulAut.zmodUnitsEquiv m).symm u ^ r) g = g}) ^ lam r =
      b ^ ∑ r ∈ Finset.Icc 1 n, v r * lam r := by
  have hfactor : ∀ r ∈ Finset.Icc 1 n,
      (Nat.card {g : Multiplicative (ZMod m) //
        ((MulAut.zmodUnitsEquiv m).symm u ^ r) g = g}) ^ lam r = b ^ (v r * lam r) :=
    fun r hr ↦ by rw [hcard r hr, ← pow_mul]
  rw [Finset.prod_congr rfl hfactor, Finset.prod_pow_eq_pow_sum]

/-- For an odd prime `p` or `e ≤ 2` (with `p.Prime`, `1 ≤ e`, `1 ≤ k ≤ e`, `1 ≤ d`) and any
unit `u : (ZMod (p ^ e))ˣ` with `vecDeltaUnit u = vecDeltaKD p e k d`, the cycle-weighted fixed
point product equals `p ^ ZMod.fPrimePow p e n lam k d`. -/
theorem prod_card_fixedBy_eq_pow_fPrimePow {p e n k d : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hk : 1 ≤ k) (hke : k ≤ e) (hd_pos : 1 ≤ d) (lam : ℕ → ℕ) {u : (ZMod (p ^ e))ˣ}
    (hvec : vecDeltaUnit u = vecDeltaKD p e k d) :
    ∏ r ∈ Finset.Icc 1 n,
        (Nat.card {g : Multiplicative (ZMod (p ^ e)) //
          ((MulAut.zmodUnitsEquiv (p ^ e)).symm u ^ r) g = g}) ^ lam r =
      p ^ fPrimePow p e n lam k d := by
  let v : ℕ → ℕ := fun r ↦
    if p ^ (e - k) * d ∣ r then e else if ¬ d ∣ r then 0 else k + Nat.factorization (r / d) p
  rw [prod_card_eq_pow_sum (b := p) u lam v fun r _ ↦ by
    rw [card_fixedBy_pow_of_vecDeltaKD hp he hk hke hd_pos hvec]
    dsimp only [v]; split_ifs
    · rfl
    · simp
    · rfl]
  congr 1
  have hsplit1 : ∑ r ∈ Finset.Icc 1 n, v r * lam r =
      (∑ r ∈ (Finset.Icc 1 n).filter (fun r ↦ d ∣ r ∧ ¬ p ^ (e - k) * d ∣ r), v r * lam r) +
        ∑ r ∈ (Finset.Icc 1 n).filter (fun r ↦ p ^ (e - k) * d ∣ r), v r * lam r := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun r ↦ p ^ (e - k) * d ∣ r),
      add_comm]; congr 1
    rw [← Finset.sum_filter_add_sum_filter_not
      ((Finset.Icc 1 n).filter (fun r ↦ ¬ p ^ (e - k) * d ∣ r)) (fun r ↦ d ∣ r)]
    have hzero : ∑ r ∈ ((Finset.Icc 1 n).filter (fun r ↦ ¬ p ^ (e - k) * d ∣ r)).filter
        (fun r ↦ ¬ d ∣ r), v r * lam r = 0 := Finset.sum_eq_zero fun r hr ↦ by
      rw [Finset.mem_filter, Finset.mem_filter] at hr; simp [v, hr.1.2, hr.2]
    rw [hzero, add_zero, Finset.filter_filter]
    exact Finset.sum_congr (by ext r; simp [and_comm]) fun _ _ ↦ rfl
  rw [hsplit1, fPrimePow_def]; congr 1
  · rw [← Nat.Ico_zero_eq_range]
    refine sum_sigma_prime_pow_mul_eq hp hd_pos (fun r ↦ d ∣ r ∧ ¬ p ^ (e - k) * d ∣ r) v lam
      (fun r ↦ by simp) fun s hs t ht ↦ ?_
    rw [Finset.mem_Ico] at hs; rw [Finset.mem_filter, Finset.mem_Icc] at ht
    have hfac : ((t * p ^ s * d) / d).factorization p = s := by
      rw [Nat.mul_div_cancel _ hd_pos]; exact factorization_mul_prime_pow hp ht.1.1 ht.2
    dsimp only [v]; rw [ite_eq_right (not_pow_dvd_of_coprime hp hd_pos hs.2 ht.2),
      ite_eq_right (not_not.mpr ⟨t * p ^ s, by ring⟩), hfac]
  · have hD_pos : 0 < p ^ (e - k) * d := Nat.mul_pos (pow_pos hp.pos _) hd_pos
    simpa [dvd_mul_left] using sum_filter_mul_dvd_eq_mul_sum (n := n) hD_pos
      (fun r ↦ p ^ (e - k) * d ∣ r) v lam
      (fun t _ ↦ by dsimp only [v]; rw [ite_eq_left (dvd_mul_left _ t)]) (fun _ h ↦ h)

private lemma vecDeltaTwoKD_one_eq {e k : ℕ} (hk : 2 ≤ k) :
    vecDeltaTwoKD e k 1 = vecDeltaKD 2 e k 1 := by
  ext s; simp only [vecDeltaTwoKD_apply, vecDeltaKD_apply, mul_one]
  split_ifs with hs0 hsk <;> omega

private lemma card_fixedBy_pow_of_vecDeltaTwoKD {e k d r : ℕ} (he : 3 ≤ e)
    (hk : 2 ≤ k) (hke : k ≤ e) (hd : d = 1 ∨ d = 2) {u : (ZMod (2 ^ e))ˣ}
    (hvec : vecDeltaUnit u = vecDeltaTwoKD e k d) :
    Nat.card {g : Multiplicative (ZMod (2 ^ e)) //
        ((MulAut.zmodUnitsEquiv (2 ^ e)).symm u ^ r) g = g} =
      if d = 1 then if 2 ^ (e - k) ∣ r then 2 ^ e else 2 ^ (k + Nat.factorization r 2)
      else if ¬ 2 ∣ r then 2
      else if 2 ^ (e - k) ∣ r then 2 ^ e else 2 ^ (k + Nat.factorization r 2) := by
  rcases hd with rfl | rfl
  · rw [ite_eq_left rfl]
    simpa using card_fixedBy_pow_of_vecDeltaKD Nat.prime_two (by omega) (by omega) hke le_rfl
      (hvec.trans (vecDeltaTwoKD_one_eq hk))
  · rw [ite_eq_right (by decide), card_fixedBy_pow_zmodUnitsEquiv_symm (pow_pos two_pos e)]
    let x := (((u : ZMod (2 ^ e)) ^ r - 1 : ZMod (2 ^ e)).val)
    have hdvd_iff : ∀ j (hj : 1 ≤ j) (hje : j ≤ e),
        2 ^ j ∣ x ↔ (if j = 1 then 1 else if j ≤ k then 2 else 2 ^ (j - k)) ∣ r :=
      fun j hj hje ↦ by
        rw [prime_pow_dvd_pow_sub_one_val_iff Nat.prime_two hj hje, hvec, vecDeltaTwoKD_apply]
        dsimp only; rw [Nat.sub_add_cancel hj]
        simp only [show (j - 1 = 0) ↔ (j = 1) by omega]
    by_cases h2r : 2 ∣ r
    · rw [ite_eq_right (not_not.mpr h2r)]
      by_cases htop : 2 ^ (e - k) ∣ r
      · rw [ite_eq_left htop]
        have hxe : 2 ^ e ∣ x := by
          rw [hdvd_iff e (by omega) le_rfl, ite_eq_right (by omega)]
          split_ifs
          · exact h2r
          · exact htop
        exact gcd_prime_pow_eq_pow_of_dvd_and_not_dvd Nat.prime_two le_rfl hxe (Or.inl rfl)
      · rw [ite_eq_right htop]
        rcases eq_or_ne r 0 with rfl | hr0; · exact absurd (dvd_zero _) htop
        set s := r.factorization 2
        have hs_ge1 : 1 ≤ s := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hr0).mp
          (by simpa using h2r)
        have hs_lt : s < e - k := by
          by_contra hge
          exact htop ((pow_dvd_pow 2 (Nat.le_of_not_lt hge)).trans (Nat.ordProj_dvd r 2))
        have hxks : 2 ^ (k + s) ∣ x := by
          rw [hdvd_iff (k + s) (by omega) (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), show k + s - k = s by omega]; exact Nat.ordProj_dvd r 2
        have hxks1 : ¬ 2 ^ (k + s + 1) ∣ x := by
          rw [hdvd_iff (k + s + 1) (by omega) (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), show k + s + 1 - k = s + 1 by omega]
          exact Nat.pow_succ_factorization_not_dvd hr0 Nat.prime_two
        exact gcd_prime_pow_eq_pow_of_dvd_and_not_dvd Nat.prime_two (by omega) hxks (Or.inr hxks1)
    · rw [ite_eq_left h2r]
      exact gcd_prime_pow_eq_pow_of_dvd_and_not_dvd (v := 1) Nat.prime_two (by omega)
        (by rw [hdvd_iff 1 le_rfl (by omega)]; simp) (Or.inr (by
          rw [hdvd_iff 2 (by decide) (by omega)]; simpa [show (2 : ℕ) ≠ 1 by decide, hk] using h2r))

/-- For `3 ≤ e`, `2 ≤ k ≤ e`, `d ∈ {1, 2}`, and any unit `u` with
`vecDeltaUnit u = vecDeltaTwoKD e k d`, the cycle-weighted fixed-point product equals
`2 ^ ZMod.fTwoPow e n lam k d`. -/
theorem prod_card_fixedBy_eq_pow_fTwoPow {e n k d : ℕ} (he : 3 ≤ e) (hk : 2 ≤ k)
    (hke : k ≤ e) (hd : d = 1 ∨ d = 2) (lam : ℕ → ℕ) {u : (ZMod (2 ^ e))ˣ}
    (hvec : vecDeltaUnit u = vecDeltaTwoKD e k d) :
    ∏ r ∈ Finset.Icc 1 n, (Nat.card {g : Multiplicative (ZMod (2 ^ e)) //
        ((MulAut.zmodUnitsEquiv (2 ^ e)).symm u ^ r) g = g}) ^ lam r =
      2 ^ fTwoPow e n lam k d := by
  rcases hd with rfl | rfl
  · rw [fTwoPow_one_right]
    exact prod_card_fixedBy_eq_pow_fPrimePow Nat.prime_two (by omega) (by omega) hke le_rfl
      lam (hvec.trans (vecDeltaTwoKD_one_eq hk))
  · let v : ℕ → ℕ := fun r ↦
      if ¬ 2 ∣ r then 1 else if 2 ^ (e - k) ∣ r then e else k + r.factorization 2
    rw [prod_card_eq_pow_sum (b := 2) u lam v fun r _ ↦ by
      rw [card_fixedBy_pow_of_vecDeltaTwoKD he hk hke (Or.inr rfl) hvec, ite_eq_right (by decide)]
      dsimp only [v]; split_ifs
      · simp
      · rfl
      · rfl]
    congr 1
    have hodd_sum : ∑ r ∈ (Finset.Icc 1 n).filter (fun r ↦ ¬ 2 ∣ r), v r * lam r =
        ∑ t ∈ (Finset.Icc 1 n).filter (fun t ↦ Nat.Coprime t 2), lam t := by
      have hfilt : (Finset.Icc 1 n).filter (fun r ↦ ¬ 2 ∣ r) =
          (Finset.Icc 1 n).filter (fun t ↦ Nat.Coprime t 2) := by
        ext r; simp only [Finset.mem_filter]
        exact and_congr_right fun _ ↦
          (Nat.coprime_comm.trans Nat.prime_two.coprime_iff_not_dvd).symm
      rw [hfilt]; refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_filter] at hr
      dsimp only [v]; rw [ite_eq_left (Nat.prime_two.coprime_iff_not_dvd.mp hr.2.symm), one_mul]
    by_cases hke_eq : k = e
    · subst hke_eq
      rw [fTwoPow_e_two, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun r ↦ ¬ 2 ∣ r),
        hodd_sum]; congr 1
      have hfilt := sum_filter_mul_dvd_eq_mul_sum (n := n) two_pos (fun r ↦ ¬ ¬ 2 ∣ r) v lam
        (fun t _ ↦ by
          dsimp only [v]; rw [ite_eq_right (not_not.mpr ⟨t, mul_comm t 2⟩), ite_eq_left (by simp)])
        (fun _ h ↦ not_not.mp h)
      have heven_eq : (Finset.Icc 1 (n / 2)).filter (fun t ↦ ¬ ¬ 2 ∣ t * 2) = Finset.Icc 1 (n / 2)
          := by ext t; simp [dvd_mul_left]
      rw [hfilt, heven_eq]; exact congrArg (k * ·) (Finset.sum_congr rfl fun t _ ↦ by rw [mul_comm])
    · rw [fTwoPow_of_ne_one_of_ne e n lam (by decide) hke_eq,
        ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun r ↦ ¬ 2 ∣ r), hodd_sum,
        ← Finset.sum_filter_add_sum_filter_not ((Finset.Icc 1 n).filter (fun r ↦ ¬ ¬ 2 ∣ r))
          (fun r ↦ 2 ^ (e - k) ∣ r)]
      have hmid_filt : ((Finset.Icc 1 n).filter (fun r ↦ ¬ ¬ 2 ∣ r)).filter
          (fun r ↦ ¬ 2 ^ (e - k) ∣ r) =
            (Finset.Icc 1 n).filter (fun r ↦ 2 ^ 1 ∣ r ∧ ¬ 2 ^ (e - k) ∣ r) := by
        ext r; simp only [Finset.mem_filter, not_not, pow_one, and_assoc]
      have htop_filt : ((Finset.Icc 1 n).filter (fun r ↦ ¬ ¬ 2 ∣ r)).filter
          (fun r ↦ 2 ^ (e - k) ∣ r) = (Finset.Icc 1 n).filter (fun r ↦ 2 ^ (e - k) ∣ r) := by
        ext r; simp only [Finset.mem_filter, not_not]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, (dvd_pow_self 2 (by omega)).trans h.2⟩, h.2⟩⟩
      rw [htop_filt, hmid_filt,
        add_comm (∑ r ∈ (Finset.Icc 1 n).filter (fun r ↦ 2 ^ (e - k) ∣ r), v r * lam r),
        ← add_assoc]; congr 1
      · congr 1
        simpa only [mul_one] using sum_sigma_prime_pow_mul_eq (n := n) (lo := 1) (hi := e - k)
          (k := k) Nat.prime_two one_pos (fun r ↦ 2 ^ 1 ∣ r ∧ ¬ 2 ^ (e - k) ∣ r) v lam
          (fun r ↦ by simp) fun s hs t ht ↦ by
            rw [Finset.mem_Ico] at hs; rw [Finset.mem_filter, Finset.mem_Icc] at ht
            have h2_dvd : 2 ∣ t * 2 ^ s * 1 := by
              rw [mul_one]; exact (dvd_pow_self 2 (by omega)).trans (dvd_mul_left _ _)
            have hfac : (t * 2 ^ s * 1).factorization 2 = s := by
              rw [mul_one]; exact factorization_mul_prime_pow Nat.prime_two ht.1.1 ht.2
            have hnd : ¬ 2 ^ (e - k) ∣ t * 2 ^ s * 1 := by
              simpa only [mul_one] using not_pow_dvd_of_coprime Nat.prime_two one_pos hs.2 ht.2
            dsimp only [v]; rw [ite_eq_right (not_not.mpr h2_dvd), ite_eq_right hnd, hfac]
      · have h2ek_pos : 0 < 2 ^ (e - k) := pow_pos two_pos _
        simpa [dvd_mul_left] using sum_filter_mul_dvd_eq_mul_sum (n := n) h2ek_pos
          (fun r ↦ 2 ^ (e - k) ∣ r) v lam (fun t _ ↦ by
            have h2_dvd : 2 ∣ t * 2 ^ (e - k) :=
              (dvd_pow_self 2 (by omega)).trans (dvd_mul_left _ _)
            dsimp only [v]; rw [ite_eq_right (not_not.mpr h2_dvd), ite_eq_left (dvd_mul_left _ _)])
          (fun _ h ↦ h)

end ZMod

namespace CommGroup

/-! ### Fixed-point cardinality on `Group.ESC` and automorphism sums -/

private lemma prod_card_fixedBy_sq {G : Type*} [Group G] (n : ℕ) (ψ : MulAut G)
    (σ : Equiv.Perm (Fin n)) :
    ∏ r ∈ Finset.Icc 1 n, (Nat.card {g : G // (ψ ^ r) g = g}) ^ (2 * σ.fullCycleType.count r) =
      (∏ r ∈ Finset.Icc 1 n,
        (Nat.card {g : G // (ψ ^ r) g = g}) ^ (Equiv.Perm.cyclePartition σ r)) ^ 2 := by
  rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun r _ ↦ by
    rw [Equiv.Perm.cyclePartition_apply, mul_comm 2, pow_mul]

private lemma prod_card_fixedBy_sq_rat {G : Type*} [Group G] (n : ℕ) (ψ : MulAut G)
    (lam : ℕ → ℕ) : ∏ r ∈ Finset.Icc 1 n, (Nat.card {g : G // (ψ ^ r) g = g} : ℚ) ^ (2 * lam r) =
      (∏ r ∈ Finset.Icc 1 n, (Nat.card {g : G // (ψ ^ r) g = g} : ℚ) ^ (lam r)) ^ 2 := by
  rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun r _ ↦ by rw [mul_comm 2, pow_mul]

/-- When `F` contains a primitive `p ^ e`-th root of unity and `u : (ZMod (p ^ e))ˣ` satisfies
`vecDeltaUnit u = vecDeltaKD p e k d`, the fixed-point set of
`((MulAut.zmodUnitsEquiv (p ^ e)).symm u, σ)` on
`Group.ESC (Multiplicative (ZMod (p ^ e))) F (Fin n)` has cardinality
`p ^ (2 * ZMod.fPrimePow p e n (Equiv.Perm.cyclePartition σ) k d)`. -/
theorem card_fixedBy_esc_cyclicPrimePow_of_vecDeltaUnit_eq {F : Type*} [Field F]
    {p e n k d : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hk : 1 ≤ k) (hke : k ≤ e) (hd : 1 ≤ d)
    (hF : ∃ ω : F, IsPrimitiveRoot ω (p ^ e)) {u : (ZMod (p ^ e))ˣ}
    (hvec : ZMod.vecDeltaUnit u = ZMod.vecDeltaKD p e k d) (σ : Equiv.Perm (Fin n)) :
    Nat.card (MulAction.fixedBy (Group.ESC (Multiplicative (ZMod (p ^ e))) F (Fin n))
        ((MulAut.zmodUnitsEquiv (p ^ e)).symm u, σ)) =
      p ^ (2 * ZMod.fPrimePow p e n (Equiv.Perm.cyclePartition σ) k d) := by
  have hne : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  rw [card_fixedBy_esc_eq_prod_fullCycleType_of_exists_isPrimitiveRoot
      (by simpa [Fintype.card_multiplicative, ZMod.card] using hF), prod_card_fixedBy_sq,
    ZMod.prod_card_fixedBy_eq_pow_fPrimePow hp he hk hke hd _ hvec, ← pow_mul, mul_comm]

/-- When `F` contains a primitive `2 ^ e`-th root of unity (`3 ≤ e`) and
`u ∈ ZMod.twoPowUnitDeltaBucket e k d`, the fixed-point set of
`((MulAut.zmodUnitsEquiv (2 ^ e)).symm u, σ)` on
`Group.ESC (Multiplicative (ZMod (2 ^ e))) F (Fin n)` has cardinality
`4 ^ ZMod.fTwoPow e n (Equiv.Perm.cyclePartition σ) k d`. -/
theorem card_fixedBy_esc_cyclicTwoPow_of_mem_bucket {F : Type*} [Field F]
    {e n k d : ℕ} (he : 3 ≤ e) (hk : 2 ≤ k) (hke : k ≤ e) (hd : d = 1 ∨ d = 2)
    (hF : ∃ ω : F, IsPrimitiveRoot ω (2 ^ e)) {u : (ZMod (2 ^ e))ˣ}
    (hu : u ∈ ZMod.twoPowUnitDeltaBucket e k d) (σ : Equiv.Perm (Fin n)) :
    Nat.card (MulAction.fixedBy (Group.ESC (Multiplicative (ZMod (2 ^ e))) F (Fin n))
        ((MulAut.zmodUnitsEquiv (2 ^ e)).symm u, σ)) =
      4 ^ ZMod.fTwoPow e n (Equiv.Perm.cyclePartition σ) k d := by
  have hne : NeZero (2 ^ e) := ⟨pow_ne_zero e two_ne_zero⟩
  rw [card_fixedBy_esc_eq_prod_fullCycleType_of_exists_isPrimitiveRoot
      (by simpa [Fintype.card_multiplicative, ZMod.card] using hF), prod_card_fixedBy_sq,
    ZMod.prod_card_fixedBy_eq_pow_fTwoPow he hk hke hd _
      (ZMod.vecDeltaUnit_eq_of_mem_twoPowUnitDeltaBucket he hu),
    ← pow_mul, mul_comm, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]

private lemma card_mulAut_multiplicative_zmod_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    Nat.card (MulAut (Multiplicative (ZMod (p ^ e)))) = p ^ (e - 1) * (p - 1) := by
  have hne : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  rw [Nat.card_congr (MulAut.zmodUnitsEquiv (p ^ e)).toEquiv, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient, Nat.totient_prime_pow hp he]

private lemma finsum_mulAut_eq_sum_units {m : ℕ} [NeZero m]
    (f : MulAut (Multiplicative (ZMod m)) → ℚ) :
    ∑ᶠ ψ : MulAut (Multiplicative (ZMod m)), f ψ =
      ∑ u : (ZMod m)ˣ, f ((MulAut.zmodUnitsEquiv m).symm u) := by
  classical
  have := Fintype.ofFinite (MulAut (Multiplicative (ZMod m)))
  rw [finsum_eq_sum_of_fintype]
  exact Fintype.sum_equiv (MulAut.zmodUnitsEquiv m).toEquiv _ _ fun ψ ↦ by
    change f ψ = f ((MulAut.zmodUnitsEquiv m).symm (MulAut.zmodUnitsEquiv m ψ))
    rw [MulEquiv.symm_apply_apply]

/-- Per-cycle-partition automorphism average for a cyclic prime-power group of order `p ^ e`
with `p ≠ 2 ∨ e ≤ 2` (`1 ≤ e`). -/
theorem sum_mulAut_card_fixedBy_cyclicPrimePow_odd {p e n : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hpe : p ≠ 2 ∨ e ≤ 2) (lam : ℕ → ℕ) :
    (∑ᶠ ψ : MulAut (Multiplicative (ZMod (p ^ e))),
        ∏ r ∈ Finset.Icc 1 n,
          (Nat.card {g : Multiplicative (ZMod (p ^ e)) // (ψ ^ r) g = g} : ℚ) ^ (2 * lam r)) /
      (Nat.card (MulAut (Multiplicative (ZMod (p ^ e)))) : ℚ) =
      (∑ k ∈ Finset.Icc 1 e, ∑ d ∈ (p - 1).divisors,
        ((p ^ (e - k) * d).totient : ℚ) * (p : ℚ) ^ (2 * ZMod.fPrimePow p e n lam k d)) /
      ((p : ℚ) ^ (e - 1) * ((p : ℚ) - 1)) := by
  have hne : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have hp_sub1 : 1 ≤ p - 1 := Nat.sub_pos_of_lt hp.one_lt
  rw [finsum_mulAut_eq_sum_units, card_mulAut_multiplicative_zmod_prime_pow hp he]
  congr 1
  · classical
    let fiber : ℕ × ℕ → Finset (ZMod (p ^ e))ˣ := fun kd ↦
      Finset.univ.filter fun u ↦ ZMod.vecDeltaUnit u = ZMod.vecDeltaKD p e kd.1 kd.2
    have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 e ×ˢ (p - 1).divisors) : Set (ℕ × ℕ))
        fiber := by
      rintro ⟨k₁, d₁⟩ h₁ ⟨k₂, d₂⟩ h₂ hne_kd
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Nat.mem_divisors] at h₁ h₂
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro u hu₁ hu₂
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
      have hord₁ := (ZMod.vecDeltaUnit_eq_vecDeltaKD_iff_orderOf_eq hp he hpe h₁.1.2 h₁.2.1 u).mp
        hu₁
      have hord₂ := (ZMod.vecDeltaUnit_eq_vecDeltaKD_iff_orderOf_eq hp he hpe h₂.1.2 h₂.2.1 u).mp
        hu₂
      have hp_nd : ¬ p ∣ p - 1 :=
        Nat.not_dvd_of_pos_of_lt hp_sub1 (Nat.sub_lt hp.pos Nat.one_pos)
      obtain ⟨_, hd_eq⟩ := ZMod.eq_of_prime_pow_mul_eq_local hp
        (fun h ↦ hp_nd (h.trans h₁.2.1)) (fun h ↦ hp_nd (h.trans h₂.2.1)) (hord₁.symm.trans hord₂)
      exact hne_kd (Prod.ext (by omega) hd_eq)
    have huniv : (Finset.Icc 1 e ×ˢ (p - 1).divisors).biUnion fiber = Finset.univ := by
      ext u; simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_Icc, Nat.mem_divisors,
        Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Prod.exists, fiber]
      obtain ⟨k, d, hk, hke, hd, hvec⟩ := ZMod.exists_vecDeltaUnit_eq_vecDeltaKD hp he hpe u
      exact ⟨k, d, ⟨⟨hk, hke⟩, hd, (by omega : p - 1 ≠ 0)⟩, hvec⟩
    rw [← huniv, Finset.sum_biUnion hdisj, Finset.sum_product]
    refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Finset.mem_Icc] at hk; rw [Nat.mem_divisors] at hd
    have hconst : ∀ u ∈ fiber (k, d), (∏ r ∈ Finset.Icc 1 n,
        (Nat.card {g : Multiplicative (ZMod (p ^ e)) //
          ((MulAut.zmodUnitsEquiv (p ^ e)).symm u ^ r) g = g} : ℚ) ^ (2 * lam r)) =
        (p : ℚ) ^ (2 * ZMod.fPrimePow p e n lam k d) := fun u hu ↦ by
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hq : (∏ r ∈ Finset.Icc 1 n, (Nat.card {g : Multiplicative (ZMod (p ^ e)) //
          ((MulAut.zmodUnitsEquiv (p ^ e)).symm u ^ r) g = g} : ℚ) ^ lam r) =
          (p : ℚ) ^ ZMod.fPrimePow p e n lam k d := by
        exact_mod_cast ZMod.prod_card_fixedBy_eq_pow_fPrimePow hp he hk.1 hk.2
          (Nat.pos_of_dvd_of_pos hd.1 hp_sub1) lam hu
      rw [prod_card_fixedBy_sq_rat, hq, ← pow_mul, mul_comm]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]; congr 1
    exact_mod_cast (by rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact
      ZMod.card_vecDeltaUnit_eq_vecDeltaKD hp he hpe k d hk.1 hk.2 hd.1 :
        (fiber (k, d)).card = (p ^ (e - k) * d).totient)
  · push_cast [hp.one_lt.le]; rfl

/-- Per-cycle-partition automorphism average for a cyclic `2`-group of order `2 ^ e` with
`3 ≤ e`. -/
theorem sum_mulAut_card_fixedBy_cyclicPrimePow_two {e n : ℕ} (he : 3 ≤ e) (lam : ℕ → ℕ) :
    (∑ᶠ ψ : MulAut (Multiplicative (ZMod (2 ^ e))),
        ∏ r ∈ Finset.Icc 1 n,
          (Nat.card {g : Multiplicative (ZMod (2 ^ e)) // (ψ ^ r) g = g} : ℚ) ^ (2 * lam r)) /
      (Nat.card (MulAut (Multiplicative (ZMod (2 ^ e)))) : ℚ) =
      (∑ k ∈ Finset.Icc 2 e, ∑ d ∈ Finset.Icc 1 2,
        ((2 ^ (e - k)).totient : ℚ) * (4 : ℚ) ^ ZMod.fTwoPow e n lam k d) /
      ((2 : ℚ) ^ (e - 1)) := by
  have hne : NeZero (2 ^ e) := ⟨pow_ne_zero e two_ne_zero⟩
  have hcard_aut : Nat.card (MulAut (Multiplicative (ZMod (2 ^ e)))) = 2 ^ (e - 1) := by
    rw [card_mulAut_multiplicative_zmod_prime_pow Nat.prime_two (by omega)]; simp
  rw [finsum_mulAut_eq_sum_units, ZMod.sum_twoPowUnitDeltaBucket he, hcard_aut]; congr 1
  · rw [show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_or : d = 1 ∨ d = 2 := by simpa using hd
    rw [Finset.mem_Icc] at hk
    have hconst : ∀ u ∈ ZMod.twoPowUnitDeltaBucket e k d, (∏ r ∈ Finset.Icc 1 n,
        (Nat.card {g : Multiplicative (ZMod (2 ^ e)) //
          ((MulAut.zmodUnitsEquiv (2 ^ e)).symm u ^ r) g = g} : ℚ) ^ (2 * lam r)) =
        (4 : ℚ) ^ ZMod.fTwoPow e n lam k d := fun u hu ↦ by
      have hvec := ZMod.vecDeltaUnit_eq_of_mem_twoPowUnitDeltaBucket he hu
      have hq : (∏ r ∈ Finset.Icc 1 n, (Nat.card {g : Multiplicative (ZMod (2 ^ e)) //
          ((MulAut.zmodUnitsEquiv (2 ^ e)).symm u ^ r) g = g} : ℚ) ^ lam r) =
          (2 : ℚ) ^ ZMod.fTwoPow e n lam k d := by
        exact_mod_cast ZMod.prod_card_fixedBy_eq_pow_fTwoPow he hk.1 hk.2 hd_or lam hvec
      rw [prod_card_fixedBy_sq_rat, hq, ← pow_mul, mul_comm, pow_mul]; norm_num
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      ZMod.card_twoPowUnitDeltaBucket he hk.1 hk.2 hd_or]
  · push_cast; rfl

/-! ### Theorem 2.4 -/

private lemma Icc_sub_one_eq_Ico {a e : ℕ} (he : 1 ≤ e) :
    Finset.Icc a (e - 1) = Finset.Ico a e := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega

private lemma zpow_neg_mul_pow_add {x : ℚ} (hx : x ≠ 0) (k m : ℕ) :
    x ^ (-(k : ℤ)) * x ^ (k + m) = x ^ m := by
  rw [zpow_neg, zpow_natCast, pow_add, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k hx), one_mul]

private lemma escCount_rat_eq_sum_cyclePartition {p e n : ℕ} (hp : p.Prime)
    {G F : Type*} [CommGroup G] [Fintype G] [IsCyclic G] [Field F]
    (hcard : Fintype.card G = p ^ e) (hF : ∃ ω : F, IsPrimitiveRoot ω (Fintype.card G)) :
    (escCount G F n : ℚ) =
      ∑ lam : Equiv.Perm.CyclePartition n,
        ((∑ᶠ ψ : MulAut (Multiplicative (ZMod (p ^ e))), ∏ r ∈ Finset.Icc 1 n,
          (Nat.card {g : Multiplicative (ZMod (p ^ e)) // (ψ ^ r) g = g} : ℚ) ^ (2 * lam r)) /
          (Nat.card (MulAut (Multiplicative (ZMod (p ^ e)))) : ℚ)) /
          (Equiv.Perm.cycleTypeDenom n lam : ℚ) := by
  have hne : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have hcard' : Nat.card G = p ^ e := by rw [Nat.card_eq_fintype_card, hcard]
  have eG : G ≃* Multiplicative (ZMod (p ^ e)) := hcard' ▸ (zmodCyclicMulEquiv ‹IsCyclic G›).symm
  have hF' : ∃ ω : F, IsPrimitiveRoot ω (Fintype.card (Multiplicative (ZMod (p ^ e)))) := by
    simpa [Fintype.card_multiplicative, ZMod.card, hcard] using hF
  rw [escCount_congr F n eG, escCount_rat_eq_burnside_double_sum]
  classical
  have := Fintype.ofFinite (MulAut (Multiplicative (ZMod (p ^ e))))
  rw [finsum_eq_sum_of_fintype, Finset.sum_comm]
  have hinner : ∀ σ : Equiv.Perm (Fin n), (∑ ψ : MulAut (Multiplicative (ZMod (p ^ e))),
      (Nat.card (MulAction.fixedBy (Group.ESC (Multiplicative (ZMod (p ^ e))) F (Fin n))
        (ψ, σ)) : ℚ)) = ∑ᶠ ψ : MulAut (Multiplicative (ZMod (p ^ e))), ∏ r ∈ Finset.Icc 1 n,
        (Nat.card {g : Multiplicative (ZMod (p ^ e)) // (ψ ^ r) g = g} : ℚ) ^
          (2 * Equiv.Perm.cyclePartition σ r) := fun σ ↦ by
    rw [finsum_eq_sum_of_fintype]; refine Finset.sum_congr rfl fun ψ _ ↦ ?_
    rw [card_fixedBy_esc_eq_prod_fullCycleType_of_exists_isPrimitiveRoot hF']
    push_cast; exact Finset.prod_congr rfl fun r _ ↦ by rw [Equiv.Perm.cyclePartition_apply]
  rw [Finset.sum_congr rfl fun σ _ ↦ hinner σ,
    ← Finset.sum_fiberwise_of_maps_to (g := Equiv.Perm.cyclePartition)
      (fun _ _ ↦ Finset.mem_univ _), Nat.cast_mul, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  have hconst : ∀ σ ∈ Finset.univ.filter
        (fun σ : Equiv.Perm (Fin n) ↦ Equiv.Perm.cyclePartition σ = lam),
      (∑ᶠ ψ : MulAut (Multiplicative (ZMod (p ^ e))), ∏ r ∈ Finset.Icc 1 n,
        (Nat.card {g : Multiplicative (ZMod (p ^ e)) // (ψ ^ r) g = g} : ℚ) ^
          (2 * Equiv.Perm.cyclePartition σ r)) = ∑ᶠ ψ : MulAut (Multiplicative (ZMod (p ^ e))),
        ∏ r ∈ Finset.Icc 1 n, (Nat.card {g : Multiplicative (ZMod (p ^ e)) //
          (ψ ^ r) g = g} : ℚ) ^ (2 * lam r) := fun σ hσ ↦ by rw [Finset.mem_filter] at hσ; rw [hσ.2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    Equiv.Perm.card_filter_cyclePartition, div_eq_mul_inv, mul_inv]
  have hfac_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

private lemma sum_Ico_zpow_neg {p a b : ℕ} (hp : 1 < p) (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (p : ℚ) ^ (-(k : ℤ)) =
      ((p : ℚ) ^ (-(a : ℤ)) - (p : ℚ) ^ (-(b : ℤ))) * (p : ℚ) / ((p : ℚ) - 1) := by
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlt : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp
  have hp1_ne : (p : ℚ) - 1 ≠ 0 := by linarith
  have h1p_ne : (1 : ℚ) - (p : ℚ) ≠ 0 := by linarith
  have hpinv_ne : (p : ℚ)⁻¹ ≠ 1 := fun h ↦ hp1_ne (by
    have : (p : ℚ) = 1 := inv_injective (by simpa using h); linarith)
  rw [Finset.sum_congr rfl fun k _ ↦ by rw [zpow_neg, zpow_natCast, ← inv_pow],
    geom_sum_Ico hpinv_ne hab, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  simp only [inv_pow]; field_simp; ring

private lemma sum_divisors_totient_rat {p : ℕ} (hp : p.Prime) :
    ∑ d ∈ (p - 1).divisors, (Nat.totient d : ℚ) = (p : ℚ) - 1 := by
  have hq : (∑ d ∈ (p - 1).divisors, (Nat.totient d : ℚ)) = ((p - 1 : ℕ) : ℚ) := by
    exact_mod_cast Nat.sum_totient_divisors_eq (Nat.sub_pos_of_lt hp.one_lt)
  rwa [Nat.cast_sub hp.one_lt.le, Nat.cast_one] at hq

/-- Counting formula (first form) for isomorphism classes of `n`-element systems with characters
over a cyclic group `G` of prime-power order `p ^ e` (`1 ≤ e`) with `p ≠ 2 ∨ e ≤ 2`, when `F`
contains a primitive `p ^ e`-th root of unity. -/
theorem escCount_cyclic_primePow_of_odd_or_le_two {G F : Type*} [CommGroup G] [Fintype G]
    [IsCyclic G] [Field F] (hF : ∃ ω : F, IsPrimitiveRoot ω (Fintype.card G)) {p e n : ℕ}
    (hp : p.Prime) (he : 1 ≤ e) (hcard : Fintype.card G = p ^ e) (hpe : p ≠ 2 ∨ e ≤ 2) :
    (escCount G F n : ℚ) =
      (1 / ((p : ℚ) ^ (e - 1) * ((p : ℚ) - 1))) *
        ∑ d ∈ (p - 1).divisors, (Nat.totient d : ℚ) *
          ∑ lam : Equiv.Perm.CyclePartition n,
            (p : ℚ) ^ (2 * ZMod.fPrimePow p e n lam e d) /
              (Equiv.Perm.cycleTypeDenom n lam : ℚ) +
      ∑ k ∈ Finset.Icc 1 (e - 1), (p : ℚ) ^ (-(k : ℤ)) *
        ∑ d ∈ (p - 1).divisors, (Nat.totient d : ℚ) *
          ∑ lam : Equiv.Perm.CyclePartition n,
            (p : ℚ) ^ (2 * ZMod.fPrimePow p e n lam k d) /
              (Equiv.Perm.cycleTypeDenom n lam : ℚ) := by
  rw [escCount_rat_eq_sum_cyclePartition hp hcard hF]
  simp_rw [sum_mulAut_card_fixedBy_cyclicPrimePow_odd hp he hpe]
  have hp_sub1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hlt : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
  have hp_sub1_ne : (p : ℚ) - 1 ≠ 0 := by linarith
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h1 : ∀ lam : Equiv.Perm.CyclePartition n, ((∑ k ∈ Finset.Icc 1 e, ∑ d ∈ (p - 1).divisors,
      ((p ^ (e - k) * d).totient : ℚ) * (p : ℚ) ^ (2 * ZMod.fPrimePow p e n lam k d)) /
      ((p : ℚ) ^ (e - 1) * ((p : ℚ) - 1))) / (Equiv.Perm.cycleTypeDenom n lam : ℚ) =
      ∑ k ∈ Finset.Icc 1 e, ∑ d ∈ (p - 1).divisors,
        (((p ^ (e - k) * d).totient : ℚ) / ((p : ℚ) ^ (e - 1) * ((p : ℚ) - 1))) *
          ((p : ℚ) ^ (2 * ZMod.fPrimePow p e n lam k d) / (Equiv.Perm.cycleTypeDenom n lam : ℚ)) :=
    fun lam ↦ by simp_rw [div_eq_mul_inv, Finset.sum_mul, mul_assoc, mul_left_comm]
  simp_rw [h1]; rw [Finset.sum_comm]
  have hswap : ∀ k ∈ Finset.Icc 1 e,
      ∑ lam : Equiv.Perm.CyclePartition n, ∑ d ∈ (p - 1).divisors,
        (((p ^ (e - k) * d).totient : ℚ) / ((p : ℚ) ^ (e - 1) * ((p : ℚ) - 1))) *
          ((p : ℚ) ^ (2 * ZMod.fPrimePow p e n lam k d) / (Equiv.Perm.cycleTypeDenom n lam : ℚ)) =
        ∑ d ∈ (p - 1).divisors,
          (((p ^ (e - k) * d).totient : ℚ) / ((p : ℚ) ^ (e - 1) * ((p : ℚ) - 1))) *
            ∑ lam : Equiv.Perm.CyclePartition n, (p : ℚ) ^ (2 * ZMod.fPrimePow p e n lam k d) /
              (Equiv.Perm.cycleTypeDenom n lam : ℚ) := fun k _ ↦ by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun d _ ↦ (Finset.mul_sum _ _ _).symm
  rw [Finset.sum_congr rfl hswap]
  have hIcc_split : Finset.Icc 1 e = insert e (Finset.Icc 1 (e - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc_split, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; congr 1
  · simp only [Nat.sub_self, pow_zero, one_mul]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ ↦ by ring
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_; rw [Nat.mem_divisors] at hd
    have hp_nd : ¬ p ∣ p - 1 := Nat.not_dvd_of_pos_of_lt hp_sub1_pos (Nat.sub_lt hp.pos Nat.one_pos)
    have hcop : Nat.Coprime (p ^ (e - k)) d :=
      (hp.coprime_iff_not_dvd.mpr (fun h ↦ hp_nd (h.trans hd.1))).pow_left (e - k)
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow hp (by omega)]
    have hcast : (((p ^ (e - k - 1) * (p - 1) * Nat.totient d : ℕ) : ℚ) /
        ((p : ℚ) ^ (e - 1) * ((p : ℚ) - 1))) = (p : ℚ) ^ (-(k : ℤ)) * (Nat.totient d : ℚ) := by
      push_cast [hp.one_lt.le]
      rw [show (p : ℚ) ^ (e - 1) = (p : ℚ) ^ (e - k - 1) * (p : ℚ) ^ k by
        rw [← pow_add, show e - k - 1 + k = e - 1 by omega], zpow_neg, zpow_natCast]; field_simp
    rw [← mul_assoc]; congr 1

/-- Counting formula (second form) for isomorphism classes of `n`-element systems with characters
over a cyclic group `G` of prime-power order `p ^ e` (`1 ≤ e`) with `p ≠ 2 ∨ e ≤ 2`, obtained by
splitting off `d ≤ n` and factoring out `1`. -/
theorem escCount_cyclic_primePow_of_odd_or_le_two_eq {G F : Type*} [CommGroup G] [Fintype G]
    [IsCyclic G] [Field F] (hF : ∃ ω : F, IsPrimitiveRoot ω (Fintype.card G)) {p e n : ℕ}
    (hp : p.Prime) (he : 1 ≤ e) (hcard : Fintype.card G = p ^ e) (hpe : p ≠ 2 ∨ e ≤ 2) :
    (escCount G F n : ℚ) =
      1 +
      (1 / ((p : ℚ) ^ (e - 1) * ((p : ℚ) - 1))) *
        ∑ d ∈ (p - 1).divisors.filter (· ≤ n), (Nat.totient d : ℚ) *
          ((∑ lam : Equiv.Perm.CyclePartition n,
              (p : ℚ) ^ (2 * e * ∑ t ∈ Finset.Icc 1 (n / d), lam (t * d)) /
                (Equiv.Perm.cycleTypeDenom n lam : ℚ)) - 1) +
      ∑ k ∈ Finset.Icc 1 (e - 1), (p : ℚ) ^ (-(k : ℤ)) *
        ∑ d ∈ (p - 1).divisors.filter (· ≤ n), (Nat.totient d : ℚ) *
          ((∑ lam : Equiv.Perm.CyclePartition n,
              (p : ℚ) ^ (2 * ZMod.fPrimePow p e n lam k d) /
                (Equiv.Perm.cycleTypeDenom n lam : ℚ)) - 1) := by
  rw [escCount_cyclic_primePow_of_odd_or_le_two hF hp he hcard hpe]
  have hdiv_rewrite : ∀ k : ℕ,
      (∑ d ∈ (p - 1).divisors, (Nat.totient d : ℚ) * ∑ lam : Equiv.Perm.CyclePartition n,
        (p : ℚ) ^ (2 * ZMod.fPrimePow p e n lam k d) / (Equiv.Perm.cycleTypeDenom n lam : ℚ)) =
        (∑ d ∈ (p - 1).divisors.filter (· ≤ n), (Nat.totient d : ℚ) *
          ((∑ lam : Equiv.Perm.CyclePartition n, (p : ℚ) ^ (2 * ZMod.fPrimePow p e n lam k d) /
            (Equiv.Perm.cycleTypeDenom n lam : ℚ)) - 1)) + ((p : ℚ) - 1) := fun k ↦ by
    rw [Finset.sum_congr rfl fun d _ ↦ (by ring : (Nat.totient d : ℚ) *
        (∑ lam : Equiv.Perm.CyclePartition n, (p : ℚ) ^ (2 * ZMod.fPrimePow p e n lam k d) /
          (Equiv.Perm.cycleTypeDenom n lam : ℚ)) = (Nat.totient d : ℚ) *
          ((∑ lam : Equiv.Perm.CyclePartition n, (p : ℚ) ^ (2 * ZMod.fPrimePow p e n lam k d) /
            (Equiv.Perm.cycleTypeDenom n lam : ℚ)) - 1) + (Nat.totient d : ℚ)),
      Finset.sum_add_distrib, sum_divisors_totient_rat hp]
    congr 1; rw [← Finset.sum_filter_add_sum_filter_not (p - 1).divisors (· ≤ n)]
    have hgt : ∑ d ∈ (p - 1).divisors.filter (fun d ↦ ¬ d ≤ n), (Nat.totient d : ℚ) *
        ((∑ lam : Equiv.Perm.CyclePartition n, (p : ℚ) ^ (2 * ZMod.fPrimePow p e n lam k d) /
          (Equiv.Perm.cycleTypeDenom n lam : ℚ)) - 1) = 0 := Finset.sum_eq_zero fun d hd ↦ by
      rw [Finset.mem_filter] at hd
      rw [Finset.sum_congr rfl fun lam _ ↦ by
        rw [ZMod.fPrimePow_eq_zero_of_lt lam (Nat.lt_of_not_ge hd.2), mul_zero, pow_zero],
        Equiv.Perm.sum_inv_cycleTypeDenom_eq_one, sub_self, mul_zero]
    rw [hgt, add_zero]
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hlt : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
  have hp_sub1_ne : (p : ℚ) - 1 ≠ 0 := by linarith
  have hgeom : (1 / ((p : ℚ) ^ (e - 1) * ((p : ℚ) - 1))) * ((p : ℚ) - 1) +
      ∑ k ∈ Finset.Icc 1 (e - 1), (p : ℚ) ^ (-(k : ℤ)) * ((p : ℚ) - 1) = 1 := by
    rw [Icc_sub_one_eq_Ico he, ← Finset.sum_mul, sum_Ico_zpow_neg hp.one_lt he]
    simp only [Nat.cast_one, zpow_neg, zpow_natCast]
    have hpow_e : (p : ℚ) ^ e = (p : ℚ) ^ (e - 1) * (p : ℚ) := by
      rw [← pow_succ, Nat.sub_add_cancel he]
    field_simp; rw [hpow_e]; ring
  have he_rw : (∑ d ∈ (p - 1).divisors.filter (· ≤ n), (Nat.totient d : ℚ) *
      ((∑ lam : Equiv.Perm.CyclePartition n, (p : ℚ) ^ (2 * ZMod.fPrimePow p e n lam e d) /
        (Equiv.Perm.cycleTypeDenom n lam : ℚ)) - 1)) =
      ∑ d ∈ (p - 1).divisors.filter (· ≤ n), (Nat.totient d : ℚ) *
        ((∑ lam : Equiv.Perm.CyclePartition n,
            (p : ℚ) ^ (2 * e * ∑ t ∈ Finset.Icc 1 (n / d), lam (t * d)) /
              (Equiv.Perm.cycleTypeDenom n lam : ℚ)) - 1) :=
    Finset.sum_congr rfl fun d _ ↦ by
      congr 2; exact Finset.sum_congr rfl fun lam _ ↦ by rw [ZMod.fPrimePow_e_eq, mul_assoc]
  rw [hdiv_rewrite e]; simp_rw [hdiv_rewrite _, mul_add, Finset.sum_add_distrib]; rw [he_rw]
  linear_combination hgeom

/-- Counting formula (first form) for isomorphism classes of `n`-element systems with characters
over a cyclic `2`-group `G` of order `2 ^ e` (`3 ≤ e`), when `F` contains a primitive `2 ^ e`-th
root of unity. -/
theorem escCount_cyclic_twoPow_three_le {G F : Type*} [CommGroup G] [Fintype G] [IsCyclic G]
    [Field F] (hF : ∃ ω : F, IsPrimitiveRoot ω (Fintype.card G)) {p e n : ℕ}
    (hp : p.Prime) (hcard : Fintype.card G = p ^ e) (hp2 : p = 2) (he3 : 3 ≤ e) :
    (escCount G F n : ℚ) =
      ∑ d ∈ Finset.Icc 1 2, ∑ k ∈ Finset.Icc 2 e,
        (((2 ^ (e - k)).totient : ℚ) / (2 : ℚ) ^ (e - 1)) *
          ∑ lam : Equiv.Perm.CyclePartition n,
            (4 : ℚ) ^ ZMod.fTwoPow e n lam k d / (Equiv.Perm.cycleTypeDenom n lam : ℚ) := by
  subst hp2; rw [escCount_rat_eq_sum_cyclePartition hp hcard hF]
  simp_rw [sum_mulAut_card_fixedBy_cyclicPrimePow_two he3]
  have h1 : ∀ lam : Equiv.Perm.CyclePartition n, ((∑ k ∈ Finset.Icc 2 e, ∑ d ∈ Finset.Icc 1 2,
      ((2 ^ (e - k)).totient : ℚ) * (4 : ℚ) ^ ZMod.fTwoPow e n lam k d) /
      (2 : ℚ) ^ (e - 1)) / (Equiv.Perm.cycleTypeDenom n lam : ℚ) =
      ∑ d ∈ Finset.Icc 1 2, ∑ k ∈ Finset.Icc 2 e,
        (((2 ^ (e - k)).totient : ℚ) / (2 : ℚ) ^ (e - 1)) *
          ((4 : ℚ) ^ ZMod.fTwoPow e n lam k d / (Equiv.Perm.cycleTypeDenom n lam : ℚ)) :=
    fun lam ↦ by rw [Finset.sum_comm]; simp_rw [div_eq_mul_inv, Finset.sum_mul, mul_assoc,
      mul_left_comm]
  simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm

/-- Counting formula (second form) for isomorphism classes of `n`-element systems with characters
over a cyclic `2`-group `G` of order `2 ^ e` (`3 ≤ e`), splitting off the `k = e` term and
simplifying `(2 ^ (e - k)).totient / 2 ^ (e - 1) = 2 ^ (-k)` for `2 ≤ k ≤ e - 1`. -/
theorem escCount_cyclic_twoPow_three_le_eq {G F : Type*} [CommGroup G] [Fintype G] [IsCyclic G]
    [Field F] (hF : ∃ ω : F, IsPrimitiveRoot ω (Fintype.card G)) {p e n : ℕ}
    (hp : p.Prime) (hcard : Fintype.card G = p ^ e) (hp2 : p = 2) (he3 : 3 ≤ e) :
    (escCount G F n : ℚ) =
      (1 / (2 : ℚ) ^ (e - 1)) *
        ∑ lam : Equiv.Perm.CyclePartition n,
          ((4 : ℚ) ^ (e * ∑ t ∈ Finset.Icc 1 n, lam t) +
            (4 : ℚ) ^ ((∑ t ∈ (Finset.Icc 1 n).filter (fun t ↦ Nat.Coprime t 2), lam t) +
              e * ∑ t ∈ Finset.Icc 1 (n / 2), lam (2 * t))) /
            (Equiv.Perm.cycleTypeDenom n lam : ℚ) +
      ∑ d ∈ Finset.Icc 1 2, ∑ k ∈ Finset.Icc 2 (e - 1),
        (2 : ℚ) ^ (-(k : ℤ)) *
          ∑ lam : Equiv.Perm.CyclePartition n,
            (4 : ℚ) ^ ZMod.fTwoPow e n lam k d / (Equiv.Perm.cycleTypeDenom n lam : ℚ) := by
  rw [escCount_cyclic_twoPow_three_le hF hp hcard hp2 he3]
  have hIcc_split : Finset.Icc 2 e = insert e (Finset.Icc 2 (e - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have he_notMem : e ∉ Finset.Icc 2 (e - 1) := by rw [Finset.mem_Icc]; omega
  simp_rw [hIcc_split, Finset.sum_insert he_notMem, Finset.sum_add_distrib]; congr 1
  · rw [show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    simp only [Nat.sub_self, pow_zero, Nat.totient_one, Nat.cast_one]
    rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
    exact Finset.sum_congr rfl fun lam _ ↦ by rw [ZMod.fTwoPow_e_one, ZMod.fTwoPow_e_two]; ring
  · refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk; rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
    have hcoeff : (((2 ^ (e - k - 1) * (2 - 1) : ℕ) : ℚ) / (2 : ℚ) ^ (e - 1)) =
        (2 : ℚ) ^ (-(k : ℤ)) := by
      push_cast; rw [show (2 : ℚ) ^ (e - 1) = (2 : ℚ) ^ (e - k - 1) * (2 : ℚ) ^ k by
        rw [← pow_add, show e - k - 1 + k = e - 1 by omega], zpow_neg, zpow_natCast]; field_simp
    rw [hcoeff]

/-! ### Cycle-partition helpers for `n = 1` and `n = 2` -/

private def cyclePart1 : Equiv.Perm.CyclePartition 1 where
  toFun i := if i = 1 then 1 else 0
  eq_zero_of_notMem i hi := by simp only [Finset.mem_Icc] at hi; rw [ite_eq_right (by omega)]
  sum_mul_eq := by simp

private lemma cyclePart1_apply_one : cyclePart1 1 = 1 := rfl
private lemma cycleTypeDenom_cyclePart1 : Equiv.Perm.cycleTypeDenom 1 cyclePart1 = 1 := by
  rw [Equiv.Perm.cycleTypeDenom_def, Finset.Icc_self, Finset.prod_singleton]; decide

private lemma sum_cyclePartition_one {M : Type*} [AddCommMonoid M]
    (f : Equiv.Perm.CyclePartition 1 → M) : ∑ lam, f lam = f cyclePart1 := by
  have huniv : (Finset.univ : Finset (Equiv.Perm.CyclePartition 1)) = {cyclePart1} := by
    ext lam; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    refine Equiv.Perm.CyclePartition.ext_on_Icc fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi; have hi1 : i = 1 := by omega
    subst hi1; rw [cyclePart1_apply_one]; simpa using lam.sum_mul_apply_eq
  rw [huniv, Finset.sum_singleton]

private def cyclePart2A : Equiv.Perm.CyclePartition 2 :=
  ⟨fun i ↦ if i = 1 then 2 else 0,
    fun i hi ↦ by simp only [Finset.mem_Icc] at hi; rw [ite_eq_right (by omega)], by decide⟩
private def cyclePart2B : Equiv.Perm.CyclePartition 2 :=
  ⟨fun i ↦ if i = 2 then 1 else 0,
    fun i hi ↦ by simp only [Finset.mem_Icc] at hi; rw [ite_eq_right (by omega)], by decide⟩
private lemma cyclePart2A_one : cyclePart2A 1 = 2 := rfl
private lemma cyclePart2A_two : cyclePart2A 2 = 0 := by decide
private lemma cyclePart2B_one : cyclePart2B 1 = 0 := by decide
private lemma cyclePart2B_two : cyclePart2B 2 = 1 := rfl
private lemma cycleTypeDenom_cyclePart2A : Equiv.Perm.cycleTypeDenom 2 cyclePart2A = 2 := by
  rw [Equiv.Perm.cycleTypeDenom_def, show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide,
    Finset.prod_pair (by decide)]; decide
private lemma cycleTypeDenom_cyclePart2B : Equiv.Perm.cycleTypeDenom 2 cyclePart2B = 2 := by
  rw [Equiv.Perm.cycleTypeDenom_def, show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide,
    Finset.prod_pair (by decide)]; decide

private lemma sum_cyclePartition_two {M : Type*} [AddCommMonoid M]
    (f : Equiv.Perm.CyclePartition 2 → M) : ∑ lam, f lam = f cyclePart2A + f cyclePart2B := by
  have hne : cyclePart2A ≠ cyclePart2B := fun h ↦ by
    have h1 := congrArg (fun g : Equiv.Perm.CyclePartition 2 ↦ g 1) h
    simp [cyclePart2A, cyclePart2B] at h1
  have huniv :
      (Finset.univ : Finset (Equiv.Perm.CyclePartition 2)) = {cyclePart2A, cyclePart2B} := by
    ext lam; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hsum := lam.sum_mul_apply_eq
    rw [show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide, Finset.sum_pair (by decide),
      one_mul] at hsum
    rcases (by omega : (lam 1 = 2 ∧ lam 2 = 0) ∨ (lam 1 = 0 ∧ lam 2 = 1)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; refine Equiv.Perm.CyclePartition.ext_on_Icc fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi; rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
      · exact h1.trans cyclePart2A_one.symm
      · exact h2.trans cyclePart2A_two.symm
    · right; refine Equiv.Perm.CyclePartition.ext_on_Icc fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi; rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
      · exact h1.trans cyclePart2B_one.symm
      · exact h2.trans cyclePart2B_two.symm
  rw [huniv, Finset.sum_pair hne]

private lemma sum_Icc_two_filter_coprime_two (f : ℕ → ℕ) :
    ∑ t ∈ (Finset.Icc 1 2).filter (fun t ↦ Nat.Coprime t 2), f t = f 1 := by
  rw [show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide, Finset.filter_insert,
    ite_eq_left (Nat.coprime_one_left 2), Finset.filter_singleton,
    ite_eq_right (by decide : ¬ Nat.Coprime 2 2)]; simp

private lemma fPrimePow_of_lt_mul {p e n k d : ℕ} (hp : p.Prime) (hke : k ≤ e) (hd : 0 < d)
    (hnpd : n < p * d) (lam : ℕ → ℕ) :
    ZMod.fPrimePow p e n lam k d =
      k * ∑ t ∈ (Finset.Icc 1 (n / d)).filter (fun t ↦ Nat.Coprime t p), lam (t * d) := by
  rcases lt_or_eq_of_le hke with hk_lt | rfl
  · rw [ZMod.fPrimePow_def]
    have hpow_ge : ∀ s ≥ 1, n < p ^ s * d := fun s hs ↦
      lt_of_lt_of_le hnpd (Nat.mul_le_mul_right d (Nat.le_self_pow (by omega) p))
    have hrange : Finset.range (e - k) = insert 0 (Finset.Ico 1 (e - k)) := by
      ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hrest : ∑ s ∈ Finset.Ico 1 (e - k), (k + s) *
        ∑ t ∈ (Finset.Icc 1 (n / (p ^ s * d))).filter (fun t ↦ Nat.Coprime t p),
          lam (t * p ^ s * d) = 0 := Finset.sum_eq_zero fun s hs ↦ by
      rw [Finset.mem_Ico] at hs; rw [Nat.div_eq_of_lt (hpow_ge s hs.1),
        Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.filter_empty, Finset.sum_empty, mul_zero]
    rw [Nat.div_eq_of_lt (hpow_ge (e - k) (by omega)), Finset.Icc_eq_empty_of_lt zero_lt_one,
      Finset.sum_empty, mul_zero, add_zero, hrange, Finset.sum_insert (by simp), hrest, add_zero]
    simp only [add_zero, pow_zero, one_mul, mul_one]
  · rw [ZMod.fPrimePow_e_eq]; congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext t; simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ht ↦ ⟨ht, ?_⟩, fun h ↦ h.1⟩
    have htd : t < p := by have := (Nat.le_div_iff_mul_le hd).mp ht.2; nlinarith
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ht.1 htd)).symm

private lemma sum_Ico_div_two_pow_eq_zero {lo hi k : ℕ} (hlo : 2 ≤ lo) (lam : ℕ → ℕ) :
    ∑ s ∈ Finset.Ico lo hi, (k + s) *
      ∑ t ∈ (Finset.Icc 1 (2 / 2 ^ s)).filter (fun t ↦ Nat.Coprime t 2), lam (t * 2 ^ s) = 0 :=
  Finset.sum_eq_zero fun s hs ↦ by
    rw [Finset.mem_Ico] at hs
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le (by decide)
      (Nat.pow_le_pow_right two_pos (hlo.trans hs.1))),
      Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.filter_empty, Finset.sum_empty, mul_zero]

/-! ### Corollary 2.5 -/

/-- For `n = 1` and a cyclic group `G` of prime-power order `p ^ e` (`1 ≤ e`) with
`p ≠ 2 ∨ e ≤ 2`, `CommGroup.escCount G F 1 = p ^ e + 2 * ∑ j ∈ Finset.range e, p ^ j`. -/
theorem escCount_cyclic_primePow_one_of_odd_or_le_two {G F : Type*} [CommGroup G] [Fintype G]
    [IsCyclic G] [Field F] (hF : ∃ ω : F, IsPrimitiveRoot ω (Fintype.card G)) {p e : ℕ}
    (hp : p.Prime) (he : 1 ≤ e) (hcard : Fintype.card G = p ^ e) (hpe : p ≠ 2 ∨ e ≤ 2) :
    escCount G F 1 = p ^ e + 2 * ∑ j ∈ Finset.range e, p ^ j := by
  have h1 := escCount_cyclic_primePow_of_odd_or_le_two (n := 1) hF hp he hcard hpe
  have hlt : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
  have hp1_ne : (p : ℚ) - 1 ≠ 0 := by linarith
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hdiv_1 : ∀ k ∈ Finset.Icc 1 e,
      ∑ d ∈ (p - 1).divisors, (Nat.totient d : ℚ) * ∑ lam : Equiv.Perm.CyclePartition 1,
        (p : ℚ) ^ (2 * ZMod.fPrimePow p e 1 lam k d) / (Equiv.Perm.cycleTypeDenom 1 lam : ℚ) =
        (p : ℚ) ^ (2 * k) + ((p : ℚ) - 2) := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    have h1mem : 1 ∈ (p - 1).divisors :=
      Nat.one_mem_divisors.mpr (Nat.sub_pos_of_lt hp.one_lt).ne'
    have hsum_tot := sum_divisors_totient_rat hp
    rw [← Finset.add_sum_erase _ _ h1mem, Nat.totient_one, Nat.cast_one] at hsum_tot
    rw [← Finset.add_sum_erase _ _ h1mem, Nat.totient_one, Nat.cast_one, one_mul]
    have herase : ∑ d ∈ (p - 1).divisors.erase 1, (Nat.totient d : ℚ) *
        ∑ lam : Equiv.Perm.CyclePartition 1, (p : ℚ) ^ (2 * ZMod.fPrimePow p e 1 lam k d) /
          (Equiv.Perm.cycleTypeDenom 1 lam : ℚ) =
        ∑ d ∈ (p - 1).divisors.erase 1, (Nat.totient d : ℚ) :=
      Finset.sum_congr rfl fun d hd ↦ by
        have hd_gt : 1 < d := by
          have := Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase hd)
          have := Finset.ne_of_mem_erase hd; omega
        rw [Finset.sum_congr rfl fun lam _ ↦ by
          rw [ZMod.fPrimePow_eq_zero_of_lt lam hd_gt, mul_zero, pow_zero],
          Equiv.Perm.sum_inv_cycleTypeDenom_eq_one, mul_one]
    rw [herase, sum_cyclePartition_one, cycleTypeDenom_cyclePart1, Nat.cast_one, div_one,
      fPrimePow_of_lt_mul hp hk.2 one_pos (by simpa using hp.one_lt), Nat.div_one,
      Finset.Icc_self, Finset.filter_singleton, ite_eq_left (Nat.coprime_one_left p),
      Finset.sum_singleton, Nat.mul_one, cyclePart1_apply_one, mul_one]; linarith
  rw [hdiv_1 e (Finset.mem_Icc.mpr ⟨he, le_rfl⟩)] at h1
  have h1_k : ∑ k ∈ Finset.Icc 1 (e - 1), (p : ℚ) ^ (-(k : ℤ)) * ∑ d ∈ (p - 1).divisors,
      (Nat.totient d : ℚ) * ∑ lam : Equiv.Perm.CyclePartition 1,
        (p : ℚ) ^ (2 * ZMod.fPrimePow p e 1 lam k d) / (Equiv.Perm.cycleTypeDenom 1 lam : ℚ) =
      ∑ k ∈ Finset.Icc 1 (e - 1), ((p : ℚ) ^ k + (p : ℚ) ^ (-(k : ℤ)) * ((p : ℚ) - 2)) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_Icc] at hk; rw [hdiv_1 k (Finset.mem_Icc.mpr ⟨hk.1, by omega⟩), mul_add]
      congr 1; simpa [show k + k = 2 * k by omega] using zpow_neg_mul_pow_add hp_ne k k
  rw [h1_k] at h1
  have hrat : (escCount G F 1 : ℚ) = ((p ^ e + 2 * ∑ j ∈ Finset.range e, p ^ j : ℕ) : ℚ) := by
    rw [h1, Icc_sub_one_eq_Ico he, Finset.sum_add_distrib, ← Finset.sum_mul,
      geom_sum_Ico (fun h ↦ hp1_ne (sub_eq_zero.mpr h)) he, pow_one,
      sum_Ico_zpow_neg hp.one_lt he]
    push_cast; rw [geom_sum_eq (fun h ↦ hp1_ne (sub_eq_zero.mpr h)) e]
    have hpow_e : (p : ℚ) ^ e = (p : ℚ) ^ (e - 1) * (p : ℚ) := by
      rw [← pow_succ, Nat.sub_add_cancel he]
    rw [show (p : ℚ) ^ (2 * e) = ((p : ℚ) ^ e) ^ 2 by rw [mul_comm, pow_mul],
      zpow_neg_one, zpow_neg, zpow_natCast]; field_simp; rw [hpow_e]; ring
  exact_mod_cast hrat

/-- For `n = 1` and a cyclic `2`-group `G` of order `2 ^ e` with `3 ≤ e`,
`CommGroup.escCount G F 1 = 2 ^ (e + 1) + 2 ^ e - 2`. -/
theorem escCount_cyclic_twoPow_one {G F : Type*} [CommGroup G] [Fintype G] [IsCyclic G] [Field F]
    (hF : ∃ ω : F, IsPrimitiveRoot ω (Fintype.card G)) {p e : ℕ} (hp : p.Prime)
    (hcard : Fintype.card G = p ^ e) (hp2 : p = 2) (he3 : 3 ≤ e) :
    escCount G F 1 = 2 ^ (e + 1) + 2 ^ e - 2 := by
  have h1 := escCount_cyclic_twoPow_three_le_eq (n := 1) hF hp hcard hp2 he3
  have hf_d2 : ∀ k ∈ Finset.Icc 2 (e - 1), ZMod.fTwoPow e 1 cyclePart1 k 2 = 1 := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    rw [ZMod.fTwoPow_of_ne_one_of_ne e 1 cyclePart1 (by decide) (by omega)]
    have hrest : ∑ s ∈ Finset.Ico 1 (e - k), (k + s) *
        ∑ t ∈ (Finset.Icc 1 (1 / 2 ^ s)).filter (fun t ↦ Nat.Coprime t 2),
          cyclePart1 (t * 2 ^ s) = 0 := Finset.sum_eq_zero fun s hs ↦ by
      rw [Finset.mem_Ico] at hs; rw [Nat.div_eq_of_lt (one_lt_pow₀ (by decide) (by omega)),
        Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.filter_empty, Finset.sum_empty, mul_zero]
    rw [Nat.div_eq_of_lt (one_lt_pow₀ (by decide) (by omega)),
      Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, mul_zero, add_zero, hrest, add_zero,
      Finset.Icc_self, Finset.filter_singleton, ite_eq_left (Nat.coprime_one_left 2),
      Finset.sum_singleton, cyclePart1_apply_one]
  rw [sum_cyclePartition_one, cycleTypeDenom_cyclePart1, Nat.cast_one, div_one] at h1
  simp only [Finset.Icc_self, Finset.sum_singleton, cyclePart1_apply_one, mul_one,
    show 1 / 2 = 0 by decide, Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty,
    mul_zero, add_zero, Finset.filter_singleton, ite_eq_left (Nat.coprime_one_left 2)] at h1
  rw [show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at h1
  have hsum_d1 :
      ∑ k ∈ Finset.Icc 2 (e - 1), (2 : ℚ) ^ (-(k : ℤ)) * ∑ lam : Equiv.Perm.CyclePartition 1,
        (4 : ℚ) ^ ZMod.fTwoPow e 1 lam k 1 / (Equiv.Perm.cycleTypeDenom 1 lam : ℚ) =
        ∑ k ∈ Finset.Icc 2 (e - 1), (2 : ℚ) ^ k := Finset.sum_congr rfl fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    rw [sum_cyclePartition_one, cycleTypeDenom_cyclePart1, Nat.cast_one, div_one,
      ZMod.fTwoPow_one_right, fPrimePow_of_lt_mul Nat.prime_two (by omega) one_pos (by decide),
      Nat.div_one, Finset.Icc_self, Finset.filter_singleton,
      ite_eq_left (Nat.coprime_one_left 2), Finset.sum_singleton, Nat.mul_one,
      cyclePart1_apply_one, mul_one, show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_mul]
    simpa [show k + k = 2 * k by omega] using zpow_neg_mul_pow_add (by norm_num : (2 : ℚ) ≠ 0) k k
  have hsum_d2 :
      ∑ k ∈ Finset.Icc 2 (e - 1), (2 : ℚ) ^ (-(k : ℤ)) * ∑ lam : Equiv.Perm.CyclePartition 1,
        (4 : ℚ) ^ ZMod.fTwoPow e 1 lam k 2 / (Equiv.Perm.cycleTypeDenom 1 lam : ℚ) =
        4 * ∑ k ∈ Finset.Icc 2 (e - 1), (2 : ℚ) ^ (-(k : ℤ)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k hk ↦ by
      rw [sum_cyclePartition_one, cycleTypeDenom_cyclePart1, Nat.cast_one, div_one, hf_d2 k hk,
        pow_one, mul_comm]
  have hgeom2 := sum_Ico_zpow_neg (p := 2) (a := 2) (b := e) (by decide) (by omega)
  rw [show ((2 : ℕ) : ℚ) = 2 from rfl] at hgeom2
  rw [hsum_d1, hsum_d2, Icc_sub_one_eq_Ico (by omega),
    geom_sum_Ico (by norm_num) (by omega : 2 ≤ e), hgeom2] at h1
  have hrat : (escCount G F 1 : ℚ) = ((2 ^ (e + 1) + 2 ^ e - 2 : ℕ) : ℚ) := by
    have hle : 2 ≤ 2 ^ (e + 1) + 2 ^ e := by
      have : 2 ^ 1 ≤ 2 ^ e := Nat.pow_le_pow_right two_pos (by omega); omega
    rw [Nat.cast_sub hle]; push_cast; rw [h1]
    have h4 : (4 : ℚ) ^ e = (2 : ℚ) ^ (e + 1) * (2 : ℚ) ^ (e - 1) := by
      rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_mul, ← pow_add,
        show e + 1 + (e - 1) = 2 * e by omega]
    have hpow_e : (2 : ℚ) ^ e = (2 : ℚ) ^ (e - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [h4, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]; field_simp; rw [hpow_e]; ring
  exact_mod_cast hrat

/-! ### Corollary 2.6 -/

/-- Closed-form rational formula for `CommGroup.escCount G F 2` when `G` is cyclic of prime-power
order `p ^ e` (`1 ≤ e`) for an odd prime `p`. -/
theorem escCount_cyclic_primePow_two_of_odd {G F : Type*} [CommGroup G] [Fintype G] [IsCyclic G]
    [Field F] (hF : ∃ ω : F, IsPrimitiveRoot ω (Fintype.card G)) {p e : ℕ} (hp : p.Prime)
    (he : 1 ≤ e) (hcard : Fintype.card G = p ^ e) (hp2 : p ≠ 2) :
    (escCount G F 2 : ℚ) =
      1 + ((p : ℚ) ^ (3 * e) - (p : ℚ) ^ 3) / (2 * ((p : ℚ) ^ 3 - 1)) +
        ((1 / 2 : ℚ) * (p : ℚ) ^ (3 * e + 1) + (p : ℚ) ^ (e + 1) + (p : ℚ) ^ e - p - 3 / 2) /
          ((p : ℚ) - 1) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have h1 := escCount_cyclic_primePow_of_odd_or_le_two_eq (n := 2) hF hp he hcard (Or.inl hp2)
  have hfilt : (p - 1).divisors.filter (· ≤ 2) = {1, 2} := by
    ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    have hp_sub1 : p - 1 ≠ 0 := (Nat.sub_pos_of_lt hp.one_lt).ne'
    constructor
    · rintro ⟨⟨hd_dvd, _⟩, hd2⟩
      have hd_pos := Nat.pos_of_dvd_of_pos hd_dvd (Nat.sub_pos_of_lt hp.one_lt); omega
    · rintro (rfl | rfl)
      · exact ⟨⟨one_dvd _, hp_sub1⟩, by decide⟩
      · exact ⟨⟨(hp.even_sub_one hp2).two_dvd, hp_sub1⟩, le_rfl⟩
  rw [hfilt] at h1
  have hcop2 : Nat.Coprime 2 p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt two_pos hp3)).symm
  have hf_d1 : ∀ k ≤ e, ∀ lam : ℕ → ℕ, ZMod.fPrimePow p e 2 lam k 1 = k * (lam 1 + lam 2) :=
    fun k hk lam ↦ by
      rw [fPrimePow_of_lt_mul hp hk one_pos (by omega), Nat.div_one,
        show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide, Finset.filter_insert,
        ite_eq_left (Nat.coprime_one_left p), Finset.filter_singleton, ite_eq_left hcop2,
        Finset.sum_pair (by decide), mul_one, mul_one]
  have hf_d2 : ∀ k ≤ e, ∀ lam : ℕ → ℕ, ZMod.fPrimePow p e 2 lam k 2 = k * lam 2 :=
    fun k hk lam ↦ by
      rw [fPrimePow_of_lt_mul hp hk two_pos (by omega), show (2 : ℕ) / 2 = 1 by decide,
        Finset.Icc_self, Finset.filter_singleton, ite_eq_left (Nat.coprime_one_left p),
        Finset.sum_singleton, one_mul]
  have hsum_k : ∀ k ∈ Finset.Icc 1 (e - 1),
      ∑ d ∈ ({1, 2} : Finset ℕ), (Nat.totient d : ℚ) *
        ((∑ lam : Equiv.Perm.CyclePartition 2, (p : ℚ) ^ (2 * ZMod.fPrimePow p e 2 lam k d) /
          (Equiv.Perm.cycleTypeDenom 2 lam : ℚ)) - 1) =
        ((p : ℚ) ^ (4 * k) + 2 * (p : ℚ) ^ (2 * k) - 3) / 2 := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), sum_cyclePartition_two, sum_cyclePartition_two,
      cycleTypeDenom_cyclePart2A, cycleTypeDenom_cyclePart2B, hf_d1 k (by omega),
      hf_d1 k (by omega), hf_d2 k (by omega), hf_d2 k (by omega),
      cyclePart2A_one, cyclePart2A_two, cyclePart2B_one, cyclePart2B_two]; norm_num; ring
  have hsum_e :
      ∑ d ∈ ({1, 2} : Finset ℕ), (Nat.totient d : ℚ) *
        ((∑ lam : Equiv.Perm.CyclePartition 2,
            (p : ℚ) ^ (2 * e * ∑ t ∈ Finset.Icc 1 (2 / d), lam (t * d)) /
              (Equiv.Perm.cycleTypeDenom 2 lam : ℚ)) - 1) =
        ((p : ℚ) ^ (4 * e) + 2 * (p : ℚ) ^ (2 * e) - 3) / 2 := by
    rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), sum_cyclePartition_two, sum_cyclePartition_two,
      cycleTypeDenom_cyclePart2A, cycleTypeDenom_cyclePart2B]
    simp only [Nat.div_one, show (2 : ℕ) / 2 = 1 by decide,
      show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide, Finset.Icc_self,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Finset.sum_singleton, mul_one, one_mul,
      cyclePart2A_one, cyclePart2A_two, cyclePart2B_one, cyclePart2B_two]; norm_num; ring
  rw [hsum_e] at h1
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h1_k :
      ∑ k ∈ Finset.Icc 1 (e - 1), (p : ℚ) ^ (-(k : ℤ)) * ∑ d ∈ ({1, 2} : Finset ℕ),
        (Nat.totient d : ℚ) * ((∑ lam : Equiv.Perm.CyclePartition 2,
          (p : ℚ) ^ (2 * ZMod.fPrimePow p e 2 lam k d) /
            (Equiv.Perm.cycleTypeDenom 2 lam : ℚ)) - 1) =
        ∑ k ∈ Finset.Icc 1 (e - 1),
          ((1 / 2 : ℚ) * ((p : ℚ) ^ 3) ^ k + (p : ℚ) ^ k - (3 / 2 : ℚ) * (p : ℚ) ^ (-(k : ℤ))) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [hsum_k k hk]
      have h4k := zpow_neg_mul_pow_add hp_ne k (3 * k)
      rw [show k + 3 * k = 4 * k by omega, show (p : ℚ) ^ (3 * k) = ((p : ℚ) ^ 3) ^ k by
        rw [← pow_mul]] at h4k
      have h2k := zpow_neg_mul_pow_add hp_ne k k
      rw [show k + k = 2 * k by omega] at h2k
      linear_combination (1 / 2 : ℚ) * h4k + h2k
  rw [h1_k] at h1
  have hlt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
  have hp1_ne : (p : ℚ) - 1 ≠ 0 := by linarith
  have hlt3 : (1 : ℚ) < (p : ℚ) ^ 3 := one_lt_pow₀ hlt1 (by decide)
  have hp3_ne : (p : ℚ) ^ 3 - 1 ≠ 0 := by linarith
  rw [h1, Icc_sub_one_eq_Ico he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, geom_sum_Ico (fun h ↦ hp3_ne (sub_eq_zero.mpr h)) he,
    geom_sum_Ico (fun h ↦ hp1_ne (sub_eq_zero.mpr h)) he, sum_Ico_zpow_neg hp.one_lt he]
  have hpow_4e : (p : ℚ) ^ (4 * e) = (p : ℚ) ^ (3 * e + 1) * (p : ℚ) ^ (e - 1) := by
    rw [← pow_add, show 3 * e + 1 + (e - 1) = 4 * e by omega]
  have hpow_2e : (p : ℚ) ^ (2 * e) = (p : ℚ) ^ (e + 1) * (p : ℚ) ^ (e - 1) := by
    rw [← pow_add, show e + 1 + (e - 1) = 2 * e by omega]
  have hpow_e : (p : ℚ) ^ e = (p : ℚ) ^ (e - 1) * (p : ℚ) := by
    rw [← pow_succ, Nat.sub_add_cancel he]
  rw [← pow_mul, pow_one, pow_one, show (-(1 : ℕ) : ℤ) = -1 from rfl, zpow_neg_one, zpow_neg,
    zpow_natCast, hpow_4e, hpow_2e]; field_simp; rw [hpow_e]; ring

/-- For a cyclic group `G` of order `4` and `n = 2`, `CommGroup.escCount G F 2 = 76`. -/
theorem escCount_cyclic_four_two {G F : Type*} [CommGroup G] [Fintype G] [IsCyclic G] [Field F]
    (hF : ∃ ω : F, IsPrimitiveRoot ω (Fintype.card G)) (hcard : Fintype.card G = 4) :
    escCount G F 2 = 76 := by
  have h1 := escCount_cyclic_primePow_of_odd_or_le_two (n := 2) hF Nat.prime_two (by decide : 1 ≤ 2)
    (by simpa using hcard) (Or.inr le_rfl)
  have hf1 : ∀ lam : Equiv.Perm.CyclePartition 2,
      ZMod.fPrimePow 2 2 2 lam 1 1 = lam 1 + 2 * lam 2 := fun lam ↦ by
    rw [ZMod.fPrimePow_def]; simp only [Nat.reduceSub, Finset.range_one, pow_zero, mul_one,
      Finset.sum_singleton, add_zero, one_mul, Nat.div_one, pow_one, show (2 : ℕ) / 2 = 1 by decide,
      Finset.Icc_self, sum_Icc_two_filter_coprime_two]
  rw [show (2 - 1 : ℕ).divisors = {1} by decide, Finset.sum_singleton, Nat.totient_one,
    Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton, sum_cyclePartition_two,
    sum_cyclePartition_two, cycleTypeDenom_cyclePart2A, cycleTypeDenom_cyclePart2B] at h1
  simp only [ZMod.fPrimePow_e_eq, Nat.div_one, show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), mul_one, hf1, cyclePart2A_one, cyclePart2A_two,
    cyclePart2B_one, cyclePart2B_two] at h1
  exact_mod_cast (by rw [h1]; norm_num : (escCount G F 2 : ℚ) = ((76 : ℕ) : ℚ))

/-- For a cyclic group `G` of order `2` and `n = 2`, `CommGroup.escCount G F 2 = 10`. -/
theorem escCount_cyclic_two_two {G F : Type*} [CommGroup G] [Fintype G] [IsCyclic G] [Field F]
    (hF : ∃ ω : F, IsPrimitiveRoot ω (Fintype.card G)) (hcard : Fintype.card G = 2) :
    escCount G F 2 = 10 := by
  have h1 := escCount_cyclic_primePow_of_odd_or_le_two (n := 2) hF Nat.prime_two le_rfl
    (by simpa using hcard) (Or.inr (by decide))
  rw [show (2 - 1 : ℕ).divisors = {1} by decide, Finset.sum_singleton, Nat.totient_one,
    Nat.sub_self, show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty, add_zero,
    sum_cyclePartition_two, cycleTypeDenom_cyclePart2A, cycleTypeDenom_cyclePart2B] at h1
  simp only [ZMod.fPrimePow_e_eq, Nat.div_one, show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), mul_one, one_mul, cyclePart2A_one, cyclePart2A_two,
    cyclePart2B_one, cyclePart2B_two] at h1
  exact_mod_cast (by rw [h1]; norm_num : (escCount G F 2 : ℚ) = ((10 : ℕ) : ℚ))

private lemma fTwoPow_two_d1 {e k : ℕ} (hke : k < e) (lam : ℕ → ℕ) :
    ZMod.fTwoPow e 2 lam k 1 = k * lam 1 + (k + 1) * lam 2 := by
  rw [ZMod.fTwoPow_one_right, ZMod.fPrimePow_def]
  by_cases hke1 : e - k = 1
  · rw [hke1, Finset.range_one, Finset.sum_singleton]; simp only [add_zero, pow_zero, mul_one,
      Nat.div_one, pow_one, Nat.reduceDiv, Finset.Icc_self, sum_Icc_two_filter_coprime_two,
      Finset.sum_singleton, one_mul, show e = k + 1 by omega]
  · have hrange : Finset.range (e - k) = insert 0 (insert 1 (Finset.Ico 2 (e - k))) := by
      ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hrest : ∑ s ∈ Finset.Ico 2 (e - k), (k + s) * ∑ t ∈ (Finset.Icc 1 (2 / (2 ^ s * 1))).filter
        (fun t ↦ Nat.Coprime t 2), lam (t * 2 ^ s * 1) = 0 := by
      simpa only [mul_one] using sum_Ico_div_two_pow_eq_zero (lo := 2) (hi := e - k) (k := k)
        le_rfl lam
    rw [show 2 / (2 ^ (e - k) * 1) = 0 by rw [mul_one]; exact Nat.div_eq_of_lt (lt_of_lt_of_le
      (by decide) (Nat.pow_le_pow_right two_pos (by omega : 2 ≤ e - k))),
      Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, mul_zero, add_zero, hrange,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), hrest, add_zero]
    simp only [add_zero, pow_zero, mul_one, Nat.div_one, pow_one, Nat.reduceDiv, Finset.Icc_self,
      Finset.filter_singleton, ite_eq_left (Nat.coprime_one_left 2), Finset.sum_singleton,
      one_mul, sum_Icc_two_filter_coprime_two]

private lemma fTwoPow_two_d2 {e k : ℕ} (hke : k < e) (lam : ℕ → ℕ) :
    ZMod.fTwoPow e 2 lam k 2 = lam 1 + (k + 1) * lam 2 := by
  rw [ZMod.fTwoPow_of_ne_one_of_ne e 2 lam (by decide) hke.ne, sum_Icc_two_filter_coprime_two]
  by_cases hke1 : e - k = 1
  · simp [Finset.Icc_self, show e = k + 1 by omega]
  · have hIco : Finset.Ico 1 (e - k) = insert 1 (Finset.Ico 2 (e - k)) := by
      ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right two_pos
      (by omega : 2 ≤ e - k))), Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, mul_zero,
      add_zero, hIco, Finset.sum_insert (by simp), sum_Ico_div_two_pow_eq_zero le_rfl lam,
      add_zero]
    simp only [pow_one, Nat.reduceDiv, Finset.Icc_self, Finset.filter_singleton,
      ite_eq_left (Nat.coprime_one_left 2), Finset.sum_singleton, one_mul]

/-- Closed-form rational formula for `CommGroup.escCount G F 2` when `G` is cyclic of order
`2 ^ e` with `3 ≤ e`. -/
theorem escCount_cyclic_twoPow_two {G F : Type*} [CommGroup G] [Fintype G] [IsCyclic G] [Field F]
    (hF : ∃ ω : F, IsPrimitiveRoot ω (Fintype.card G)) {p e : ℕ} (hp : p.Prime)
    (hcard : Fintype.card G = p ^ e) (hp2 : p = 2) (he3 : 3 ≤ e) :
    (escCount G F 2 : ℚ) =
      (15 / 14 : ℚ) * (2 : ℚ) ^ (3 * e) + 3 * (2 : ℚ) ^ (e + 1) - 116 / 7 := by
  have h1 := escCount_cyclic_twoPow_three_le_eq (n := 2) hF hp hcard hp2 he3
  rw [sum_cyclePartition_two, cycleTypeDenom_cyclePart2A, cycleTypeDenom_cyclePart2B] at h1
  simp only [show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), show (2 : ℕ) / 2 = 1 by decide, Finset.Icc_self,
    Finset.sum_singleton, mul_one] at h1
  rw [show ({1, 2} : Finset ℕ) = Finset.Icc 1 2 by decide, sum_Icc_two_filter_coprime_two,
    sum_Icc_two_filter_coprime_two, cyclePart2A_one, cyclePart2A_two, cyclePart2B_one,
    cyclePart2B_two] at h1
  have h4pow : ∀ m : ℕ, (4 : ℚ) ^ m = (2 : ℚ) ^ (2 * m) := fun m ↦ by
    rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_mul]
  have h8pow : ∀ m : ℕ, ((2 : ℚ) ^ 3) ^ m = (2 : ℚ) ^ (3 * m) := fun m ↦ by rw [← pow_mul]
  have h2ne : (2 : ℚ) ≠ 0 := by norm_num
  have hsum_d1 :
      ∑ k ∈ Finset.Icc 2 (e - 1), (2 : ℚ) ^ (-(k : ℤ)) * ∑ lam : Equiv.Perm.CyclePartition 2,
        (4 : ℚ) ^ ZMod.fTwoPow e 2 lam k 1 / (Equiv.Perm.cycleTypeDenom 2 lam : ℚ) =
        ∑ k ∈ Finset.Icc 2 (e - 1), ((1 / 2 : ℚ) * ((2 : ℚ) ^ 3) ^ k + 2 * (2 : ℚ) ^ k) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      rw [sum_cyclePartition_two, cycleTypeDenom_cyclePart2A, cycleTypeDenom_cyclePart2B,
        fTwoPow_two_d1 (by omega), fTwoPow_two_d1 (by omega), cyclePart2A_one, cyclePart2A_two,
        cyclePart2B_one, cyclePart2B_two]; simp only [mul_zero, add_zero, mul_one, zero_add]
      have ha := zpow_neg_mul_pow_add h2ne k (3 * k)
      rw [show k + 3 * k = 2 * (k * 2) by omega, ← h4pow, ← h8pow] at ha
      have hb : (2 : ℚ) ^ (-(k : ℤ)) * (4 : ℚ) ^ (k + 1) = 4 * (2 : ℚ) ^ k := by
        have h0 := zpow_neg_mul_pow_add h2ne k (k + 2)
        rw [show k + (k + 2) = 2 * (k + 1) by omega, ← h4pow] at h0
        rw [h0, pow_add, show (2 : ℚ) ^ 2 = 4 by norm_num, mul_comm]
      linear_combination (1 / 2 : ℚ) * ha + (1 / 2 : ℚ) * hb
  have hsum_d2 :
      ∑ k ∈ Finset.Icc 2 (e - 1), (2 : ℚ) ^ (-(k : ℤ)) * ∑ lam : Equiv.Perm.CyclePartition 2,
        (4 : ℚ) ^ ZMod.fTwoPow e 2 lam k 2 / (Equiv.Perm.cycleTypeDenom 2 lam : ℚ) =
        ∑ k ∈ Finset.Icc 2 (e - 1), (8 * (2 : ℚ) ^ (-(k : ℤ)) + 2 * (2 : ℚ) ^ k) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      rw [sum_cyclePartition_two, cycleTypeDenom_cyclePart2A, cycleTypeDenom_cyclePart2B,
        fTwoPow_two_d2 (by omega), fTwoPow_two_d2 (by omega), cyclePart2A_one, cyclePart2A_two,
        cyclePart2B_one, cyclePart2B_two]; simp only [mul_zero, add_zero, mul_one, zero_add]
      have hb : (2 : ℚ) ^ (-(k : ℤ)) * (4 : ℚ) ^ (k + 1) = 4 * (2 : ℚ) ^ k := by
        have h0 := zpow_neg_mul_pow_add h2ne k (k + 2)
        rw [show k + (k + 2) = 2 * (k + 1) by omega, ← h4pow] at h0
        rw [h0, pow_add, show (2 : ℚ) ^ 2 = 4 by norm_num, mul_comm]
      linear_combination (1 / 2 : ℚ) * hb
  have hgeom2 := sum_Ico_zpow_neg (p := 2) (a := 2) (b := e) (by decide) (by omega)
  rw [show ((2 : ℕ) : ℚ) = 2 from rfl] at hgeom2
  rw [hsum_d1, hsum_d2, Icc_sub_one_eq_Ico (by omega), Finset.sum_add_distrib,
    Finset.sum_add_distrib] at h1
  simp_rw [← Finset.mul_sum] at h1
  rw [geom_sum_Ico (by norm_num : (2 : ℚ) ^ 3 ≠ 1) (by omega : 2 ≤ e),
    geom_sum_Ico (by norm_num : (2 : ℚ) ≠ 1) (by omega : 2 ≤ e), hgeom2] at h1
  rw [h1]; simp only [add_zero, zero_add, mul_zero, mul_one]
  have h4_2e : (4 : ℚ) ^ (e * 2) = (2 : ℚ) ^ (3 * e) * (2 : ℚ) ^ e := by
    rw [h4pow, ← pow_add, show 3 * e + e = 2 * (e * 2) by omega]
  have h4_e : (4 : ℚ) ^ e = (2 : ℚ) ^ e * (2 : ℚ) ^ e := by
    rw [h4pow, ← pow_add, show e + e = 2 * e by omega]
  have hpow_e : (2 : ℚ) ^ e = (2 : ℚ) ^ (e - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [h4_2e, h4_e, h8pow e, show (2 : ℚ) ^ (e + 1) = 2 * (2 : ℚ) ^ e by rw [pow_succ']]
  simp_rw [zpow_neg, zpow_natCast]; push_cast; field_simp; rw [hpow_e]; ring

/-! ### Corollary 2.7 -/

/-- Simplified divisor-sum counting formula for `CommGroup.escCount G F n` when `|G| = p` for
a prime `p`. -/
theorem escCount_cyclic_prime {G F : Type*} [CommGroup G] [Fintype G] [Field F]
    (hF : ∃ ω : F, IsPrimitiveRoot ω (Fintype.card G)) {p n : ℕ} (hp : p.Prime)
    (hcard : Fintype.card G = p) : (escCount G F n : ℚ) = 1 + (1 / ((p : ℚ) - 1)) *
      ∑ d ∈ (p - 1).divisors.filter (· ≤ n), (Nat.totient d : ℚ) *
        ((∑ lam : Equiv.Perm.CyclePartition n, (p : ℚ) ^ (2 * ∑ t ∈ Finset.Icc 1 (n / d),
          lam (t * d)) / (Equiv.Perm.cycleTypeDenom n lam : ℚ)) - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcyc : IsCyclic G := isCyclic_of_prime_card (by simpa using hcard)
  simpa only [Nat.sub_self, pow_zero, one_mul, mul_one, show Finset.Icc 1 0 = ∅ by decide,
    Finset.sum_empty, add_zero] using escCount_cyclic_primePow_of_odd_or_le_two_eq hF hp le_rfl
    (by simpa using hcard) (Or.inr (by decide))

end CommGroup

end Papers.arxiv_math_0612500

end
