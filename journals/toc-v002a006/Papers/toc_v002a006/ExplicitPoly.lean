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
public import Papers.toc_v002a006.IntervalPartitions

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Multilinear Polynomial Construction

This module formalizes Section 5.1 (the recursively defined multilinear polynomial family `f_t`,
its variable support, multilinearity, naturality under ring homomorphisms, and `{0, 1}`-coefficient
property) of Ran Raz, *Separation of Multilinear Circuit and Formula Size* (Theory of Computing
2(6):121–135, 2006, `doi:10.4086/toc.2006.v002a006`).

## Main definitions

* `Papers.toc_v002a006.AuxVar`: auxiliary-variable index type `𝒯⁴` indexing `(t, t₁, t₂, t₃)`.
* `Papers.toc_v002a006.numAuxVars`, `Papers.toc_v002a006.numVars`: variable counts.
* `Papers.toc_v002a006.totalVarEquiv`: canonical bijection
  `Fin (2 * m) ⊕ AuxVar m ≃ Fin (numVars m)`.
* `Papers.toc_v002a006.allowedVars`: syntactic variable budget of an interval pair `t`.
* `Papers.toc_v002a006.razPolyPair`, `Papers.toc_v002a006.razPoly`,
  `Papers.toc_v002a006.razPolyFin`: the recursively defined explicit multilinear polynomials `f_t`
  and `f = f_{([2m], ∅)}`.

## Main results

* `Papers.toc_v002a006.vars_razPolyPair_subset`: every variable of `f_t` lies in
  `allowedVars m t`.
* `Papers.toc_v002a006.isMultilinearPoly_razPolyPair`,
  `Papers.toc_v002a006.isMultilinearPoly_razPolyFin`: every `f_t` and `f` is multilinear.
* `Papers.toc_v002a006.coeff_razPolyFin_zero_or_one`: every coefficient of `razPolyFin m R` is
  `0` or `1`.
-/

public section

namespace Papers.toc_v002a006

open Cslib.Circuits MvPolynomial

/-- Auxiliary variables `y_{t, t₁, t₂, t₃}` indexed by quadruples of interval pairs in
`Fin (2 * m)`. -/
abbrev AuxVar (m : ℕ) :=
  IntervalPair (2 * m) × IntervalPair (2 * m) × IntervalPair (2 * m) × IntervalPair (2 * m)

/-- Number of auxiliary variables `|AuxVar m|`. -/
@[expose] def numAuxVars (m : ℕ) : ℕ := Fintype.card (AuxVar m)

/-- Total number of variables `2 * m + |AuxVar m|`. -/
@[expose] def numVars (m : ℕ) : ℕ := 2 * m + numAuxVars m

/-- `numAuxVars m ≤ (2 * m + 1) ^ 16`. -/
theorem numAuxVars_le (m : ℕ) : numAuxVars m ≤ (2 * m + 1) ^ 16 := by
  have h := IntervalPair.card_le (2 * m)
  simp only [numAuxVars, AuxVar, Fintype.card_prod]
  have h1 : Fintype.card (IntervalPair (2 * m)) * Fintype.card (IntervalPair (2 * m)) ≤
      (2 * m + 1) ^ 4 * (2 * m + 1) ^ 4 := Nat.mul_le_mul h h
  have h2 : (Fintype.card (IntervalPair (2 * m)) *
      (Fintype.card (IntervalPair (2 * m)) * Fintype.card (IntervalPair (2 * m)))) ≤
      (2 * m + 1) ^ 4 * ((2 * m + 1) ^ 4 * (2 * m + 1) ^ 4) :=
    Nat.mul_le_mul h h1
  calc Fintype.card (IntervalPair (2 * m)) *
        (Fintype.card (IntervalPair (2 * m)) *
          (Fintype.card (IntervalPair (2 * m)) * Fintype.card (IntervalPair (2 * m))))
      ≤ (2 * m + 1) ^ 4 * ((2 * m + 1) ^ 4 * ((2 * m + 1) ^ 4 * (2 * m + 1) ^ 4)) :=
        Nat.mul_le_mul h h2
    _ = (2 * m + 1) ^ 16 := by ring

/-- `numVars m ≤ 2 * m + (2 * m + 1) ^ 16`. -/
theorem numVars_le (m : ℕ) : numVars m ≤ 2 * m + (2 * m + 1) ^ 16 :=
  Nat.add_le_add_left (numAuxVars_le m) (2 * m)

/-- `Fintype.card (IntervalPair (2 * m)) ≤ numAuxVars m`. -/
theorem card_intervalPair_le_numAuxVars (m : ℕ) :
    Fintype.card (IntervalPair (2 * m)) ≤ numAuxVars m := by
  set c := Fintype.card (IntervalPair (2 * m))
  have hpos : 1 ≤ c := by
    have : Nonempty (IntervalPair (2 * m)) := ⟨IntervalPair.empty⟩
    exact Fintype.card_pos
  have h1 : 1 ≤ c * c := Nat.mul_le_mul hpos hpos
  have h2 : 1 ≤ c * (c * c) := Nat.mul_le_mul hpos h1
  simp only [numAuxVars, AuxVar, Fintype.card_prod]
  calc c = c * 1 := (mul_one c).symm
    _ ≤ c * (c * (c * c)) := Nat.mul_le_mul_left c h2

/-- Canonical enumeration of `AuxVar m`. -/
noncomputable def auxVarEquiv (m : ℕ) : AuxVar m ≃ Fin (numAuxVars m) :=
  Fintype.equivFin (AuxVar m)

/-- Canonical enumeration of all variables `Fin (2 * m) ⊕ AuxVar m ≃ Fin (numVars m)`,
placing `X`-variables in indices `< 2 * m` and auxiliary variables in indices `≥ 2 * m`. -/
noncomputable def totalVarEquiv (m : ℕ) : Fin (2 * m) ⊕ AuxVar m ≃ Fin (numVars m) :=
  (Equiv.sumCongr (Equiv.refl (Fin (2 * m))) (auxVarEquiv m)).trans finSumFinEquiv

/-- `totalVarEquiv m (.inl i)` has value `i.1 < 2 * m`. -/
@[simp] theorem totalVarEquiv_inl_val (m : ℕ) (i : Fin (2 * m)) :
    (totalVarEquiv m (.inl i)).1 = i.1 := by
  change (finSumFinEquiv (.inl i)).1 = i.1
  simp

/-- `totalVarEquiv m (.inr a)` has value `2 * m + (auxVarEquiv m a).1`. -/
@[simp] theorem totalVarEquiv_inr_val (m : ℕ) (a : AuxVar m) :
    (totalVarEquiv m (.inr a)).1 = 2 * m + (auxVarEquiv m a).1 := by
  change (finSumFinEquiv (.inr (auxVarEquiv m a))).1 = 2 * m + (auxVarEquiv m a).1
  simp

/-- Syntactic variable budget of an interval pair `t`: `X`-variables in `t.toFinset`, together
with auxiliary variables `a = (t', q)` where `4 ≤ t'.length`, `t'.toFinset ⊆ t.toFinset`, and
`t'.scaledL ≤ t.scaledL`. -/
@[expose] noncomputable def allowedVars (m : ℕ) (t : IntervalPair (2 * m)) :
    Finset (Fin (2 * m) ⊕ AuxVar m) := by
  classical
  exact t.toFinset.image Sum.inl ∪
    (Finset.univ.filter fun a : AuxVar m =>
      4 ≤ a.1.length ∧ a.1.toFinset ⊆ t.toFinset ∧ a.1.scaledL ≤ t.scaledL).image Sum.inr

/-- Disjoint interval pairs have disjoint `allowedVars`. -/
theorem disjoint_allowedVars {m : ℕ} {t₁ t₂ : IntervalPair (2 * m)}
    (h : Disjoint t₁.toFinset t₂.toFinset) :
    Disjoint (allowedVars m t₁) (allowedVars m t₂) := by
  classical
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  simp only [allowedVars, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and] at hv1 hv2
  cases v with
  | inl x =>
    rcases hv1 with ⟨x₁, hx₁, hEq1⟩ | ⟨_, _, hEq1⟩
    · rcases hv2 with ⟨x₂, hx₂, hEq2⟩ | ⟨_, _, hEq2⟩
      · exact Finset.disjoint_left.mp h (Sum.inl.inj hEq1 ▸ hx₁) (Sum.inl.inj hEq2 ▸ hx₂)
      · exact Sum.inr_ne_inl hEq2
    · exact Sum.inr_ne_inl hEq1
  | inr a =>
    rcases hv1 with ⟨_, _, hEq1⟩ | ⟨a₁, ⟨h4₁, hsub₁, _⟩, hEq1⟩
    · exact Sum.inl_ne_inr hEq1
    · rcases hv2 with ⟨_, _, hEq2⟩ | ⟨a₂, ⟨_, hsub₂, _⟩, hEq2⟩
      · exact Sum.inl_ne_inr hEq2
      · have ha₁ : a₁ = a := Sum.inr.inj hEq1
        have ha₂ : a₂ = a := Sum.inr.inj hEq2
        have h4a : 4 ≤ a.1.length := ha₁ ▸ h4₁
        have hsub1 : a.1.toFinset ⊆ t₁.toFinset := ha₁ ▸ hsub₁
        have hsub2 : a.1.toFinset ⊆ t₂.toFinset := ha₂ ▸ hsub₂
        have hpos : 0 < a.1.toFinset.card := by
          rw [← IntervalPair.length_eq_card]; omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        exact Finset.disjoint_left.mp h (hsub1 hx) (hsub2 hx)

/-- Monotonicity of `allowedVars` when `u.toFinset ⊆ t.toFinset` and `u.scaledL ≤ t.scaledL`. -/
theorem allowedVars_subset {m : ℕ} {u t : IntervalPair (2 * m)}
    (hsub : u.toFinset ⊆ t.toFinset) (hL : u.scaledL ≤ t.scaledL) :
    allowedVars m u ⊆ allowedVars m t := by
  classical
  intro v hv
  simp only [allowedVars, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and] at hv ⊢
  rcases hv with ⟨x, hx, rfl⟩ | ⟨a, ⟨h4, ha_sub, ha_L⟩, rfl⟩
  · exact Or.inl ⟨x, hsub hx, rfl⟩
  · exact Or.inr ⟨a, ⟨h4, ha_sub.trans hsub, ha_L.trans hL⟩, rfl⟩

/-- If `4 ≤ t.length`, then `.inr (t, q) ∈ allowedVars m t`. -/
theorem mem_allowedVars_self {m : ℕ} {t : IntervalPair (2 * m)} (h4 : 4 ≤ t.length)
    (q : IntervalPair (2 * m) × IntervalPair (2 * m) × IntervalPair (2 * m)) :
    Sum.inr (t, q) ∈ allowedVars m t := by
  classical
  simp only [allowedVars, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact Or.inr ⟨(t, q), ⟨h4, Finset.Subset.rfl, le_rfl⟩, rfl⟩

/-- If `u.scaledL < t.scaledL`, then `.inr (t, q) ∉ allowedVars m u`. -/
theorem notMem_allowedVars_of_scaledL_lt {m : ℕ} {u t : IntervalPair (2 * m)}
    (hlt : u.scaledL < t.scaledL)
    (q : IntervalPair (2 * m) × IntervalPair (2 * m) × IntervalPair (2 * m)) :
    Sum.inr (t, q) ∉ allowedVars m u := by
  classical
  simp only [allowedVars, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  rintro (⟨_, _, h⟩ | ⟨a, ⟨_, _, haL⟩, h⟩)
  · exact Sum.inl_ne_inr h
  · have ha : a = (t, q) := Sum.inr.inj h
    subst ha
    dsimp only at haL
    omega

/-- Membership of an `X`-variable in `allowedVars m t`. -/
@[simp] theorem mem_allowedVars_inl {m : ℕ} {t : IntervalPair (2 * m)} {x : Fin (2 * m)} :
    Sum.inl x ∈ allowedVars m t ↔ x ∈ t.toFinset := by
  classical
  simp [allowedVars]

/-- Key strict-decrease properties for `q ∈ t.validTriples` when `4 ≤ t.length`. -/
theorem validTriples_scaledL_lt {m : ℕ} {t : IntervalPair (2 * m)} (h4 : 4 ≤ t.length)
    {q : IntervalPair (2 * m) × IntervalPair (2 * m) × IntervalPair (2 * m)}
    (hq : q ∈ t.validTriples) :
    q.1.scaledL < t.scaledL ∧ q.2.1.scaledL < t.scaledL ∧ q.2.2.scaledL < t.scaledL := by
  have h34 := IntervalPair.validTriples_scaledL_le_three_quarters hq
  have htpos : 0 < t.scaledL := by
    have := IntervalPair.three_mul_length_le_scaledL t; omega
  omega

/-- Subsets of `t.toFinset` for any `q ∈ t.validTriples`. -/
theorem validTriples_toFinset_subset {m : ℕ} {t : IntervalPair (2 * m)}
    {q : IntervalPair (2 * m) × IntervalPair (2 * m) × IntervalPair (2 * m)}
    (hq : q ∈ t.validTriples) :
    q.1.toFinset ⊆ t.toFinset ∧ q.2.1.toFinset ⊆ t.toFinset ∧ q.2.2.toFinset ⊆ t.toFinset := by
  have hun := (IntervalPair.validTriples_isPartition3 hq).2.2.2
  refine ⟨?_, ?_, ?_⟩
  · rw [← hun]; exact Finset.subset_union_left.trans Finset.subset_union_left
  · rw [← hun]; exact Finset.subset_union_right.trans Finset.subset_union_left
  · rw [← hun]; exact Finset.subset_union_right

/-- Pairwise disjointness of `q.1`, `q.2.1`, `q.2.2` for any `q ∈ t.validTriples`. -/
theorem validTriples_disjoint {m : ℕ} {t : IntervalPair (2 * m)}
    {q : IntervalPair (2 * m) × IntervalPair (2 * m) × IntervalPair (2 * m)}
    (hq : q ∈ t.validTriples) :
    Disjoint q.1.toFinset q.2.1.toFinset ∧
    Disjoint q.2.1.toFinset q.2.2.toFinset ∧
    Disjoint q.1.toFinset q.2.2.toFinset := by
  have hp := IntervalPair.validTriples_isPartition3 hq
  exact ⟨hp.1, hp.2.1, hp.2.2.1⟩

/-- Fuel-indexed recursive definition of `f_t` avoiding well-founded fixpoint overhead. -/
private noncomputable def razPolyPairFuel (m : ℕ) (R : Type*) [CommSemiring R] :
    ℕ → IntervalPair (2 * m) → MvPolynomial (Fin (2 * m) ⊕ AuxVar m) R
  | 0, t => if t.length = 0 then 1 else 0
  | S + 1, t =>
      if Even t.length then
        if t.length = 0 then 1
        else if t.length = 2 then 1 + ∏ i ∈ t.toFinset, MvPolynomial.X (.inl i)
        else
          ∑ q ∈ t.validTriples,
            MvPolynomial.X (.inr (t, q)) *
              razPolyPairFuel m R S q.1 * razPolyPairFuel m R S q.2.1 * razPolyPairFuel m R S q.2.2
      else 0

/-- `razPolyPairFuel m R S t` stabilizes once `t.scaledL ≤ S`. -/
private theorem razPolyPairFuel_eq {m : ℕ} {R : Type*} [CommSemiring R] :
    ∀ S₁ S₂ : ℕ, ∀ t : IntervalPair (2 * m), t.scaledL ≤ S₁ → t.scaledL ≤ S₂ →
      razPolyPairFuel m R S₁ t = razPolyPairFuel m R S₂ t := by
  intro S₁
  induction S₁ with
  | zero =>
    intro S₂ t h1 h2
    have hlen0 : t.length = 0 := by
      have := IntervalPair.three_mul_length_le_scaledL t; omega
    cases S₂ with
    | zero => rfl
    | succ S₂ => simp [razPolyPairFuel, hlen0]
  | succ S₁ ih =>
    intro S₂ t h1 h2
    cases S₂ with
    | zero =>
      have hlen0 : t.length = 0 := by
        have := IntervalPair.three_mul_length_le_scaledL t; omega
      simp [razPolyPairFuel, hlen0]
    | succ S₂ =>
      simp only [razPolyPairFuel]
      by_cases he : Even t.length
      · simp only [he, ↓reduceIte]
        by_cases h0 : t.length = 0
        · simp [h0]
        · simp only [h0, ↓reduceIte]
          by_cases h2' : t.length = 2
          · simp [h2']
          · simp only [h2', ↓reduceIte]
            have h4 : 4 ≤ t.length := by obtain ⟨k, hk⟩ := he; omega
            refine Finset.sum_congr rfl fun q hq => ?_
            have hlt := validTriples_scaledL_lt h4 hq
            rw [ih S₂ q.1 (by omega) (by omega),
              ih S₂ q.2.1 (by omega) (by omega),
              ih S₂ q.2.2 (by omega) (by omega)]
      · simp [he]

/-- The recursively defined polynomial `f_t` over `Fin (2 * m) ⊕ AuxVar m` (Section 5.1):
* `f_t = 0` when `l(t)` is odd;
* `f_t = 1` when `l(t) = 0`;
* `f_t = 1 + ∏_{i ∈ t} x_i` when `l(t) = 2`;
* `f_t = ∑_{q ∈ 𝒫(t)} y_{t, q} · f_{q.1} · f_{q.2.1} · f_{q.2.2}` when `l(t) ≥ 4` is even. -/
noncomputable def razPolyPair (m : ℕ) (R : Type*) [CommSemiring R] (t : IntervalPair (2 * m)) :
    MvPolynomial (Fin (2 * m) ⊕ AuxVar m) R :=
  razPolyPairFuel m R t.scaledL t

/-- Unfolding `razPolyPair` when `t.length` is odd. -/
theorem razPolyPair_of_not_even {m : ℕ} {R : Type*} [CommSemiring R]
    {t : IntervalPair (2 * m)} (h : ¬ Even t.length) :
    razPolyPair m R t = 0 := by
  have hpos : 0 < t.scaledL := by
    have h0 : t.length ≠ 0 := fun h0 => h (h0 ▸ Even.zero)
    have := IntervalPair.three_mul_length_le_scaledL t; omega
  obtain ⟨S, hS⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t.scaledL ≠ 0)
  rw [razPolyPair, hS, razPolyPairFuel]
  simp [h]

/-- Unfolding `razPolyPair` when `t.length = 0`. -/
theorem razPolyPair_of_length_zero {m : ℕ} {R : Type*} [CommSemiring R]
    {t : IntervalPair (2 * m)} (h : t.length = 0) :
    razPolyPair m R t = 1 := by
  have hS : t.scaledL = 0 := by
    have := IntervalPair.scaledL_le t; omega
  rw [razPolyPair, hS, razPolyPairFuel]
  simp [h]

/-- Unfolding `razPolyPair` when `t.length = 2`. -/
theorem razPolyPair_of_length_two {m : ℕ} {R : Type*} [CommSemiring R]
    {t : IntervalPair (2 * m)} (h : t.length = 2) :
    razPolyPair m R t = 1 + ∏ i ∈ t.toFinset, MvPolynomial.X (.inl i) := by
  have hpos : 0 < t.scaledL := by
    have := IntervalPair.three_mul_length_le_scaledL t; omega
  obtain ⟨S, hS⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t.scaledL ≠ 0)
  rw [razPolyPair, hS, razPolyPairFuel]
  simp [h]

/-- Unfolding `razPolyPair` when `t.length ≥ 4` is even. -/
theorem razPolyPair_of_four_le {m : ℕ} {R : Type*} [CommSemiring R]
    {t : IntervalPair (2 * m)} (he : Even t.length) (h4 : 4 ≤ t.length) :
    razPolyPair m R t =
      ∑ q ∈ t.validTriples,
        MvPolynomial.X (.inr (t, q)) *
          razPolyPair m R q.1 * razPolyPair m R q.2.1 * razPolyPair m R q.2.2 := by
  have hpos : 0 < t.scaledL := by
    have := IntervalPair.three_mul_length_le_scaledL t; omega
  obtain ⟨S, hS⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t.scaledL ≠ 0)
  rw [razPolyPair, hS, razPolyPairFuel]
  have h0 : t.length ≠ 0 := by omega
  have h2 : t.length ≠ 2 := by omega
  simp only [he, ↓reduceIte, h0, h2]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hlt := validTriples_scaledL_lt h4 hq
  rw [razPolyPair, razPolyPair, razPolyPair,
    razPolyPairFuel_eq S q.1.scaledL q.1 (by omega) le_rfl,
    razPolyPairFuel_eq S q.2.1.scaledL q.2.1 (by omega) le_rfl,
    razPolyPairFuel_eq S q.2.2.scaledL q.2.2 (by omega) le_rfl]

/-- The main polynomial `f = f_{([2m], ∅)}` over `Fin (2 * m) ⊕ AuxVar m` (Section 5.1). -/
@[expose] noncomputable def razPoly (m : ℕ) (R : Type*) [CommSemiring R] :
    MvPolynomial (Fin (2 * m) ⊕ AuxVar m) R :=
  razPolyPair m R (IntervalPair.full (2 * m))

/-- `razPoly m R` equals `razPolyPair m R (IntervalPair.full (2 * m))`. -/
theorem razPoly_eq_full (m : ℕ) (R : Type*) [CommSemiring R] :
    razPoly m R = razPolyPair m R (IntervalPair.full (2 * m)) := by rfl

/-- The main polynomial `f` indexed over `Fin (numVars m)`. -/
@[expose] noncomputable def razPolyFin (m : ℕ) (R : Type*) [CommSemiring R] :
    MvPolynomial (Fin (numVars m)) R :=
  MvPolynomial.rename (totalVarEquiv m) (razPoly m R)

/-- `razPolyFin m R` is the `totalVarEquiv m`-renaming of `razPoly m R`. -/
theorem razPolyFin_eq_rename (m : ℕ) (R : Type*) [CommSemiring R] :
    razPolyFin m R = MvPolynomial.rename (totalVarEquiv m) (razPoly m R) := by rfl

/-- Helper: variables of a finite product lie in the union of the factors' variables. -/
private theorem vars_prod_subset {ι σ R : Type*} [CommSemiring R] [DecidableEq σ]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).vars ⊆ s.biUnion fun i => (f i).vars := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.biUnion_insert]
    exact (vars_mul _ _).trans (Finset.union_subset_union_right ih)

/-- Every variable occurring in `razPolyPair m R t` lies in `allowedVars m t`. -/
theorem vars_razPolyPair_subset {m : ℕ} {R : Type*} [CommSemiring R]
    (t : IntervalPair (2 * m)) :
    (razPolyPair m R t).vars ⊆ allowedVars m t := by
  classical
  have hmain : ∀ S : ℕ, ∀ t : IntervalPair (2 * m), t.scaledL = S →
      (razPolyPair m R t).vars ⊆ allowedVars m t := by
    intro S
    induction S using Nat.strong_induction_on with
    | _ S ih =>
      intro t hS
      by_cases he : Even t.length
      · by_cases h0 : t.length = 0
        · rw [razPolyPair_of_length_zero h0]; simp
        · by_cases h2 : t.length = 2
          · rw [razPolyPair_of_length_two h2]
            refine (vars_add_subset _ _).trans (Finset.union_subset (by simp) ?_)
            refine (vars_prod_subset _ _).trans ?_
            intro v hv
            obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hv
            have hEq : v = Sum.inl i := Finset.mem_singleton.mp (vars_X_subset _ hvi)
            subst hEq
            simp only [allowedVars, Finset.mem_union, Finset.mem_image]
            exact Or.inl ⟨i, hi, rfl⟩
          · have h4 : 4 ≤ t.length := by obtain ⟨k, hk⟩ := he; omega
            rw [razPolyPair_of_four_le he h4]
            refine (vars_sum_subset _ _).trans ?_
            intro v hv
            obtain ⟨q, hq, hvq⟩ := Finset.mem_biUnion.mp hv
            have hlt := validTriples_scaledL_lt h4 hq
            have hsub := validTriples_toFinset_subset hq
            have h1 := (ih q.1.scaledL (hS ▸ hlt.1) q.1 rfl).trans
              (allowedVars_subset hsub.1 (le_of_lt hlt.1))
            have h2' := (ih q.2.1.scaledL (hS ▸ hlt.2.1) q.2.1 rfl).trans
              (allowedVars_subset hsub.2.1 (le_of_lt hlt.2.1))
            have h3 := (ih q.2.2.scaledL (hS ▸ hlt.2.2) q.2.2 rfl).trans
              (allowedVars_subset hsub.2.2 (le_of_lt hlt.2.2))
            have hy : (MvPolynomial.X (R := R) (Sum.inr (t, q) : Fin (2 * m) ⊕ AuxVar m)).vars ⊆
                allowedVars m t := by
              intro w hw
              rw [Finset.mem_singleton.mp (vars_X_subset _ hw)]
              exact mem_allowedVars_self h4 q
            exact ((vars_mul _ _).trans (Finset.union_subset
              ((vars_mul _ _).trans (Finset.union_subset
                ((vars_mul _ _).trans (Finset.union_subset hy h1)) h2')) h3)) hvq
      · rw [razPolyPair_of_not_even he]; simp
  exact hmain t.scaledL t rfl

/-- Helper: a finite product of distinct `X (.inl i)` is multilinear. -/
private theorem isMultilinearPoly_prod_X_inl {α β R : Type*} [CommSemiring R]
    (s : Finset α) :
    IsMultilinearPoly (∏ i ∈ s, (MvPolynomial.X (.inl i) : MvPolynomial (α ⊕ β) R)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    refine (isMultilinearPoly_X (R := R) (Sum.inl a : α ⊕ β)).mul_of_disjoint_vars ih ?_
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hEq : v = Sum.inl a := Finset.mem_singleton.mp (vars_X_subset _ hv1)
    subst hEq
    obtain ⟨b, hb, hvb⟩ := Finset.mem_biUnion.mp (vars_prod_subset _ _ hv2)
    have hba : a = b := Sum.inl.inj (Finset.mem_singleton.mp (vars_X_subset _ hvb))
    exact ha (hba ▸ hb)

/-- Every polynomial `razPolyPair m R t` is multilinear. -/
theorem isMultilinearPoly_razPolyPair {m : ℕ} {R : Type*} [CommSemiring R]
    (t : IntervalPair (2 * m)) :
    IsMultilinearPoly (razPolyPair m R t) := by
  classical
  have hmain : ∀ S : ℕ, ∀ t : IntervalPair (2 * m), t.scaledL = S →
      IsMultilinearPoly (razPolyPair m R t) := by
    intro S
    induction S using Nat.strong_induction_on with
    | _ S ih =>
      intro t hS
      by_cases he : Even t.length
      · by_cases h0 : t.length = 0
        · rw [razPolyPair_of_length_zero h0]; exact isMultilinearPoly_one
        · by_cases h2 : t.length = 2
          · rw [razPolyPair_of_length_two h2]
            exact isMultilinearPoly_one.add (isMultilinearPoly_prod_X_inl t.toFinset)
          · have h4 : 4 ≤ t.length := by obtain ⟨k, hk⟩ := he; omega
            rw [razPolyPair_of_four_le he h4]
            refine IsMultilinearPoly.sum t.validTriples fun q hq => ?_
            have hlt := validTriples_scaledL_lt h4 hq
            have hdisj := validTriples_disjoint hq
            have hml1 := ih q.1.scaledL (hS ▸ hlt.1) q.1 rfl
            have hml2 := ih q.2.1.scaledL (hS ▸ hlt.2.1) q.2.1 rfl
            have hml3 := ih q.2.2.scaledL (hS ▸ hlt.2.2) q.2.2 rfl
            have hv1 := vars_razPolyPair_subset (R := R) q.1
            have hv2 := vars_razPolyPair_subset (R := R) q.2.1
            have hv3 := vars_razPolyPair_subset (R := R) q.2.2
            have hdy1 : Disjoint (MvPolynomial.X (R := R) (Sum.inr (t, q))).vars
                (razPolyPair m R q.1).vars := by
              rw [Finset.disjoint_left]
              intro v hvx hvq1
              rw [Finset.mem_singleton.mp (vars_X_subset _ hvx)] at hvq1
              exact notMem_allowedVars_of_scaledL_lt hlt.1 q (hv1 hvq1)
            have hml_y1 : IsMultilinearPoly
                (MvPolynomial.X (Sum.inr (t, q)) * razPolyPair m R q.1) :=
              (isMultilinearPoly_X _).mul_of_disjoint_vars hml1 hdy1
            have hd_y1_2 : Disjoint
                (MvPolynomial.X (R := R) (Sum.inr (t, q)) * razPolyPair m R q.1).vars
                (razPolyPair m R q.2.1).vars := by
              refine Disjoint.mono_left (vars_mul _ _) (Finset.disjoint_union_left.mpr ⟨?_, ?_⟩)
              · rw [Finset.disjoint_left]
                intro v hvx hvq2
                rw [Finset.mem_singleton.mp (vars_X_subset _ hvx)] at hvq2
                exact notMem_allowedVars_of_scaledL_lt hlt.2.1 q (hv2 hvq2)
              · exact (disjoint_allowedVars hdisj.1).mono hv1 hv2
            have hml_y12 : IsMultilinearPoly
                (MvPolynomial.X (Sum.inr (t, q)) * razPolyPair m R q.1 * razPolyPair m R q.2.1) :=
              hml_y1.mul_of_disjoint_vars hml2 hd_y1_2
            have hd_y12_3 : Disjoint
                (MvPolynomial.X (R := R) (Sum.inr (t, q)) * razPolyPair m R q.1 *
                  razPolyPair m R q.2.1).vars
                (razPolyPair m R q.2.2).vars := by
              refine Disjoint.mono_left ((vars_mul _ _).trans
                (Finset.union_subset_union_left (vars_mul _ _))) ?_
              rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
              refine ⟨⟨?_, (disjoint_allowedVars hdisj.2.2).mono hv1 hv3⟩,
                (disjoint_allowedVars hdisj.2.1).mono hv2 hv3⟩
              rw [Finset.disjoint_left]
              intro v hvx hvq3
              rw [Finset.mem_singleton.mp (vars_X_subset _ hvx)] at hvq3
              exact notMem_allowedVars_of_scaledL_lt hlt.2.2 q (hv3 hvq3)
            exact hml_y12.mul_of_disjoint_vars hml3 hd_y12_3
      · rw [razPolyPair_of_not_even he]; exact isMultilinearPoly_zero
  exact hmain t.scaledL t rfl

/-- `razPoly m R` is multilinear. -/
theorem isMultilinearPoly_razPoly {m : ℕ} {R : Type*} [CommSemiring R] :
    IsMultilinearPoly (razPoly m R) :=
  isMultilinearPoly_razPolyPair _

/-- `razPolyFin m R` is multilinear. -/
theorem isMultilinearPoly_razPolyFin {m : ℕ} {R : Type*} [CommSemiring R] :
    IsMultilinearPoly (razPolyFin m R) :=
  isMultilinearPoly_razPoly.rename_of_injective (totalVarEquiv m).injective

/-- Ring-homomorphism naturality: `MvPolynomial.map φ (razPolyPair m R t) = razPolyPair m S t`. -/
theorem razPolyPair_map {m : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (t : IntervalPair (2 * m)) :
    MvPolynomial.map φ (razPolyPair m R t) = razPolyPair m S t := by
  classical
  have hmain : ∀ N : ℕ, ∀ t : IntervalPair (2 * m), t.scaledL = N →
      MvPolynomial.map φ (razPolyPair m R t) = razPolyPair m S t := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro t hN
      by_cases he : Even t.length
      · by_cases h0 : t.length = 0
        · rw [razPolyPair_of_length_zero h0, razPolyPair_of_length_zero h0, map_one]
        · by_cases h2 : t.length = 2
          · rw [razPolyPair_of_length_two h2, razPolyPair_of_length_two h2, map_add, map_one,
              map_prod]
            congr 1
            exact Finset.prod_congr rfl fun i _ =>
              MvPolynomial.map_X φ (Sum.inl i : Fin (2 * m) ⊕ AuxVar m)
          · have h4 : 4 ≤ t.length := by obtain ⟨k, hk⟩ := he; omega
            rw [razPolyPair_of_four_le he h4, razPolyPair_of_four_le he h4, map_sum]
            refine Finset.sum_congr rfl fun q hq => ?_
            have hlt := validTriples_scaledL_lt h4 hq
            rw [map_mul, map_mul, map_mul, MvPolynomial.map_X,
              ih q.1.scaledL (hN ▸ hlt.1) q.1 rfl,
              ih q.2.1.scaledL (hN ▸ hlt.2.1) q.2.1 rfl,
              ih q.2.2.scaledL (hN ▸ hlt.2.2) q.2.2 rfl]
      · rw [razPolyPair_of_not_even he, razPolyPair_of_not_even he, map_zero]
  exact hmain t.scaledL t rfl

/-- Product of two `ℕ`-polynomials with disjoint variable sets and `{0, 1}` coefficients still has
`{0, 1}` coefficients. -/
private theorem coeff_mul_le_one_of_disjoint_vars {σ : Type*}
    {p q : MvPolynomial σ ℕ} (hdisj : Disjoint p.vars q.vars)
    (hp : ∀ d, p.coeff d ≤ 1) (hq : ∀ d, q.coeff d ≤ 1) (d : σ →₀ ℕ) :
    (p * q).coeff d ≤ 1 := by
  classical
  rw [MvPolynomial.coeff_mul]
  by_cases hex : ∃ a ∈ Finset.antidiagonal d, p.coeff a.1 * q.coeff a.2 ≠ 0
  · obtain ⟨a, ha, hane⟩ := hex
    have hp1 : p.coeff a.1 ≠ 0 := left_ne_zero_of_mul hane
    have hq1 : q.coeff a.2 ≠ 0 := right_ne_zero_of_mul hane
    have hsupp_a1 : a.1 ∈ p.support := mem_support_iff.mpr hp1
    have hsupp_a2 : a.2 ∈ q.support := mem_support_iff.mpr hq1
    rw [Finset.sum_eq_single a]
    · exact Nat.mul_le_mul (hp a.1) (hq a.2)
    · intro b hb hba
      by_contra hbne
      apply hba
      have hsupp_b1 : b.1 ∈ p.support := mem_support_iff.mpr (left_ne_zero_of_mul hbne)
      have hsupp_b2 : b.2 ∈ q.support := mem_support_iff.mpr (right_ne_zero_of_mul hbne)
      have ha_eq : a.1 + a.2 = d := Finset.mem_antidiagonal.mp ha
      have hb_eq : b.1 + b.2 = d := Finset.mem_antidiagonal.mp hb
      have hzero_p : ∀ c ∈ p.support, ∀ v, v ∉ p.vars → c v = 0 := fun c hc v hv => by
        by_contra hv0; exact hv (mem_vars_of_mem_support_of_ne_zero hc hv0)
      have hzero_q : ∀ c ∈ q.support, ∀ v, v ∉ q.vars → c v = 0 := fun c hc v hv => by
        by_contra hv0; exact hv (mem_vars_of_mem_support_of_ne_zero hc hv0)
      ext1
      · ext v
        have hv : b.1 v + b.2 v = a.1 v + a.2 v := by
          have h1 := congrArg (fun f : σ →₀ ℕ => f v) hb_eq
          have h2 := congrArg (fun f : σ →₀ ℕ => f v) ha_eq
          simpa [Finsupp.add_apply] using h1.trans h2.symm
        by_cases hvp : v ∈ p.vars
        · have hvq : v ∉ q.vars := Finset.disjoint_left.mp hdisj hvp
          rw [hzero_q b.2 hsupp_b2 v hvq, hzero_q a.2 hsupp_a2 v hvq, add_zero, add_zero] at hv
          exact hv
        · rw [hzero_p b.1 hsupp_b1 v hvp, hzero_p a.1 hsupp_a1 v hvp]
      · ext v
        have hv : b.1 v + b.2 v = a.1 v + a.2 v := by
          have h1 := congrArg (fun f : σ →₀ ℕ => f v) hb_eq
          have h2 := congrArg (fun f : σ →₀ ℕ => f v) ha_eq
          simpa [Finsupp.add_apply] using h1.trans h2.symm
        by_cases hvq : v ∈ q.vars
        · have hvp : v ∉ p.vars := Finset.disjoint_right.mp hdisj hvq
          rw [hzero_p b.1 hsupp_b1 v hvp, hzero_p a.1 hsupp_a1 v hvp, zero_add, zero_add] at hv
          exact hv
        · rw [hzero_q b.2 hsupp_b2 v hvq, hzero_q a.2 hsupp_a2 v hvq]
    · intro hnot; exact absurd ha hnot
  · push Not at hex
    rw [Finset.sum_eq_zero hex]
    exact Nat.zero_le 1

/-- Every coefficient of `razPolyPair m ℕ t` is `≤ 1`. -/
theorem coeff_razPolyPair_nat_le_one {m : ℕ} (t : IntervalPair (2 * m))
    (d : (Fin (2 * m) ⊕ AuxVar m) →₀ ℕ) :
    (razPolyPair m ℕ t).coeff d ≤ 1 := by
  classical
  have hmain : ∀ S : ℕ, ∀ t : IntervalPair (2 * m), t.scaledL = S →
      ∀ d, (razPolyPair m ℕ t).coeff d ≤ 1 := by
    intro S
    induction S using Nat.strong_induction_on with
    | _ S ih =>
      intro t hS d
      by_cases he : Even t.length
      · by_cases h0 : t.length = 0
        · rw [razPolyPair_of_length_zero h0, MvPolynomial.coeff_one]
          split_ifs <;> omega
        · by_cases h2 : t.length = 2
          · rw [razPolyPair_of_length_two h2]
            have hadd_c : (1 + ∏ i ∈ t.toFinset, (MvPolynomial.X (.inl i) :
                MvPolynomial (Fin (2 * m) ⊕ AuxVar m) ℕ)).coeff d =
                (1 : MvPolynomial (Fin (2 * m) ⊕ AuxVar m) ℕ).coeff d +
                (∏ i ∈ t.toFinset, (MvPolynomial.X (.inl i) :
                  MvPolynomial (Fin (2 * m) ⊕ AuxVar m) ℕ)).coeff d := by
              simp [AddMonoidAlgebra.coeff_add]
            rw [hadd_c, MvPolynomial.coeff_one]
            have hprod_eq : ∏ i ∈ t.toFinset, (MvPolynomial.X (.inl i) :
                MvPolynomial (Fin (2 * m) ⊕ AuxVar m) ℕ) =
                MvPolynomial.monomial (∑ i ∈ t.toFinset, Finsupp.single (.inl i) 1) 1 := by
              have hgen : ∀ s : Finset (Fin (2 * m)),
                  ∏ i ∈ s, (MvPolynomial.X (.inl i) :
                    MvPolynomial (Fin (2 * m) ⊕ AuxVar m) ℕ) =
                  MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (.inl i) 1) 1 := by
                intro s
                induction s using Finset.induction_on with
                | empty => simp
                | insert a s ha ihs =>
                  rw [Finset.prod_insert ha, Finset.sum_insert ha, ihs,
                    MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
              exact hgen t.toFinset
            rw [hprod_eq, MvPolynomial.coeff_monomial]
            have hne0 : (∑ i ∈ t.toFinset,
                Finsupp.single (Sum.inl i : Fin (2 * m) ⊕ AuxVar m) 1) ≠ 0 := by
              have hcard : 0 < t.toFinset.card := by
                rw [← IntervalPair.length_eq_card]; omega
              obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hcard
              intro hzero
              have hval := congrArg (fun f : (Fin (2 * m) ⊕ AuxVar m) →₀ ℕ => f (.inl i₀)) hzero
              have hsum_pos : 0 < (∑ i ∈ t.toFinset,
                  Finsupp.single (Sum.inl i : Fin (2 * m) ⊕ AuxVar m) 1) (.inl i₀) := by
                have hsplit := Finset.add_sum_erase t.toFinset
                  (fun i => Finsupp.single (Sum.inl i : Fin (2 * m) ⊕ AuxVar m) 1) hi₀
                rw [← hsplit, Finsupp.add_apply, Finsupp.single_eq_same]
                omega
              simp only [Finsupp.coe_zero, Pi.zero_apply] at hval
              omega
            split_ifs with h1 h2'
            · exact absurd (h2'.trans h1.symm) hne0
            · omega
            · omega
            · omega
          · have h4 : 4 ≤ t.length := by obtain ⟨k, hk⟩ := he; omega
            rw [razPolyPair_of_four_le he h4, MvPolynomial.coeff_sum]
            let term := fun q => MvPolynomial.X (R := ℕ) (Sum.inr (t, q)) *
              razPolyPair m ℕ q.1 * razPolyPair m ℕ q.2.1 * razPolyPair m ℕ q.2.2
            have hterm_le : ∀ q ∈ t.validTriples, ∀ d', (term q).coeff d' ≤ 1 := by
              intro q hq d'
              have hlt := validTriples_scaledL_lt h4 hq
              have hdisj := validTriples_disjoint hq
              have hv1 := vars_razPolyPair_subset (R := ℕ) q.1
              have hv2 := vars_razPolyPair_subset (R := ℕ) q.2.1
              have hv3 := vars_razPolyPair_subset (R := ℕ) q.2.2
              have hX : ∀ c : (Fin (2 * m) ⊕ AuxVar m) →₀ ℕ,
                  (MvPolynomial.X (R :=
                    ℕ) (Sum.inr (t, q) : Fin (2 * m) ⊕ AuxVar m)).coeff c ≤ 1 := by
                intro c; rw [MvPolynomial.coeff_X]; split_ifs <;> omega
              have hdy1 : Disjoint (MvPolynomial.X (R := ℕ) (Sum.inr (t, q))).vars
                  (razPolyPair m ℕ q.1).vars := by
                rw [Finset.disjoint_left]
                intro v hvx hvq1
                rw [Finset.mem_singleton.mp (vars_X_subset _ hvx)] at hvq1
                exact notMem_allowedVars_of_scaledL_lt hlt.1 q (hv1 hvq1)
              have h_y1 := coeff_mul_le_one_of_disjoint_vars hdy1 hX
                (ih q.1.scaledL (hS ▸ hlt.1) q.1 rfl)
              have hd_y1_2 : Disjoint
                  (MvPolynomial.X (R := ℕ) (Sum.inr (t, q)) * razPolyPair m ℕ q.1).vars
                  (razPolyPair m ℕ q.2.1).vars := by
                refine Disjoint.mono_left (vars_mul _ _) (Finset.disjoint_union_left.mpr ⟨?_, ?_⟩)
                · rw [Finset.disjoint_left]
                  intro v hvx hvq2
                  rw [Finset.mem_singleton.mp (vars_X_subset _ hvx)] at hvq2
                  exact notMem_allowedVars_of_scaledL_lt hlt.2.1 q (hv2 hvq2)
                · exact (disjoint_allowedVars hdisj.1).mono hv1 hv2
              have h_y12 := coeff_mul_le_one_of_disjoint_vars hd_y1_2 h_y1
                (ih q.2.1.scaledL (hS ▸ hlt.2.1) q.2.1 rfl)
              have hd_y12_3 : Disjoint
                  (MvPolynomial.X (R := ℕ) (Sum.inr (t, q)) * razPolyPair m ℕ q.1 *
                    razPolyPair m ℕ q.2.1).vars
                  (razPolyPair m ℕ q.2.2).vars := by
                refine Disjoint.mono_left ((vars_mul _ _).trans
                  (Finset.union_subset_union_left (vars_mul _ _))) ?_
                rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
                refine ⟨⟨?_, (disjoint_allowedVars hdisj.2.2).mono hv1 hv3⟩,
                  (disjoint_allowedVars hdisj.2.1).mono hv2 hv3⟩
                rw [Finset.disjoint_left]
                intro v hvx hvq3
                rw [Finset.mem_singleton.mp (vars_X_subset _ hvx)] at hvq3
                exact notMem_allowedVars_of_scaledL_lt hlt.2.2 q (hv3 hvq3)
              exact coeff_mul_le_one_of_disjoint_vars hd_y12_3 h_y12
                (ih q.2.2.scaledL (hS ▸ hlt.2.2) q.2.2 rfl) d'
            have hterm_nz : ∀ q ∈ t.validTriples, (term q).coeff d ≠ 0 →
                d (Sum.inr (t, q)) ≠ 0 ∧
                  ∀ q' ∈ t.validTriples, q' ≠ q → d (Sum.inr (t, q')) = 0 := by
              intro q hq hnz
              have hlt := validTriples_scaledL_lt h4 hq
              have hv1 := vars_razPolyPair_subset (R := ℕ) q.1
              have hv2 := vars_razPolyPair_subset (R := ℕ) q.2.1
              have hv3 := vars_razPolyPair_subset (R := ℕ) q.2.2
              have hsupp : d ∈ (term q).support := mem_support_iff.mpr hnz
              constructor
              · intro hdz
                have hfac : term q = MvPolynomial.X (Sum.inr (t, q)) *
                    (razPolyPair m ℕ q.1 * razPolyPair m ℕ q.2.1 * razPolyPair m ℕ q.2.2) := by
                  simp [term, mul_assoc]
                rw [hfac, MvPolynomial.coeff_X_mul'] at hnz
                simp [Finsupp.mem_support_iff, hdz] at hnz
              · intro q' _ hne
                by_contra hdz
                have hmem_v : Sum.inr (t, q') ∈ (term q).vars :=
                  mem_vars_of_mem_support_of_ne_zero hsupp hdz
                have hsub_v : (term q).vars ⊆
                    {Sum.inr (t, q)} ∪ allowedVars m q.1 ∪ allowedVars m q.2.1 ∪
                      allowedVars m q.2.2 := by
                  refine (vars_mul _ _).trans (Finset.union_subset_union ?_ hv3)
                  refine (vars_mul _ _).trans (Finset.union_subset_union ?_ hv2)
                  refine (vars_mul _ _).trans (Finset.union_subset_union (vars_X_subset _) hv1)
                have hv' := hsub_v hmem_v
                simp only [Finset.mem_union, Finset.mem_singleton, Sum.inr.injEq,
                  Prod.mk.injEq, true_and] at hv'
                rcases hv' with ((hEq | h1) | h2') | h3
                · exact hne hEq
                · exact notMem_allowedVars_of_scaledL_lt hlt.1 q' h1
                · exact notMem_allowedVars_of_scaledL_lt hlt.2.1 q' h2'
                · exact notMem_allowedVars_of_scaledL_lt hlt.2.2 q' h3
            by_cases hex : ∃ q ∈ t.validTriples, (term q).coeff d ≠ 0
            · obtain ⟨q₀, hq₀, hq₀_nz⟩ := hex
              rw [Finset.sum_eq_single q₀]
              · exact hterm_le q₀ hq₀ d
              · intro q hq hne
                by_contra hnz
                have h1 := (hterm_nz q hq hnz).1
                have h2' := (hterm_nz q₀ hq₀ hq₀_nz).2 q hq hne
                exact h1 h2'
              · intro hnot; exact absurd hq₀ hnot
            · push Not at hex
              rw [Finset.sum_eq_zero hex]
              exact Nat.zero_le 1
      · rw [razPolyPair_of_not_even he]; simp
  exact hmain t.scaledL t rfl d

/-- Every coefficient of `razPolyPair m R t` over any commutative semiring `R` is `0` or `1`. -/
theorem coeff_razPolyPair_zero_or_one {m : ℕ} {R : Type*} [CommSemiring R]
    (t : IntervalPair (2 * m)) (d : (Fin (2 * m) ⊕ AuxVar m) →₀ ℕ) :
    (razPolyPair m R t).coeff d = 0 ∨ (razPolyPair m R t).coeff d = 1 := by
  have hmap := razPolyPair_map (Nat.castRingHom R) t
  rw [← hmap, MvPolynomial.coeff_map]
  have hle := coeff_razPolyPair_nat_le_one t d
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · left; simp [h0]
  · right; simp [h1]

/-- Every coefficient of `razPolyFin m R` is `0` or `1`. -/
theorem coeff_razPolyFin_zero_or_one {m : ℕ} {R : Type*} [CommSemiring R]
    (d : Fin (numVars m) →₀ ℕ) :
    (razPolyFin m R).coeff d = 0 ∨ (razPolyFin m R).coeff d = 1 := by
  have hcoeff : (razPolyFin m R).coeff d =
      (razPoly m R).coeff (Finsupp.mapDomain (totalVarEquiv m).symm d) := by
    rw [razPolyFin]
    have h1 : d = Finsupp.mapDomain (totalVarEquiv m)
        (Finsupp.mapDomain (totalVarEquiv m).symm d) := by
      rw [← Finsupp.mapDomain_comp, show ((totalVarEquiv m : _ → _) ∘ (totalVarEquiv m).symm) = id
        from funext (totalVarEquiv m).apply_symm_apply, Finsupp.mapDomain_id]
    conv_lhs => rw [h1]
    exact MvPolynomial.coeff_rename_mapDomain (totalVarEquiv m) (totalVarEquiv m).injective _ _
  rw [hcoeff]
  exact coeff_razPolyPair_zero_or_one _ _

end Papers.toc_v002a006
