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
public import TauCeti.Probability.Distributions.Hypergeometric.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Probability.Distributions.HypergeometricAntiConcentration

/-!
# Random Partitions, Anti-Concentration, and Weakness Probability

This module formalizes Section 4 (Proposition 4.1, Claim 4.2, proof of Lemma 3.4) and Section 3.3
(Lemma 3.4) of Ran Raz, *Separation of Multilinear Circuit and Formula Size* (Theory of Computing
2(6):121–135, 2006, `doi:10.4086/toc.2006.v002a006`).

## Main results

* `Papers.toc_v002a006.proposition_4_1`: hypergeometric point-probability anti-concentration
  (`Pr[χ = a] ≤ 40 / N^(1/4)`), recalled from
  `PaperLib.Probability.hypergeometricMeasure_real_singleton_le`.
* `Papers.toc_v002a006.claim_4_2`: every central leaf-to-root path in a syntactic multilinear
  formula using all variables fails to be `n^(1/8)`-unbalanced with probability `≤ n^(-Ω(log n))`.
* `Papers.toc_v002a006.lemma_3_4`: small syntactic multilinear formulas (`|Φ| ≤ n^(10⁻⁶ log n)`)
  become `n^(1/8)`-weak under a random partition with probability `≥ 1 - n^(-Ω(log n))`.
-/

public section

namespace Papers.toc_v002a006

open Cslib.Circuits MvPolynomial

/-! ### Section 4.1: Hypergeometric Anti-Concentration (Proposition 4.1) -/

/-- **Proposition 4.1**: Let `χ ~ ℋ(N, M₁, M₂)` with `1 ≤ N`, `N / 4 ≤ M₂ ≤ 3 * N / 4`, and
`√N ≤ M₁ ≤ N / 2`. Then for any `a : ℕ`, `Pr[χ = a] ≤ 40 / N^(1/4)`. -/
theorem proposition_4_1 {N M₁ M₂ : ℕ}
    (hN : 1 ≤ N) (hM₂_lo : (N : ℝ) / 4 ≤ M₂) (hM₂_hi : (M₂ : ℝ) ≤ 3 * (N : ℝ) / 4)
    (hM₁_lo : Real.sqrt N ≤ M₁) (hM₁_hi : (M₁ : ℝ) ≤ (N : ℝ) / 2) (a : ℕ) :
    (TauCeti.Probability.hypergeometricMeasure N M₁ M₂).real {a} ≤
      40 / (N : ℝ) ^ ((1 : ℝ) / 4) :=
  PaperLib.Probability.hypergeometricMeasure_real_singleton_le
    hN hM₂_lo hM₂_hi hM₁_lo hM₁_hi a

/-! ### Reduction from `VarPartition m` to `m`-element subsets -/

section SubsetReduction

/-- The `m`-element subset of `Fin (2 * m)` mapped to the `Y`-side (`Sum.inl`) by `A`. -/
def leftSet {m : ℕ} (A : VarPartition m) : Finset (Fin (2 * m)) :=
  Finset.univ.filter fun x => (A x).isLeft

/-- `leftSet A` always has cardinality `m`. -/
theorem card_leftSet {m : ℕ} (A : VarPartition m) : (leftSet A).card = m := by
  classical
  have hEq : leftSet A = Finset.univ.image (fun i : Fin m => A.symm (.inl i)) := by
    ext x
    simp only [leftSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      cases hAx : A x with
      | inl i => exact ⟨i, by rw [← hAx, Equiv.symm_apply_apply]⟩
      | inr _ => simp [hAx] at hx
    · rintro ⟨i, rfl⟩
      simp
  rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj (A.symm.injective h)),
    Finset.card_univ, Fintype.card_fin]

/-- Every `m`-element subset `Y ⊆ Fin (2 * m)` has exactly `m! * m!` bijections
`A : VarPartition m` with `leftSet A = Y`. -/
private theorem card_fiber_leftSet {m : ℕ} {Y : Finset (Fin (2 * m))} (hY : Y.card = m) :
    ((Finset.univ : Finset (VarPartition m)).filter fun A => leftSet A = Y).card =
      m.factorial * m.factorial := by
  classical
  have hYc : Yᶜ.card = m := by
    have := Finset.card_add_card_compl Y
    simp only [Fintype.card_fin] at this
    omega
  let e : {A : VarPartition m // leftSet A = Y} ≃
      (Fin m ≃ {x : Fin (2 * m) // x ∈ Y}) × (Fin m ≃ {x : Fin (2 * m) // x ∈ Yᶜ}) :=
    { toFun := fun ⟨A, hA⟩ =>
        ( Equiv.ofBijective (fun i : Fin m => ⟨A.symm (.inl i), by rw [← hA]; simp [leftSet]⟩)
            ⟨fun _ _ h => Sum.inl.inj (A.symm.injective (congrArg Subtype.val h)),
             fun x => by
               have hx : x.1 ∈ leftSet A := hA ▸ x.2
               cases hAx : A x.1 with
               | inl i =>
                 refine ⟨i, Subtype.ext ?_⟩
                 dsimp only
                 rw [← hAx, Equiv.symm_apply_apply]
               | inr _ => simp [leftSet, hAx] at hx⟩,
          Equiv.ofBijective
            (fun j : Fin m => ⟨A.symm (.inr j), by rw [Finset.mem_compl, ← hA]; simp [leftSet]⟩)
            ⟨fun _ _ h => Sum.inr.inj (A.symm.injective (congrArg Subtype.val h)),
             fun x => by
               have hx : x.1 ∉ leftSet A := by rw [hA]; exact Finset.mem_compl.mp x.2
               cases hAx : A x.1 with
               | inr j =>
                 refine ⟨j, Subtype.ext ?_⟩
                 dsimp only
                 rw [← hAx, Equiv.symm_apply_apply]
               | inl _ => simp [leftSet, hAx] at hx⟩ )
      invFun := fun ⟨e₁, e₂⟩ =>
        ⟨ { toFun := fun x =>
              if h : x ∈ Y then .inl (e₁.symm ⟨x, h⟩) else .inr (e₂.symm ⟨x,
                Finset.mem_compl.mpr h⟩)
            invFun := fun y =>
              match y with
              | .inl i => (e₁ i).1
              | .inr j => (e₂ j).1
            left_inv := fun x => by
              by_cases h : x ∈ Y <;> simp [h]
            right_inv := fun y => by
              cases y with
              | inl i =>
                have hm : (e₁ i).1 ∈ Y := (e₁ i).2
                simp [hm]
              | inr j =>
                have hm : (e₂ j).1 ∉ Y := Finset.mem_compl.mp (e₂ j).2
                simp [hm] },
          by
            ext x
            simp only [leftSet, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases h : x ∈ Y <;> simp [h] ⟩
      left_inv := fun ⟨A, hA⟩ => by
        apply Subtype.ext
        apply Equiv.symm_bijective.injective
        ext y
        cases y with
        | inl i => rfl
        | inr j => rfl
      right_inv := fun ⟨e₁, e₂⟩ => by
        ext1
        · ext i; rfl
        · ext j; rfl }
  have h1 : ((Finset.univ : Finset (VarPartition m)).filter fun A => leftSet A = Y).card =
      Fintype.card {A : VarPartition m // leftSet A = Y} := by
    rw [Fintype.card_subtype]
  rw [h1, Fintype.card_congr e, Fintype.card_prod]
  have hc1 : Fintype.card (Fin m ≃ {x : Fin (2 * m) // x ∈ Y}) = m.factorial := by
    have heq : Fintype.card {x : Fin (2 * m) // x ∈ Y} = Fintype.card (Fin m) := by
      rw [Fintype.card_coe, hY, Fintype.card_fin]
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) (Fintype.equivOfCardEq heq)),
      Fintype.card_perm, Fintype.card_fin]
  have hc2 : Fintype.card (Fin m ≃ {x : Fin (2 * m) // x ∈ Yᶜ}) = m.factorial := by
    have heq : Fintype.card {x : Fin (2 * m) // x ∈ Yᶜ} = Fintype.card (Fin m) := by
      rw [Fintype.card_coe, hYc, Fintype.card_fin]
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) (Fintype.equivOfCardEq heq)),
      Fintype.card_perm, Fintype.card_fin]
  rw [hc1, hc2]

/-- An event depending only on `leftSet A` has probability equal to the fraction of `m`-element
subsets of `Fin (2 * m)` satisfying it. -/
theorem probEvent_of_leftSet {m : ℕ} (P : Finset (Fin (2 * m)) → Prop) [DecidablePred P] :
    probEvent m (fun A => P (leftSet A)) =
      (((Finset.powersetCard m (Finset.univ : Finset (Fin (2 * m)))).filter P).card : ℝ) /
        ((2 * m).choose m : ℝ) := by
  classical
  have hcount : ∀ Q : Finset (Fin (2 * m)) → Prop, [DecidablePred Q] →
      ((Finset.univ : Finset (VarPartition m)).filter fun A => Q (leftSet A)).card =
        ((Finset.powersetCard m (Finset.univ : Finset (Fin (2 * m)))).filter Q).card *
          (m.factorial * m.factorial) := by
    intro Q _
    have hmaps : ∀ A ∈ (Finset.univ : Finset (VarPartition m)).filter (fun A => Q (leftSet A)),
        leftSet A ∈ (Finset.powersetCard m (Finset.univ : Finset (Fin (2 * m)))).filter Q := by
      intro A hA
      rw [Finset.mem_filter] at hA ⊢
      exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_leftSet A⟩, hA.2⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ Y ∈ (Finset.powersetCard m Finset.univ).filter Q,
            (((Finset.univ : Finset (VarPartition m)).filter fun A => Q (leftSet A)).filter
              fun A => leftSet A = Y).card
        = ∑ Y ∈ (Finset.powersetCard m Finset.univ).filter Q, (m.factorial * m.factorial) := by
          refine Finset.sum_congr rfl fun Y hY => ?_
          have hYcard : Y.card = m := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hY).1).2
          have hYQ : Q Y := (Finset.mem_filter.mp hY).2
          have hfilt :
              (((Finset.univ : Finset (VarPartition m)).filter fun A => Q (leftSet A)).filter
                fun A => leftSet A = Y) =
              ((Finset.univ : Finset (VarPartition m)).filter fun A => leftSet A = Y) := by
            ext A
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
            intro h; rwa [h]
          rw [hfilt, card_fiber_leftSet hYcard]
      _ = ((Finset.powersetCard m Finset.univ).filter Q).card * (m.factorial * m.factorial) := by
          simp
  have hnum := hcount P
  have hden := hcount (fun _ => True)
  simp only [Finset.filter_true, Finset.card_univ, Finset.card_powersetCard,
    Fintype.card_fin] at hden
  rw [probEvent_eq_card_div, hnum, hden]
  push_cast
  have hfac : ((m.factorial : ℝ) * (m.factorial : ℝ)) ≠ 0 := by
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  exact mul_div_mul_right _ _ hfac

/-! ### Exact hypergeometric counting for nested sets -/

/-- Exact fiber cardinality for `Y ∈ powersetCard m univ` conditioned on `Y ∩ U = S₀`. -/
private theorem card_powersetCard_inter_eq_choose {m : ℕ} {U S₀ : Finset (Fin (2 * m))}
    (hSU : S₀ ⊆ U) (hSm : S₀.card ≤ m) :
    ((Finset.powersetCard m (Finset.univ : Finset (Fin (2 * m)))).filter
        fun Y => Y ∩ U = S₀).card =
      (2 * m - U.card).choose (m - S₀.card) := by
  classical
  have hbij :
      ((Finset.powersetCard m (Finset.univ : Finset (Fin (2 * m)))).filter
          fun Y => Y ∩ U = S₀).card =
        (Finset.powersetCard (m - S₀.card) (Finset.univ \ U)).card := by
    refine Finset.card_bij (fun Y _ => Y \ U) ?_ ?_ ?_
    · intro Y hY
      obtain ⟨hYm, hYU⟩ := Finset.mem_filter.mp hY
      have hcardY : Y.card = m := (Finset.mem_powersetCard.mp hYm).2
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ Y) Finset.Subset.rfl, ?_⟩
      have := Finset.card_sdiff_add_card_inter Y U
      rw [hYU, hcardY] at this
      omega
    · intro Y₁ hY₁ Y₂ hY₂ hEq
      have h1 : Y₁ ∩ U = S₀ := (Finset.mem_filter.mp hY₁).2
      have h2 : Y₂ ∩ U = S₀ := (Finset.mem_filter.mp hY₂).2
      rw [← Finset.sdiff_union_inter Y₁ U, ← Finset.sdiff_union_inter Y₂ U, hEq, h1, h2]
    · intro R hR
      obtain ⟨hRsub, hRcard⟩ := Finset.mem_powersetCard.mp hR
      have hdisj : Disjoint R U := Finset.disjoint_sdiff.symm.mono_left hRsub
      have hdisjS : Disjoint R S₀ := hdisj.mono_right hSU
      refine ⟨R ∪ S₀, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
        · rw [Finset.card_union_of_disjoint hdisjS, hRcard]; omega
        · rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hdisj,
            Finset.empty_union, Finset.inter_eq_left.mpr hSU]
      · rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hSU,
          Finset.union_empty, Finset.sdiff_eq_self_of_disjoint hdisj]
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff,
    Finset.inter_eq_left.mpr (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]

/-- Exact hypergeometric count for `Y ∈ powersetCard m univ` with `Y ∩ U = S₀` and
`(Y ∩ (V \ U)).card = a`. -/
private theorem card_powersetCard_inter_sdiff_eq {m : ℕ} {U V S₀ : Finset (Fin (2 * m))}
    (hUV : U ⊆ V) (hSU : S₀ ⊆ U) (hSm : S₀.card ≤ m) (a : ℕ) :
    ((Finset.powersetCard m (Finset.univ : Finset (Fin (2 * m)))).filter
        fun Y => Y ∩ U = S₀ ∧ (Y ∩ (V \ U)).card = a).card =
      if a ≤ m - S₀.card then
        (V.card - U.card).choose a *
          ((2 * m - U.card) - (V.card - U.card)).choose (m - S₀.card - a)
      else 0 := by
  classical
  by_cases ha : a ≤ m - S₀.card
  · simp only [ha, ↓reduceIte]
    have hbij :
        ((Finset.powersetCard m (Finset.univ : Finset (Fin (2 * m)))).filter
            fun Y => Y ∩ U = S₀ ∧ (Y ∩ (V \ U)).card = a).card =
          (Finset.powersetCard a (V \ U) ×ˢ
            Finset.powersetCard (m - S₀.card - a) (Finset.univ \ V)).card := by
      refine Finset.card_bij (fun Y _ => (Y ∩ (V \ U), Y \ V)) ?_ ?_ ?_
      · intro Y hY
        obtain ⟨hYm, hYU, hYVU⟩ := Finset.mem_filter.mp hY
        have hcardY : Y.card = m := (Finset.mem_powersetCard.mp hYm).2
        rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
        refine ⟨⟨Finset.inter_subset_right, hYVU⟩,
          Finset.sdiff_subset_sdiff (Finset.subset_univ Y) Finset.Subset.rfl, ?_⟩
        have hsplit : Y ∩ V = (Y ∩ U) ∪ (Y ∩ (V \ U)) := by
          ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
          constructor
          · intro ⟨hxY, hxV⟩
            by_cases hxU : x ∈ U
            · exact Or.inl ⟨hxY, hxU⟩
            · exact Or.inr ⟨hxY, hxV, hxU⟩
          · rintro (⟨hxY, hxU⟩ | ⟨hxY, hxV, _⟩)
            · exact ⟨hxY, hUV hxU⟩
            · exact ⟨hxY, hxV⟩
        have hdisj : Disjoint (Y ∩ U) (Y ∩ (V \ U)) :=
          Finset.disjoint_sdiff.mono Finset.inter_subset_right Finset.inter_subset_right
        have hcardYV : (Y ∩ V).card = S₀.card + a := by
          rw [hsplit, Finset.card_union_of_disjoint hdisj, hYU, hYVU]
        dsimp only
        have := Finset.card_sdiff_add_card_inter Y V
        rw [hcardY, hcardYV] at this; omega
      · intro Y₁ hY₁ Y₂ hY₂ hEq
        obtain ⟨hEq1, hEq2⟩ := Prod.mk.inj hEq
        have hU1 : Y₁ ∩ U = S₀ := (Finset.mem_filter.mp hY₁).2.1
        have hU2 : Y₂ ∩ U = S₀ := (Finset.mem_filter.mp hY₂).2.1
        ext x
        by_cases hxU : x ∈ U
        · have : x ∈ Y₁ ∩ U ↔ x ∈ Y₂ ∩ U := by rw [hU1, hU2]
          simpa [hxU] using this
        · by_cases hxV : x ∈ V
          · have : x ∈ Y₁ ∩ (V \ U) ↔ x ∈ Y₂ ∩ (V \ U) := by rw [hEq1]
            simpa [hxV, hxU] using this
          · have : x ∈ Y₁ \ V ↔ x ∈ Y₂ \ V := by rw [hEq2]
            simpa [hxV] using this
      · intro p hp
        rcases p with ⟨R₁, R₂⟩
        rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hp
        obtain ⟨⟨hR₁sub, hR₁c⟩, ⟨hR₂sub, hR₂c⟩⟩ := hp
        have hdS1 : Disjoint S₀ R₁ :=
          Finset.disjoint_sdiff.mono hSU hR₁sub
        have hdS2 : Disjoint S₀ R₂ :=
          Finset.disjoint_sdiff.mono (hSU.trans hUV) hR₂sub
        have hd12 : Disjoint R₁ R₂ :=
          Finset.disjoint_sdiff.mono (hR₁sub.trans Finset.sdiff_subset) hR₂sub
        have hdSU12 : Disjoint (S₀ ∪ R₁) R₂ :=
          Finset.disjoint_union_left.mpr ⟨hdS2, hd12⟩
        refine ⟨S₀ ∪ R₁ ∪ R₂, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_, ?_⟩
          · rw [Finset.card_union_of_disjoint hdSU12, Finset.card_union_of_disjoint hdS1,
              hR₁c, hR₂c]
            omega
          · ext x
            simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨(hxS | hx1) | hx2, hxU⟩
              · exact hxS
              · exact absurd hxU (Finset.mem_sdiff.mp (hR₁sub hx1)).2
              · exact absurd (hUV hxU) (Finset.mem_sdiff.mp (hR₂sub hx2)).2
            · intro hxS; exact ⟨Or.inl (Or.inl hxS), hSU hxS⟩
          · have hEqR1 : (S₀ ∪ R₁ ∪ R₂) ∩ (V \ U) = R₁ := by
              ext x
              simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
              constructor
              · rintro ⟨(hxS | hx1) | hx2, hxV, hxU⟩
                · exact absurd (hSU hxS) hxU
                · exact hx1
                · exact absurd hxV (Finset.mem_sdiff.mp (hR₂sub hx2)).2
              · intro hx1
                have := Finset.mem_sdiff.mp (hR₁sub hx1)
                exact ⟨Or.inl (Or.inr hx1), this.1, this.2⟩
            rw [hEqR1, hR₁c]
        · ext1
          · ext x
            simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
            constructor
            · rintro ⟨(hxS | hx1) | hx2, hxV, hxU⟩
              · exact absurd (hSU hxS) hxU
              · exact hx1
              · exact absurd hxV (Finset.mem_sdiff.mp (hR₂sub hx2)).2
            · intro hx1
              have := Finset.mem_sdiff.mp (hR₁sub hx1)
              exact ⟨Or.inl (Or.inr hx1), this.1, this.2⟩
          · ext x
            simp only [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨(hxS | hx1) | hx2, hxV⟩
              · exact absurd (hUV (hSU hxS)) hxV
              · exact absurd (Finset.mem_sdiff.mp (hR₁sub hx1)).1 hxV
              · exact hx2
            · intro hx2
              exact ⟨Or.inr hx2, (Finset.mem_sdiff.mp (hR₂sub hx2)).2⟩
    rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_sdiff, Finset.inter_eq_left.mpr hUV,
      Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ V),
      Finset.card_univ, Fintype.card_fin]
    have hVle : V.card ≤ 2 * m := by simpa using Finset.card_le_univ V
    have hUle : U.card ≤ V.card := Finset.card_le_card hUV
    have hsub : 2 * m - V.card = (2 * m - U.card) - (V.card - U.card) := by omega
    rw [hsub]
  · simp only [ha, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro Y hYm ⟨hYU, hYVU⟩
    have hcardY : Y.card = m := (Finset.mem_powersetCard.mp hYm).2
    have hdisj : Disjoint (Y ∩ U) (Y ∩ (V \ U)) :=
      Finset.disjoint_sdiff.mono Finset.inter_subset_right Finset.inter_subset_right
    have hsub : (Y ∩ U) ∪ (Y ∩ (V \ U)) ⊆ Y :=
      Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    have hle : (Y ∩ U).card + (Y ∩ (V \ U)).card ≤ Y.card := by
      rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_card hsub
    rw [hYU, hYVU, hcardY] at hle
    omega

/-- Window cardinality bound: any `Finset ℕ` whose elements pairwise differ by strictly less than
`2 * k` (with `0 < k`) has cardinality at most `2 * k + 1`. -/
private theorem card_finset_nat_of_diameter_lt {S : Finset ℕ} {k : ℝ} (hk : 0 < k)
    (hdiam : ∀ a ∈ S, ∀ b ∈ S, |(a : ℝ) - (b : ℝ)| < 2 * k) :
    (S.card : ℝ) ≤ 2 * k + 1 := by
  by_cases hne : S.Nonempty
  · let amin := S.min' hne
    have hamin_mem : amin ∈ S := Finset.min'_mem S hne
    have hsub : S ⊆ Finset.Icc amin (amin + ⌊2 * k⌋₊) := by
      intro a ha
      rw [Finset.mem_Icc]
      have hge : amin ≤ a := Finset.min'_le S a ha
      refine ⟨hge, ?_⟩
      have hlt : |(a : ℝ) - (amin : ℝ)| < 2 * k := hdiam a ha amin hamin_mem
      have hdiff : ((a - amin : ℕ) : ℝ) < 2 * k := by
        rw [Nat.cast_sub hge]
        have : (0 : ℝ) ≤ (a : ℝ) - (amin : ℝ) := by
          have : (amin : ℝ) ≤ (a : ℝ) := by exact_mod_cast hge
          linarith
        rwa [abs_of_nonneg this] at hlt
      have hfl : a - amin ≤ ⌊2 * k⌋₊ := Nat.le_floor (le_of_lt hdiff)
      omega
    have hcard : S.card ≤ ⌊2 * k⌋₊ + 1 := by
      have h1 : S.card ≤ (Finset.Icc amin (amin + ⌊2 * k⌋₊)).card := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h1
      omega
    have hfl_le : (⌊2 * k⌋₊ : ℝ) ≤ 2 * k := Nat.floor_le (by positivity)
    have hR : (S.card : ℝ) ≤ (⌊2 * k⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    linarith

/-- Single-step conditional cardinality decay for a nested pair `U ⊆ V` satisfying the
Claim 4.2 size hypotheses. -/
private theorem card_step_bad_le {m : ℕ} (hm : 1 ≤ m) {U V : Finset (Fin (2 * m))} {k : ℝ}
    (hk : 1 ≤ k) (hUV : U ⊆ V)
    (hU_lo : Real.sqrt (2 * m : ℕ) ≤ U.card)
    (h2U : 2 * U.card ≤ V.card)
    (hV_hi : 4 * V.card ≤ 2 * m)
    {P : Finset (Fin (2 * m)) → Prop} [DecidablePred P]
    (hP_dep : ∀ Y₁ Y₂, Y₁ ∩ U = Y₂ ∩ U → (P Y₁ ↔ P Y₂)) :
    (((Finset.powersetCard m (Finset.univ : Finset (Fin (2 * m)))).filter
        fun Y => P Y ∧ |2 * ((Y ∩ V).card : ℝ) - (V.card : ℝ)| < 2 * k).card : ℝ) ≤
      (126 * k / ((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) *
        (((Finset.powersetCard m (Finset.univ : Finset (Fin (2 * m)))).filter P).card : ℝ) := by
  classical
  set A := (Finset.powersetCard m (Finset.univ : Finset (Fin (2 * m)))).filter
    fun Y => P Y ∧ |2 * ((Y ∩ V).card : ℝ) - (V.card : ℝ)| < 2 * k
  set B := (Finset.powersetCard m (Finset.univ : Finset (Fin (2 * m)))).filter P
  have hmapsA : ∀ Y ∈ A, Y ∩ U ∈ U.powerset := fun Y _ =>
    Finset.mem_powerset.mpr Finset.inter_subset_right
  have hmapsB : ∀ Y ∈ B, Y ∩ U ∈ U.powerset := fun Y _ =>
    Finset.mem_powerset.mpr Finset.inter_subset_right
  rw [Finset.card_eq_sum_card_fiberwise hmapsA, Finset.card_eq_sum_card_fiberwise hmapsB,
    Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun S₀ hS₀ => ?_
  have hSU : S₀ ⊆ U := Finset.mem_powerset.mp hS₀
  by_cases hne : (A.filter fun Y => Y ∩ U = S₀).Nonempty
  · obtain ⟨Y₀, hY₀⟩ := hne
    have hY₀A : Y₀ ∈ A := (Finset.mem_filter.mp hY₀).1
    have hY₀U : Y₀ ∩ U = S₀ := (Finset.mem_filter.mp hY₀).2
    have hPY₀ : P Y₀ := (Finset.mem_filter.mp hY₀A).2.1
    have hS₀leU : S₀.card ≤ U.card := Finset.card_le_card hSU
    have hU8 : 8 * U.card ≤ 2 * m := by omega
    have hSm : S₀.card ≤ m := by omega
    set N := 2 * m - U.card
    set M₁ := V.card - U.card
    set M₂ := m - S₀.card
    have hBf : (B.filter fun Y => Y ∩ U = S₀) =
        (Finset.powersetCard m (Finset.univ : Finset (Fin (2 * m)))).filter
          fun Y => Y ∩ U = S₀ := by
      ext Y
      simp only [B, Finset.mem_filter]
      constructor
      · intro ⟨⟨hYm, _⟩, hYU⟩; exact ⟨hYm, hYU⟩
      · intro ⟨hYm, hYU⟩
        exact ⟨⟨hYm, (hP_dep Y Y₀ (hYU.trans hY₀U.symm)).mpr hPY₀⟩, hYU⟩
    have hBcard : ((B.filter fun Y => Y ∩ U = S₀).card : ℝ) = (N.choose M₂ : ℝ) := by
      rw [hBf, card_powersetCard_inter_eq_choose hSU hSm]
    set GoodA : Finset ℕ := (Finset.range (M₂ + 1)).filter fun a =>
      |2 * ((S₀.card + a : ℕ) : ℝ) - (V.card : ℝ)| < 2 * k
    have hGoodA_card : (GoodA.card : ℝ) ≤ 3 * k := by
      have hdiam : ∀ a ∈ GoodA, ∀ b ∈ GoodA, |(a : ℝ) - (b : ℝ)| < 2 * k := by
        intro a ha b hb
        have h1 : |2 * ((S₀.card + a : ℕ) : ℝ) - (V.card : ℝ)| < 2 * k :=
          (Finset.mem_filter.mp ha).2
        have h2 : |2 * ((S₀.card + b : ℕ) : ℝ) - (V.card : ℝ)| < 2 * k :=
          (Finset.mem_filter.mp hb).2
        push_cast at h1 h2
        rw [abs_lt] at h1 h2 ⊢
        constructor <;> linarith
      have := card_finset_nat_of_diameter_lt (by linarith : 0 < k) hdiam
      linarith
    have hmapsGood : ∀ Y ∈ A.filter (fun Y => Y ∩ U = S₀), (Y ∩ (V \ U)).card ∈ GoodA := by
      intro Y hY
      obtain ⟨hYA, hYU⟩ := Finset.mem_filter.mp hY
      obtain ⟨hYm, _, hbal⟩ := Finset.mem_filter.mp hYA
      have hcardY : Y.card = m := (Finset.mem_powersetCard.mp hYm).2
      have hsplit : Y ∩ V = (Y ∩ U) ∪ (Y ∩ (V \ U)) := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · intro ⟨hxY, hxV⟩
          by_cases hxU : x ∈ U
          · exact Or.inl ⟨hxY, hxU⟩
          · exact Or.inr ⟨hxY, hxV, hxU⟩
        · rintro (⟨hxY, hxU⟩ | ⟨hxY, hxV, _⟩)
          · exact ⟨hxY, hUV hxU⟩
          · exact ⟨hxY, hxV⟩
      have hdisj : Disjoint (Y ∩ U) (Y ∩ (V \ U)) :=
        Finset.disjoint_sdiff.mono Finset.inter_subset_right Finset.inter_subset_right
      have hYV : (Y ∩ V).card = S₀.card + (Y ∩ (V \ U)).card := by
        rw [hsplit, Finset.card_union_of_disjoint hdisj, hYU]
      have hleM₂ : (Y ∩ (V \ U)).card ≤ M₂ := by
        have hsub : (Y ∩ V).card ≤ Y.card := Finset.card_le_card Finset.inter_subset_left
        omega
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le hleM₂, hYV ▸ hbal⟩
    have hA_eq : ((A.filter fun Y => Y ∩ U = S₀).card : ℝ) ≤
        ∑ a ∈ GoodA,
          (((Finset.powersetCard m (Finset.univ : Finset (Fin (2 * m)))).filter
            fun Y => Y ∩ U = S₀ ∧ (Y ∩ (V \ U)).card = a).card : ℝ) := by
      rw [Finset.card_eq_sum_card_fiberwise hmapsGood]
      push_cast
      refine Finset.sum_le_sum fun a _ => ?_
      exact_mod_cast Finset.card_le_card fun Y hY => by
        obtain ⟨hY1, hYa⟩ := Finset.mem_filter.mp hY
        obtain ⟨hYA, hYU⟩ := Finset.mem_filter.mp hY1
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hYA).1, hYU, hYa⟩
    -- Check Proposition 4.1 parameters
    have hN1 : 1 ≤ N := by omega
    have hN_ge : (7 / 8 : ℝ) * ((2 * m : ℕ) : ℝ) ≤ (N : ℝ) := by
      have hUle : U.card ≤ 2 * m := by omega
      rw [Nat.cast_sub hUle]
      have h8R : 8 * (U.card : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast hU8
      linarith
    have hM₂_lo : (N : ℝ) / 4 ≤ M₂ := by
      have h1 : 4 * M₂ ≥ N := by omega
      have h1R : 4 * (M₂ : ℝ) ≥ (N : ℝ) := by exact_mod_cast h1
      linarith
    have hM₂_hi : (M₂ : ℝ) ≤ 3 * (N : ℝ) / 4 := by
      have h1 : 4 * M₂ ≤ 3 * N := by omega
      have h1R : 4 * (M₂ : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast h1
      linarith
    have hM₁_lo : Real.sqrt N ≤ M₁ := by
      have hNle : (N : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le (2 * m) U.card
      have hM1ge : (U.card : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast (by omega : U.card ≤ M₁)
      exact (Real.sqrt_le_sqrt hNle).trans (hU_lo.trans hM1ge)
    have hM₁_hi : (M₁ : ℝ) ≤ (N : ℝ) / 2 := by
      have h1 : 2 * M₁ ≤ N := by omega
      have h1R : 2 * (M₁ : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
      linarith
    have h42 : 40 / (N : ℝ) ^ ((1 : ℝ) / 4) ≤ 42 / ((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
      have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      have hratio : ((40 / 42 : ℝ) * ((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) ≤
          (N : ℝ) ^ ((1 : ℝ) / 4) := by
        have h4 : (40 / 42 : ℝ) ^ (4 : ℝ) * ((2 * m : ℕ) : ℝ) ≤ (N : ℝ) := by
          have hnum : (40 / 42 : ℝ) ^ (4 : ℝ) ≤ 7 / 8 := by norm_num
          nlinarith
        calc (40 / 42 : ℝ) * ((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 4)
            = ((40 / 42 : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) * ((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
              rw [← Real.rpow_mul (by positivity)]; norm_num
          _ = ((40 / 42 : ℝ) ^ (4 : ℝ) * ((2 * m : ℕ) : ℝ)) ^ ((1 : ℝ) / 4) := by
              rw [← Real.mul_rpow (by positivity) (by positivity)]
          _ ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) h4 (by positivity)
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hN_pos _) (Real.rpow_pos_of_pos h2m_pos _)]
      linarith
    have hterm : ∀ a ∈ GoodA,
        (((Finset.powersetCard m (Finset.univ : Finset (Fin (2 * m)))).filter
          fun Y => Y ∩ U = S₀ ∧ (Y ∩ (V \ U)).card = a).card : ℝ) ≤
        (42 / ((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) * (N.choose M₂ : ℝ) := by
      intro a ha
      have haM₂ : a ≤ M₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
      have haM₂' : a ≤ m - S₀.card := haM₂
      rw [card_powersetCard_inter_sdiff_eq hUV hSU hSm a]
      simp only [haM₂', ↓reduceIte]
      have hM₂N : M₂ ≤ N := by omega
      have hden_pos : (0 : ℝ) < (N.choose M₂ : ℝ) := by
        exact_mod_cast Nat.choose_pos hM₂N
      have hhw : (TauCeti.Probability.hypergeometricWeight N M₁ M₂ a).toReal =
          (M₁.choose a : ℝ) * ((N - M₁).choose (M₂ - a) : ℝ) / (N.choose M₂ : ℝ) := by
        rw [TauCeti.Probability.hypergeometricWeight_of_le haM₂, ENNReal.toReal_div,
          ENNReal.toReal_mul]
        norm_cast
      have hanti :=
        PaperLib.Probability.hypergeometricWeight_toReal_le_antiConcentration
          hN1 hM₂_lo hM₂_hi hM₁_lo hM₁_hi a
      rw [hhw, div_le_iff₀ hden_pos] at hanti
      rw [Nat.cast_mul]
      exact hanti.trans (mul_le_mul_of_nonneg_right h42 (le_of_lt hden_pos))
    calc ((A.filter fun Y => Y ∩ U = S₀).card : ℝ)
        ≤ ∑ a ∈ GoodA,
            (((Finset.powersetCard m (Finset.univ : Finset (Fin (2 * m)))).filter
              fun Y => Y ∩ U = S₀ ∧ (Y ∩ (V \ U)).card = a).card : ℝ) := hA_eq
      _ ≤ ∑ _a ∈ GoodA, (42 / ((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) * (N.choose M₂ : ℝ) :=
          Finset.sum_le_sum hterm
      _ = (GoodA.card : ℝ) * ((42 / ((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) * (N.choose M₂ : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * k) * ((42 / ((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) * (N.choose M₂ : ℝ)) :=
          mul_le_mul_of_nonneg_right hGoodA_card (by positivity)
      _ = (126 * k / ((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) *
            ((B.filter fun Y => Y ∩ U = S₀).card : ℝ) := by
          rw [hBcard]; ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Telescoping bound along a nested chain `Xs : Fin l → Finset (Fin (2 * m))`. -/
private theorem prob_chain_all_balanced_le {m l : ℕ} (hm : 1 ≤ m) (hl : 1 ≤ l)
    (Xs : Fin l → Finset (Fin (2 * m)))
    (hmono : ∀ i j : Fin l, i ≤ j → Xs i ⊆ Xs j)
    (h0_lo : Real.sqrt (2 * m : ℕ) ≤ (Xs ⟨0, by omega⟩).card)
    (hstep : ∀ i : Fin l, (hi : i.1 + 1 < l) → 2 * (Xs i).card ≤ (Xs ⟨i.1 + 1, hi⟩).card)
    (hhi : ∀ i : Fin l, 4 * (Xs i).card ≤ 2 * m)
    {k : ℝ} (hk : 1 ≤ k) :
    probEvent m (fun A => ∀ i : Fin l,
        |2 * ((leftSet A ∩ Xs i).card : ℝ) - ((Xs i).card : ℝ)| < 2 * k) ≤
      (126 * k / ((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) ^ (l - 1) := by
  classical
  rw [probEvent_of_leftSet (P := fun Y => ∀ i : Fin l,
    |2 * ((Y ∩ Xs i).card : ℝ) - ((Xs i).card : ℝ)| < 2 * k)]
  have hind : ∀ j : ℕ, (hj : j ≤ l) → 1 ≤ j →
      (((Finset.powersetCard m (Finset.univ : Finset (Fin (2 * m)))).filter
          fun Y => ∀ i : Fin l, i.1 < j →
            |2 * ((Y ∩ Xs i).card : ℝ) - ((Xs i).card : ℝ)| < 2 * k).card : ℝ) ≤
        (126 * k / ((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) ^ (j - 1) * ((2 * m).choose m : ℝ) := by
    intro j
    induction j with
    | zero => intro _ h1; omega
    | succ j ih =>
      intro hj _
      by_cases hj0 : j = 0
      · subst hj0
        simp only [Nat.add_sub_cancel, pow_zero, one_mul]
        have hle : ((Finset.powersetCard m (Finset.univ : Finset (Fin (2 * m)))).filter
            fun Y => ∀ i : Fin l, i.1 < 1 →
              |2 * ((Y ∩ Xs i).card : ℝ) - ((Xs i).card : ℝ)| < 2 * k).card ≤
            (Finset.powersetCard m (Finset.univ : Finset (Fin (2 * m)))).card :=
          Finset.card_filter_le _ _
        simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hle
        exact_mod_cast hle
      · have hj1 : 1 ≤ j := by omega
        let idxPrev : Fin l := ⟨j - 1, by omega⟩
        let idxCur : Fin l := ⟨j, by omega⟩
        have hUV : Xs idxPrev ⊆ Xs idxCur := hmono idxPrev idxCur (by change j - 1 ≤ j; omega)
        have hU_lo : Real.sqrt (2 * m : ℕ) ≤ (Xs idxPrev).card := by
          have h0sub : Xs ⟨0, by omega⟩ ⊆ Xs idxPrev :=
            hmono ⟨0, by omega⟩ idxPrev (Fin.mk_le_mk.mpr (Nat.zero_le _))
          exact h0_lo.trans (by exact_mod_cast Finset.card_le_card h0sub)
        have h2U : 2 * (Xs idxPrev).card ≤ (Xs idxCur).card := by
          have := hstep idxPrev (by change j - 1 + 1 < l; omega)
          have hEq : (⟨idxPrev.1 + 1, by change j - 1 + 1 < l; omega⟩ : Fin l) = idxCur :=
            Fin.ext (by dsimp [idxPrev, idxCur]; omega)
          rwa [hEq] at this
        have hV_hi : 4 * (Xs idxCur).card ≤ 2 * m := hhi idxCur
        let P : Finset (Fin (2 * m)) → Prop := fun Y =>
          ∀ i : Fin l, i.1 < j → |2 * ((Y ∩ Xs i).card : ℝ) - ((Xs i).card : ℝ)| < 2 * k
        have hP_dep : ∀ Y₁ Y₂, Y₁ ∩ Xs idxPrev = Y₂ ∩ Xs idxPrev → (P Y₁ ↔ P Y₂) := by
          intro Y₁ Y₂ hEq
          have hinter : ∀ i : Fin l, i.1 < j → Y₁ ∩ Xs i = Y₂ ∩ Xs i := by
            intro i hi
            have hsub : Xs i ⊆ Xs idxPrev := hmono i idxPrev (by change i.1 ≤ j - 1; omega)
            rw [← Finset.inter_eq_right.mpr hsub, ← Finset.inter_assoc, hEq, Finset.inter_assoc]
          exact ⟨fun h i hi => by rw [← hinter i hi]; exact h i hi,
            fun h i hi => by rw [hinter i hi]; exact h i hi⟩
        have hfilt_eq :
            ((Finset.powersetCard m (Finset.univ : Finset (Fin (2 * m)))).filter
              fun Y => ∀ i : Fin l, i.1 < j + 1 →
                |2 * ((Y ∩ Xs i).card : ℝ) - ((Xs i).card : ℝ)| < 2 * k) =
            ((Finset.powersetCard m (Finset.univ : Finset (Fin (2 * m)))).filter
              fun Y => P Y ∧
                |2 * ((Y ∩ Xs idxCur).card : ℝ) - ((Xs idxCur).card : ℝ)| < 2 * k) := by
          ext Y
          simp only [Finset.mem_filter, P]
          constructor
          · intro ⟨hYm, hall⟩
            exact ⟨hYm, fun i hi => hall i (by omega), hall idxCur (by dsimp [idxCur]; omega)⟩
          · intro ⟨hYm, hP, hcur⟩
            refine ⟨hYm, fun i hi => ?_⟩
            by_cases hij : i.1 < j
            · exact hP i hij
            · have hEq : i = idxCur := Fin.ext (by dsimp [idxCur]; omega)
              rwa [hEq]
        rw [hfilt_eq]
        have hstep_le := card_step_bad_le hm hk hUV hU_lo h2U hV_hi hP_dep
        have hih := ih (by omega) hj1
        have hpow : (126 * k / ((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) ^ (j + 1 - 1) =
            (126 * k / ((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) *
            (126 * k / ((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) ^ (j - 1) := by
          have : j + 1 - 1 = (j - 1) + 1 := by omega
          rw [this, pow_succ']
        rw [hpow, mul_assoc]
        exact hstep_le.trans (mul_le_mul_of_nonneg_left hih (by positivity))
  have htop := hind l le_rfl hl
  have hfilt_top :
      ((Finset.powersetCard m (Finset.univ : Finset (Fin (2 * m)))).filter
        fun Y => ∀ i : Fin l, |2 * ((Y ∩ Xs i).card : ℝ) - ((Xs i).card : ℝ)| < 2 * k) =
      ((Finset.powersetCard m (Finset.univ : Finset (Fin (2 * m)))).filter
        fun Y => ∀ i : Fin l, i.1 < l →
          |2 * ((Y ∩ Xs i).card : ℝ) - ((Xs i).card : ℝ)| < 2 * k) := by
    ext Y; simp [Fin.is_lt]
  rw [hfilt_top]
  have hpos : (0 : ℝ) < ((2 * m).choose m : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : m ≤ 2 * m)
  rw [div_le_iff₀ hpos]
  exact htop

end SubsetReduction

/-! ### Section 4.2: Central-Path Node Selection, Claim 4.2, and Lemma 3.4 -/

section Claim4_2AndLemma3_4

variable {F : Type*}

/-- The list of variable sets `X_v` along a `LeafPath`, ordered from leaf to root. -/
def LeafPath.varSets {n : ℕ} :
    {Φ : Formula (arithSignature F) n} → LeafPath Φ → List (Finset (Fin n))
  | _, .leafInput i => [{i}]
  | _, .leafConst _ _ => [∅]
  | _, .stepAdd args _ p => p.varSets ++ [formulaVars (.gate .add args)]
  | _, .stepMul args _ p => p.varSets ++ [formulaVars (.gate .mul args)]

/-- Rename a `LeafPath` along a bijection `e : Fin n ≃ Fin n`. -/
def LeafPath.rename {n : ℕ} (e : Fin n ≃ Fin n) :
    {Φ : Formula (arithSignature F) n} → LeafPath Φ → LeafPath (Φ.rename e)
  | _, .leafInput i => .leafInput (e i)
  | _, .leafConst c args => .leafConst c (fun j => (args j).rename e)
  | _, .stepAdd args j p => .stepAdd (fun k => (args k).rename e) j (p.rename e)
  | _, .stepMul args j p => .stepMul (fun k => (args k).rename e) j (p.rename e)

/-- Inverse of `LeafPath.rename e` along a bijection `e : Fin n ≃ Fin n`. -/
private def LeafPath.unrename {n : ℕ} (e : Fin n ≃ Fin n) :
    (Φ : Formula (arithSignature F) n) → LeafPath (Φ.rename e) → LeafPath Φ
  | .input i, _ => .leafInput i
  | .gate (.const c) args, _ => .leafConst c args
  | .gate .add args, .stepAdd _ j q => .stepAdd args j (LeafPath.unrename e (args j) q)
  | .gate .mul args, .stepMul _ j q => .stepMul args j (LeafPath.unrename e (args j) q)

private theorem LeafPath.unrename_rename {n : ℕ} (e : Fin n ≃ Fin n)
    {Φ : Formula (arithSignature F) n} (p : LeafPath Φ) :
    LeafPath.unrename e Φ (p.rename e) = p := by
  induction p with
  | leafInput _ => rfl
  | leafConst _ _ => rfl
  | stepAdd args j p ih => exact congrArg (LeafPath.stepAdd args j) ih
  | stepMul args j p ih => exact congrArg (LeafPath.stepMul args j) ih

private theorem LeafPath.rename_unrename {n : ℕ} (e : Fin n ≃ Fin n) :
    (Φ : Formula (arithSignature F) n) → (p : LeafPath (Φ.rename e)) →
      (LeafPath.unrename e Φ p).rename e = p
  | .input _, .leafInput _ => rfl
  | .gate (.const _) _, .leafConst _ _ => rfl
  | .gate .add args, .stepAdd _ j q =>
      congrArg (LeafPath.stepAdd (fun k => (args k).rename e) j)
        (LeafPath.rename_unrename e (args j) q)
  | .gate .mul args, .stepMul _ j q =>
      congrArg (LeafPath.stepMul (fun k => (args k).rename e) j)
        (LeafPath.rename_unrename e (args j) q)

/-- `LeafPath.rename e` is a bijection on paths. -/
def LeafPath.renameEquiv {n : ℕ} (e : Fin n ≃ Fin n) (Φ : Formula (arithSignature F) n) :
    LeafPath Φ ≃ LeafPath (Φ.rename e) where
  toFun p := p.rename e
  invFun p := LeafPath.unrename e Φ p
  left_inv p := LeafPath.unrename_rename e p
  right_inv p := LeafPath.rename_unrename e Φ p

/-- Centrality is invariant under variable permutation `e`. -/
theorem LeafPath.isCentral_rename {n : ℕ} (e : Fin n ≃ Fin n)
    {Φ : Formula (arithSignature F) n} (p : LeafPath Φ) :
    (p.rename e).IsCentral ↔ p.IsCentral := by
  induction p with
  | leafInput _ => rfl
  | leafConst _ _ => rfl
  | stepAdd args j p ih =>
    change (LeafPath.stepAdd (fun k => (args k).rename e) j (p.rename e)).IsCentral ↔
      (LeafPath.stepAdd args j p).IsCentral
    rw [LeafPath.isCentral_stepAdd_iff, LeafPath.isCentral_stepAdd_iff, ih]
    have h1 : (formulaVars (.gate .add fun k => (args k).rename e)).card =
        (formulaVars (.gate .add args)).card := by
      change (formulaVars ((Formula.gate (σ := arithSignature F) .add args).rename e)).card = _
      rw [formulaVars_rename, Finset.card_image_of_injective _ e.injective]
    have h2 : (formulaVars ((args j).rename e)).card = (formulaVars (args j)).card := by
      rw [formulaVars_rename, Finset.card_image_of_injective _ e.injective]
    rw [h1, h2]
  | stepMul args j p ih =>
    change (LeafPath.stepMul (fun k => (args k).rename e) j (p.rename e)).IsCentral ↔
      (LeafPath.stepMul args j p).IsCentral
    rw [LeafPath.isCentral_stepMul_iff, LeafPath.isCentral_stepMul_iff, ih]
    have h1 : (formulaVars (.gate .mul fun k => (args k).rename e)).card =
        (formulaVars (.gate .mul args)).card := by
      change (formulaVars ((Formula.gate (σ := arithSignature F) .mul args).rename e)).card = _
      rw [formulaVars_rename, Finset.card_image_of_injective _ e.injective]
    have h2 : (formulaVars ((args j).rename e)).card = (formulaVars (args j)).card := by
      rw [formulaVars_rename, Finset.card_image_of_injective _ e.injective]
    rw [h1, h2]

/-- `|formulaYVars m (applyPartitionFormula A v)| = |(leftSet A) ∩ formulaVars v|`. -/
theorem card_formulaYVars_applyPartitionFormula {m : ℕ} (A : VarPartition m)
    (v : Formula (arithSignature F) (2 * m)) :
    (formulaYVars m (applyPartitionFormula A v)).card = (leftSet A ∩ formulaVars v).card := by
  classical
  refine Finset.card_bij (fun i _ => A.symm (.inl i)) ?_ ?_ ?_
  · intro i hi
    simp only [mem_formulaYVars, formulaVars_applyPartitionFormula, Finset.mem_image,
      Function.comp_apply] at hi
    obtain ⟨x, hx, hEq⟩ := hi
    have hAx : A x = .inl i := (sumToFin2 m).injective hEq
    have hxEq : A.symm (.inl i) = x := by rw [← hAx, Equiv.symm_apply_apply]
    rw [Finset.mem_inter, hxEq]
    exact ⟨by simp [leftSet, hAx], hx⟩
  · intro i₁ _ i₂ _ h
    exact Sum.inl.inj (A.symm.injective h)
  · intro x hx
    obtain ⟨hxL, hxv⟩ := Finset.mem_inter.mp hx
    simp only [leftSet, Finset.mem_filter, Finset.mem_univ, true_and] at hxL
    cases hAx : A x with
    | inr _ => simp [hAx] at hxL
    | inl i =>
      refine ⟨i, ?_, by rw [← hAx, Equiv.symm_apply_apply]⟩
      simp only [mem_formulaYVars, formulaVars_applyPartitionFormula, Finset.mem_image,
        Function.comp_apply]
      exact ⟨x, hxv, by simp [hAx]⟩

/-- If `p.rename (sumToFin2 m ∘ A)` is not `k`-unbalanced, then every `X_v ∈ p.varSets` satisfies
`|2 * |leftSet A ∩ X_v| - |X_v|| < 2 * k`. -/
theorem not_hasUnbalanced_implies_forall_varSets {m : ℕ} {k : ℝ} (A : VarPartition m)
    {Φ : Formula (arithSignature F) (2 * m)} {p : LeafPath Φ}
    (hnot : ¬ (p.rename (A.trans (sumToFin2 m))).HasUnbalanced m k) :
    ∀ S ∈ p.varSets, |2 * ((leftSet A ∩ S).card : ℝ) - (S.card : ℝ)| < 2 * k := by
  have hnode : ∀ v : Formula (arithSignature F) (2 * m),
      ¬ IsUnbalanced m k (applyPartitionFormula A v) →
      |2 * ((leftSet A ∩ formulaVars v).card : ℝ) - ((formulaVars v).card : ℝ)| < 2 * k := by
    intro v hv
    have hlt : imbalance m (applyPartitionFormula A v) < k := not_le.mp hv
    have h2 := two_mul_imbalance_eq_abs m (applyPartitionFormula A v)
    have hY := card_formulaYVars_applyPartitionFormula A v
    have hX : (formulaVars (applyPartitionFormula A v)).card = (formulaVars v).card :=
      card_formulaVars_applyPartitionFormula A v
    rw [hY, hX] at h2
    linarith
  induction p with
  | leafInput i =>
    intro S hS
    simp only [LeafPath.varSets, List.mem_singleton] at hS
    subst hS
    simpa [formulaVars_input] using hnode (.input i) hnot
  | leafConst c args =>
    intro S hS
    simp only [LeafPath.varSets, List.mem_singleton] at hS
    subst hS
    simpa [formulaVars_const] using hnode (.gate (.const c) args) hnot
  | stepAdd args j p ih =>
    change ¬ (LeafPath.stepAdd (fun k => (args k).rename (A.trans (sumToFin2 m))) j
      (p.rename (A.trans (sumToFin2 m)))).HasUnbalanced m k at hnot
    rw [LeafPath.hasUnbalanced_stepAdd_iff, not_or] at hnot
    intro S hS
    simp only [LeafPath.varSets, List.mem_append, List.mem_singleton] at hS
    rcases hS with hS | rfl
    · exact ih hnot.2 S hS
    · exact hnode (.gate .add args) hnot.1
  | stepMul args j p ih =>
    change ¬ (LeafPath.stepMul (fun k => (args k).rename (A.trans (sumToFin2 m))) j
      (p.rename (A.trans (sumToFin2 m)))).HasUnbalanced m k at hnot
    rw [LeafPath.hasUnbalanced_stepMul_iff, not_or] at hnot
    intro S hS
    simp only [LeafPath.varSets, List.mem_append, List.mem_singleton] at hS
    rcases hS with hS | rfl
    · exact ih hnot.2 S hS
    · exact hnode (.gate .mul args) hnot.1

/-- Structural properties of `p.varSets` for any central path `p : LeafPath Φ`. -/
private theorem varSets_props {n : ℕ} {Φ : Formula (arithSignature F) n}
    (p : LeafPath Φ) (hcent : p.IsCentral) :
    0 < p.varSets.length ∧
    (p.varSets[0]'(by cases p <;> simp [LeafPath.varSets])).card ≤ 1 ∧
    (p.varSets[p.varSets.length - 1]'(by cases p <;> simp [LeafPath.varSets])) = formulaVars Φ ∧
    (∀ i j : ℕ, (hi : i ≤ j) → (hj : j < p.varSets.length) →
      p.varSets[i]'(Nat.lt_of_le_of_lt hi hj) ⊆ p.varSets[j]'hj) ∧
    (∀ i : ℕ, (hi : i + 1 < p.varSets.length) →
      (p.varSets[i + 1]'hi).card ≤ 2 * (p.varSets[i]'(by omega)).card) := by
  induction p with
  | leafInput i =>
    refine ⟨by simp [LeafPath.varSets], by simp [LeafPath.varSets], by simp [LeafPath.varSets],
      fun i j hi hj => ?_, fun i hi => by simp [LeafPath.varSets] at hi⟩
    simp only [LeafPath.varSets, List.length_singleton] at hj
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0 hj0; exact Finset.Subset.rfl
  | leafConst c args =>
    refine ⟨by simp [LeafPath.varSets], by simp [LeafPath.varSets], by simp [LeafPath.varSets],
      fun i j hi hj => ?_, fun i hi => by simp [LeafPath.varSets] at hi⟩
    simp only [LeafPath.varSets, List.length_singleton] at hj
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0 hj0; exact Finset.Subset.rfl
  | stepAdd args j p ih =>
    obtain ⟨hlen, hhead, hlast, hmono, hstep⟩ := ih hcent.2
    have hsub_last : formulaVars (args j) ⊆ formulaVars (.gate .add args) := by
      rw [formulaVars_add]; fin_cases j
      · exact Finset.subset_union_left
      · exact Finset.subset_union_right
    refine ⟨by simp [LeafPath.varSets], ?_, ?_, ?_, ?_⟩
    · simp only [LeafPath.varSets]
      rw [List.getElem_append_left hlen]; exact hhead
    · simp only [LeafPath.varSets, List.length_append, List.length_singleton, Nat.add_sub_cancel]
      rw [List.getElem_append_right le_rfl]; simp
    · intro a b hab hb
      simp only [LeafPath.varSets, List.length_append, List.length_singleton] at hb ⊢
      by_cases hbl : b < p.varSets.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hbl]
        exact hmono a b hab hbl
      · have hbEq : b = p.varSets.length := by omega
        subst hbEq
        rw [List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_singleton]
        by_cases hal : a < p.varSets.length
        · rw [List.getElem_append_left hal]
          exact (hmono a (p.varSets.length - 1) (by omega) (by omega)).trans (hlast ▸ hsub_last)
        · have haEq : a = p.varSets.length := by omega
          subst haEq
          rw [List.getElem_append_right le_rfl]
          simp
    · intro a ha
      simp only [LeafPath.varSets, List.length_append, List.length_singleton] at ha ⊢
      by_cases ha1 : a + 1 < p.varSets.length
      · rw [List.getElem_append_left ha1, List.getElem_append_left (by omega)]
        exact hstep a ha1
      · have haEq : a = p.varSets.length - 1 := by omega
        have ha1Eq : a + 1 = p.varSets.length := by omega
        rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
        simp only [show a + 1 - p.varSets.length = 0 by omega, List.getElem_singleton]
        have : p.varSets[a]'(by omega) = formulaVars (args j) := by
          convert hlast using 2
        rw [this]
        exact hcent.1
  | stepMul args j p ih =>
    obtain ⟨hlen, hhead, hlast, hmono, hstep⟩ := ih hcent.2
    have hsub_last : formulaVars (args j) ⊆ formulaVars (.gate .mul args) := by
      rw [formulaVars_mul]; fin_cases j
      · exact Finset.subset_union_left
      · exact Finset.subset_union_right
    refine ⟨by simp [LeafPath.varSets], ?_, ?_, ?_, ?_⟩
    · simp only [LeafPath.varSets]
      rw [List.getElem_append_left hlen]; exact hhead
    · simp only [LeafPath.varSets, List.length_append, List.length_singleton, Nat.add_sub_cancel]
      rw [List.getElem_append_right le_rfl]; simp
    · intro a b hab hb
      simp only [LeafPath.varSets, List.length_append, List.length_singleton] at hb ⊢
      by_cases hbl : b < p.varSets.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hbl]
        exact hmono a b hab hbl
      · have hbEq : b = p.varSets.length := by omega
        subst hbEq
        rw [List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_singleton]
        by_cases hal : a < p.varSets.length
        · rw [List.getElem_append_left hal]
          exact (hmono a (p.varSets.length - 1) (by omega) (by omega)).trans (hlast ▸ hsub_last)
        · have haEq : a = p.varSets.length := by omega
          subst haEq
          rw [List.getElem_append_right le_rfl]
          simp
    · intro a ha
      simp only [LeafPath.varSets, List.length_append, List.length_singleton] at ha ⊢
      by_cases ha1 : a + 1 < p.varSets.length
      · rw [List.getElem_append_left ha1, List.getElem_append_left (by omega)]
        exact hstep a ha1
      · have haEq : a = p.varSets.length - 1 := by omega
        rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
        simp only [show a + 1 - p.varSets.length = 0 by omega, List.getElem_singleton]
        have : p.varSets[a]'(by omega) = formulaVars (args j) := by
          convert hlast using 2
        rw [this]
        exact hcent.1

/-- Greedy chain extraction from a central path's variable-set list `L`. -/
private theorem extract_doubling_chain {n : ℕ} (hn : 64 ≤ n) (L : List (Finset (Fin n)))
    (hlen : 0 < L.length)
    (hhead : (L[0]'hlen).card ≤ 1)
    (hlast : (L[L.length - 1]'(by omega)).card = n)
    (hmono : ∀ i j : ℕ, (hi : i ≤ j) → (hj : j < L.length) →
      L[i]'(Nat.lt_of_le_of_lt hi hj) ⊆ L[j]'hj)
    (hstep : ∀ i : ℕ, (hi : i + 1 < L.length) →
      (L[i + 1]'hi).card ≤ 2 * (L[i]'(by omega)).card) :
    ∃ (l : ℕ) (hl : 1 ≤ l) (Xs : Fin l → Finset (Fin n)),
      (∀ i, Xs i ∈ L) ∧
      (∀ i j : Fin l, i ≤ j → Xs i ⊆ Xs j) ∧
      Real.sqrt n ≤ (Xs ⟨0, by omega⟩).card ∧
      (∀ i : Fin l, (hi : i.1 + 1 < l) → 2 * (Xs i).card ≤ (Xs ⟨i.1 + 1, hi⟩).card) ∧
      (∀ i : Fin l, 4 * (Xs i).card ≤ n) ∧
      (n : ℝ) / 32 ≤ (4 : ℝ) ^ (l - 1) * Real.sqrt n := by
  classical
  -- Step 1: First index `r₀` with `√n ≤ (L[r₀]).card`
  have hex0 : ∃ r : ℕ, ∃ hr : r < L.length, Real.sqrt n ≤ (L[r]'hr).card := by
    refine ⟨L.length - 1, by omega, ?_⟩
    rw [hlast]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  let r₀ := Nat.find hex0
  have hr₀_spec := Nat.find_spec hex0
  obtain ⟨hr₀_lt, hr₀_ge⟩ := hr₀_spec
  have hr₀_pos : 0 < r₀ := by
    by_contra h
    have h0 : r₀ = 0 := by omega
    have hEq0 : L[0]'hlen = L[r₀]'hr₀_lt := by congr 1; exact h0.symm
    have : Real.sqrt n ≤ ((L[0]'hlen).card : ℝ) := by rw [hEq0]; exact hr₀_ge
    have h1 : ((L[0]'hlen).card : ℝ) ≤ 1 := by exact_mod_cast hhead
    have h2 : (8 : ℝ) ≤ Real.sqrt n := by
      have : (64 : ℝ) ≤ n := by exact_mod_cast hn
      exact Real.le_sqrt_of_sq_le (by linarith)
    linarith
  have hr₀_lt_two_sqrt : ((L[r₀]'hr₀_lt).card : ℝ) < 2 * Real.sqrt n := by
    have hprev : ¬ ∃ hr : r₀ - 1 < L.length, Real.sqrt n ≤ (L[r₀ - 1]'hr).card :=
      Nat.find_min hex0 (by omega)
    have hprev_lt : ((L[r₀ - 1]'(by omega)).card : ℝ) < Real.sqrt n := by
      by_contra hge
      exact hprev ⟨by omega, not_lt.mp hge⟩
    have hst := hstep (r₀ - 1) (by omega)
    have hst' : ((L[r₀]'hr₀_lt).card : ℝ) ≤ 2 * ((L[r₀ - 1]'(by omega)).card : ℝ) := by
      have : L[(r₀ - 1) + 1]'(by omega) = L[r₀]'hr₀_lt := by congr 1; omega
      rw [← this]; exact_mod_cast hst
    linarith
  have hr₀_le_n4 : 4 * (L[r₀]'hr₀_lt).card ≤ n := by
    have hn64 : (64 : ℝ) ≤ n := by exact_mod_cast hn
    have hsqrt : 8 * Real.sqrt n ≤ n := by
      have h1 : (8 : ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by linarith)
      have h2 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by positivity)
      nlinarith
    have : (4 * (L[r₀]'hr₀_lt).card : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  -- Step 2: Build maximal doubling index sequence starting from `r₀` by strong induction on
  -- remaining indices
  have hbuild : ∀ rem : ℕ, ∀ r : ℕ, (hr : r < L.length) →
      L.length - r = rem →
      Real.sqrt n ≤ (L[r]'hr).card →
      4 * (L[r]'hr).card ≤ n →
      ∃ (l : ℕ) (hl : 1 ≤ l) (idx : Fin l → ℕ) (hidx_lt : ∀ i, idx i < L.length),
        idx ⟨0, by omega⟩ = r ∧
        (∀ i j : Fin l, i ≤ j → idx i ≤ idx j) ∧
        (∀ i : Fin l, (hi : i.1 + 1 < l) →
          2 * (L[idx i]'(hidx_lt i)).card ≤ (L[idx ⟨i.1 + 1, hi⟩]'(hidx_lt _)).card) ∧
        (∀ i : Fin l, 4 * (L[idx i]'(hidx_lt i)).card ≤ n) ∧
        (n : ℝ) < 16 * (4 : ℝ) ^ (l - 1) * ((L[r]'hr).card : ℝ) := by
    intro rem
    induction rem using Nat.strong_induction_on with
    | _ rem ih =>
      intro r hr hrem hr_ge hr_hi
      by_cases hnext : ∃ r' : ℕ, ∃ hr' : r' < L.length,
          r < r' ∧ 2 * (L[r]'hr).card ≤ (L[r']'hr').card ∧ 4 * (L[r']'hr').card ≤ n
      · set r' := Nat.find hnext
        obtain ⟨hr'_lt, hr_lt_r', hr'_2, hr'_4⟩ :
            ∃ hr' : r' < L.length,
              r < r' ∧ 2 * (L[r]'hr).card ≤ (L[r']'hr').card ∧ 4 * (L[r']'hr').card ≤ n :=
          Nat.find_spec hnext
        have hr'_upper : (L[r']'hr'_lt).card < 4 * (L[r]'hr).card := by
          by_cases hprev_eq : r' - 1 = r
          · have hst := hstep r (by omega)
            have : L[r + 1]'(by omega) = L[r']'hr'_lt := by congr 1; omega
            rw [← this]
            have hr_pos : 0 < (L[r]'hr).card := by
              have : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
              have : (0 : ℝ) < ((L[r]'hr).card : ℝ) := lt_of_lt_of_le this hr_ge
              exact_mod_cast this
            omega
          · have hprev_not := Nat.find_min hnext (m := r' - 1) (by omega)
            have hprev_card : (L[r' - 1]'(by omega)).card < 2 * (L[r]'hr).card := by
              by_contra hge
              apply hprev_not
              refine ⟨by omega, by omega, not_lt.mp hge, ?_⟩
              have hsub : L[r' - 1]'(by omega) ⊆ L[r']'hr'_lt := hmono (r' - 1) r' (by omega) hr'_lt
              have := Finset.card_le_card hsub
              omega
            have hst := hstep (r' - 1) (by omega)
            have : L[(r' - 1) + 1]'(by omega) = L[r']'hr'_lt := by congr 1; omega
            rw [← this]
            omega
        have hr'_ge : Real.sqrt n ≤ (L[r']'hr'_lt).card :=
          hr_ge.trans (by exact_mod_cast (by omega : (L[r]'hr).card ≤ (L[r']'hr'_lt).card))
        obtain ⟨l', hl', idx', hidx'_lt, hidx'_0, hidx'_mono, hidx'_step, hidx'_hi, hbound'⟩ :=
          ih (L.length - r') (by omega) r' hr'_lt rfl hr'_ge hr'_4
        let idxNew : Fin (l' + 1) → ℕ := Fin.cons r idx'
        have hidxNew_lt : ∀ i : Fin (l' + 1), idxNew i < L.length := fun i =>
          Fin.cases hr hidx'_lt i
        refine ⟨l' + 1, by omega, idxNew, hidxNew_lt, by simp [idxNew], ?_, ?_, ?_, ?_⟩
        · intro i j
          refine Fin.cases ?_ (fun i' => ?_) i
          · refine Fin.cases (fun _ => le_rfl) (fun j' _ => ?_) j
            simp only [idxNew, Fin.cons_zero, Fin.cons_succ]
            have := hidx'_mono ⟨0, by omega⟩ j' (Fin.mk_le_mk.mpr (Nat.zero_le _))
            rw [hidx'_0] at this; omega
          · refine Fin.cases (fun h => by simp at h) (fun j' h => ?_) j
            exact hidx'_mono i' j' (Fin.succ_le_succ_iff.mp h)
        · intro i
          refine Fin.cases (fun hi => ?_) (fun i' hi => ?_) i
          · have hIdx0 : idxNew 0 = r := by simp [idxNew]
            have hIdx1 : idxNew ⟨(0 : Fin (l' + 1)).1 + 1, hi⟩ = r' := by
              have hEq : (⟨(0 : Fin (l' + 1)).1 + 1, hi⟩ : Fin (l' + 1)) =
                  Fin.succ ⟨0, by omega⟩ := rfl
              rw [hEq]
              dsimp only [idxNew]
              rw [Fin.cons_succ, hidx'_0]
            have hL0 : L[idxNew 0]'(hidxNew_lt 0) = L[r]'hr := by congr 1
            have hL1 : L[idxNew ⟨(0 : Fin (l' + 1)).1 + 1, hi⟩]'(hidxNew_lt _) =
                L[r']'hr'_lt := by congr 1
            rw [hL0, hL1]
            exact hr'_2
          · have hi' : i'.1 + 1 < l' := by
              have hval : (Fin.succ i').1 = i'.1 + 1 := Fin.val_succ i'
              omega
            have hIdx0 : idxNew i'.succ = idx' i' := by simp [idxNew]
            have hIdx1 : idxNew ⟨(Fin.succ i').1 + 1, hi⟩ = idx' ⟨i'.1 + 1, hi'⟩ := by
              have hEq : (⟨(Fin.succ i').1 + 1, hi⟩ : Fin (l' + 1)) =
                  Fin.succ ⟨i'.1 + 1, hi'⟩ := rfl
              rw [hEq]
              dsimp only [idxNew]
              rw [Fin.cons_succ]
            have hL0 : L[idxNew i'.succ]'(hidxNew_lt i'.succ) = L[idx' i']'(hidx'_lt i') := by
              congr 1
            have hL1 : L[idxNew ⟨(Fin.succ i').1 + 1, hi⟩]'(hidxNew_lt _) =
                L[idx' ⟨i'.1 + 1, hi'⟩]'(hidx'_lt _) := by congr 1
            rw [hL0, hL1]
            exact hidx'_step i' hi'
        · intro i
          refine Fin.cases hr_hi hidx'_hi i
        · have hR : ((L[r']'hr'_lt).card : ℝ) ≤ 4 * ((L[r]'hr).card : ℝ) := by
            exact_mod_cast le_of_lt hr'_upper
          have hpow : (4 : ℝ) ^ (l' + 1 - 1) = (4 : ℝ) ^ (l' - 1) * 4 := by
            have : l' + 1 - 1 = (l' - 1) + 1 := by omega
            rw [this, pow_succ]
          rw [hpow]
          have h1 : 16 * (4 : ℝ) ^ (l' - 1) * ((L[r']'hr'_lt).card : ℝ) ≤
              16 * ((4 : ℝ) ^ (l' - 1) * 4) * ((L[r]'hr).card : ℝ) := by
            have : 0 ≤ 16 * (4 : ℝ) ^ (l' - 1) := by positivity
            nlinarith
          exact lt_of_lt_of_le hbound' h1
      · -- No further valid doubling step: `n < 16 * (L[r]).card`
        have hex_big : ∃ r' : ℕ, ∃ hr' : r' < L.length,
            r < r' ∧ 2 * (L[r]'hr).card ≤ (L[r']'hr').card := by
          refine ⟨L.length - 1, by omega, ?_, ?_⟩
          · by_contra hge
            have hEq : r = L.length - 1 := by omega
            have hLr : L[r]'hr = L[L.length - 1]'(by omega) := by congr 1
            have : (L[r]'hr).card = n := by rw [hLr, hlast]
            omega
          · rw [hlast]; omega
        let rStar := Nat.find hex_big
        obtain ⟨hrS_lt, hr_lt_rS, hrS_2⟩ := Nat.find_spec hex_big
        have hrS_gt_n4 : n < 4 * (L[rStar]'hrS_lt).card := by
          by_contra hle
          exact hnext ⟨rStar, hrS_lt, hr_lt_rS, hrS_2, not_lt.mp hle⟩
        have hrS_lt_4r : (L[rStar]'hrS_lt).card < 4 * (L[r]'hr).card := by
          by_cases hprev_eq : rStar - 1 = r
          · have hst := hstep r (by omega)
            have : L[r + 1]'(by omega) = L[rStar]'hrS_lt := by congr 1; omega
            rw [← this]
            have hr_pos : 0 < (L[r]'hr).card := by
              have : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
              have : (0 : ℝ) < ((L[r]'hr).card : ℝ) := lt_of_lt_of_le this hr_ge
              exact_mod_cast this
            omega
          · have hprev_not := Nat.find_min hex_big (m := rStar - 1) (by omega)
            have hprev_card : (L[rStar - 1]'(by omega)).card < 2 * (L[r]'hr).card := by
              by_contra hge
              exact hprev_not ⟨by omega, by omega, not_lt.mp hge⟩
            have hst := hstep (rStar - 1) (by omega)
            have : L[(rStar - 1) + 1]'(by omega) = L[rStar]'hrS_lt := by congr 1; omega
            rw [← this]
            omega
        have hn_lt : n < 16 * (L[r]'hr).card := by omega
        refine ⟨1, le_rfl, fun _ => r, fun _ => hr, rfl, fun _ _ _ => le_rfl,
          fun i hi => by omega, fun _ => hr_hi, ?_⟩
        simp only [Nat.sub_self, pow_zero, mul_one]
        exact_mod_cast hn_lt
  obtain ⟨l, hl, idx, hidx_lt, hidx_0, hidx_mono, hidx_step, hidx_hi, hbound⟩ :=
    hbuild (L.length - r₀) r₀ hr₀_lt rfl hr₀_ge hr₀_le_n4
  refine ⟨l, hl, fun i => L[idx i]'(hidx_lt i), fun i => List.getElem_mem (hidx_lt i),
    fun i j hij => hmono (idx i) (idx j) (hidx_mono i j hij) (hidx_lt j), ?_, ?_, hidx_hi, ?_⟩
  · simpa [hidx_0] using hr₀_ge
  · intro i hi; exact hidx_step i hi
  · have h1 : (n : ℝ) < 16 * (4 : ℝ) ^ (l - 1) * (2 * Real.sqrt n) := by
      have : 0 < 16 * (4 : ℝ) ^ (l - 1) := by positivity
      exact lt_of_lt_of_le hbound
        (mul_le_mul_of_nonneg_left (le_of_lt hr₀_lt_two_sqrt) (le_of_lt this))
    linarith

/-- Elementary log-to-step-count bound: if `n / 32 ≤ 4^(l - 1) * √n` and `2^32 ≤ n`, then
`(1 / 8) * Real.log n ≤ l - 1`. -/
private theorem log_div_eight_le_sub_one {n l : ℕ} (hn : 2 ^ 32 ≤ n) (_hl : 1 ≤ l)
    (hbound : (n : ℝ) / 32 ≤ (4 : ℝ) ^ (l - 1) * Real.sqrt n) :
    (1 / 8 : ℝ) * Real.log n ≤ ((l - 1 : ℕ) : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsqrt_pos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have h1 : Real.sqrt n / 32 ≤ (4 : ℝ) ^ (l - 1) := by
    have hmul : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by positivity)
    nlinarith
  have hlog := Real.log_le_log (by positivity) h1
  rw [Real.log_div (ne_of_gt hsqrt_pos) (by norm_num), Real.log_sqrt (by positivity),
    Real.log_pow] at hlog
  have hlog32 : Real.log 32 ≤ (1 / 4 : ℝ) * Real.log n := by
    have h32_4 : (32 : ℝ) ^ (4 : ℕ) ≤ (n : ℝ) := by
      have : 32 ^ 4 ≤ n := by
        have : 32 ^ 4 = 2 ^ 20 := by norm_num
        have : 2 ^ 20 ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      exact_mod_cast this
    have := Real.log_le_log (by positivity) h32_4
    rw [Real.log_pow] at this
    push_cast at this; linarith
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      calc (4 : ℝ) = 2 * 2 := by norm_num
        _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul he he (by positivity) (by positivity)
        _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by positivity) h4
      _ = 2 := Real.log_exp 2
  have hlm : (0 : ℝ) ≤ ((l - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- **Claim 4.2**: Let `n = 2 * m ≥ 2 ^ 128`, let `Φ` be a syntactic multilinear formula on
`Fin (2 * m)` in which every variable occurs, and let `γ : LeafPath Φ` be a central path.
Then `Pr_A[γ is not n^(1/8)-unbalanced in Φ_A] ≤ n ^ (-(1/128) * log n)`. -/
theorem claim_4_2 {m : ℕ} (hm : 2 ^ 127 ≤ m)
    {Φ : Formula (arithSignature F) (2 * m)}
    (hvars : formulaVars Φ = Finset.univ)
    (p : LeafPath Φ) (hcent : p.IsCentral) :
    probEvent m (fun A => ¬ (p.rename (A.trans (sumToFin2 m))).HasUnbalanced m
        (((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 8))) ≤
      ((2 * m : ℕ) : ℝ) ^ (-(1 / 128 : ℝ) * Real.log (2 * m : ℕ)) := by
  classical
  let n := 2 * m
  have hn128 : 2 ^ 128 ≤ n := by omega
  have hn64 : 64 ≤ n := by
    have : 64 ≤ 2 ^ 128 := by norm_num
    omega
  have hn32 : 2 ^ 32 ≤ n := by
    have : 2 ^ 32 ≤ 2 ^ 128 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hm1 : 1 ≤ m := by omega
  obtain ⟨hlen, hhead, hlast, hmono, hstep⟩ := varSets_props p hcent
  have hlast_card : (p.varSets[p.varSets.length - 1]'(by omega)).card = n := by
    rw [hlast, hvars]; simp [n]
  obtain ⟨l, hl, Xs, hmem, hXmono, hX0, hXstep, hXhi, hXbound⟩ :=
    extract_doubling_chain hn64 p.varSets hlen hhead hlast_card hmono hstep
  let k : ℝ := (n : ℝ) ^ ((1 : ℝ) / 8)
  have hk1 : 1 ≤ k := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by positivity)
  have hmono_ev : probEvent m (fun A => ¬ (p.rename (A.trans (sumToFin2 m))).HasUnbalanced m k) ≤
      probEvent m (fun A => ∀ i : Fin l,
        |2 * ((leftSet A ∩ Xs i).card : ℝ) - ((Xs i).card : ℝ)| < 2 * k) :=
    probEvent_mono fun A hA i =>
      not_hasUnbalanced_implies_forall_varSets A hA (Xs i) (hmem i)
  have hchain := prob_chain_all_balanced_le hm1 hl Xs hXmono hX0 hXstep hXhi hk1
  have hfactor : 126 * k / (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (n : ℝ) ^ (-(1 / 16 : ℝ)) := by
    have hn_pos : (0 : ℝ) < n := by positivity
    have h126 : (126 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 16) := by
      have h126_16 : (126 : ℝ) ^ (16 : ℝ) ≤ (n : ℝ) := by
        have hnat : (126 : ℕ) ^ 16 ≤ 2 ^ 128 := by norm_num
        have hnat' : (126 : ℕ) ^ 16 ≤ n := le_trans hnat hn128
        exact_mod_cast hnat'
      calc (126 : ℝ) = ((126 : ℝ) ^ (16 : ℝ)) ^ ((1 : ℝ) / 16) := by
            rw [← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 16) := Real.rpow_le_rpow (by positivity) h126_16 (by positivity)
    have hsimp : (n : ℝ) ^ ((1 : ℝ) / 16) * k / (n : ℝ) ^ ((1 : ℝ) / 4) =
        (n : ℝ) ^ (-(1 / 16 : ℝ)) := by
      dsimp [k]
      rw [← Real.rpow_add hn_pos, ← Real.rpow_sub hn_pos]
      congr 1; norm_num
    rw [← hsimp]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h126 (by positivity))
      (by positivity)
  have hl_log := log_div_eight_le_sub_one hn32 hl hXbound
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < n := by positivity
  calc probEvent m (fun A => ¬ (p.rename (A.trans (sumToFin2 m))).HasUnbalanced m k)
      ≤ (126 * k / (n : ℝ) ^ ((1 : ℝ) / 4)) ^ (l - 1) := hmono_ev.trans hchain
    _ ≤ ((n : ℝ) ^ (-(1 / 16 : ℝ))) ^ (l - 1) :=
        pow_le_pow_left₀ (by positivity) hfactor (l - 1)
    _ = (n : ℝ) ^ (-(1 / 16 : ℝ) * ((l - 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    _ ≤ (n : ℝ) ^ (-(1 / 128 : ℝ) * Real.log n) := by
        refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
        linarith

/-- Enumerating `LeafPath Φ` as a `Fintype` of cardinality at most `Φ.nodeCount`. -/
private def leafPathEquivFin {n : ℕ} :
    (Φ : Formula (arithSignature F) n) → Σ k : ℕ, (LeafPath Φ ≃ Fin k) ×' (k ≤ Φ.nodeCount)
  | .input i =>
    ⟨1, { toFun := fun _ => 0
          invFun := fun _ => .leafInput i
          left_inv := fun p => by cases p; rfl
          right_inv := fun x => Fin.ext (by omega) }, le_rfl⟩
  | .gate (.const c) args =>
    ⟨1, { toFun := fun _ => 0
          invFun := fun _ => .leafConst c args
          left_inv := fun p => by cases p; rfl
          right_inv := fun x => Fin.ext (by omega) }, by simp⟩
  | .gate .add args =>
    let ⟨k₀, e₀, h₀⟩ := leafPathEquivFin (args 0)
    let ⟨k₁, e₁, h₁⟩ := leafPathEquivFin (args 1)
    let split : LeafPath (.gate .add args) ≃ LeafPath (args 0) ⊕ LeafPath (args 1) :=
      { toFun := fun p => match p with
          | .stepAdd _ 0 q => .inl q
          | .stepAdd _ 1 q => .inr q
        invFun := Sum.elim (.stepAdd args 0) (.stepAdd args 1)
        left_inv := fun p => by cases p with | stepAdd _ j q => fin_cases j <;> rfl
        right_inv := fun x => by rcases x with q | q <;> rfl }
    ⟨k₀ + k₁, (split.trans (Equiv.sumCongr e₀ e₁)).trans finSumFinEquiv,
      by simp [Fin.sum_univ_two]; omega⟩
  | .gate .mul args =>
    let ⟨k₀, e₀, h₀⟩ := leafPathEquivFin (args 0)
    let ⟨k₁, e₁, h₁⟩ := leafPathEquivFin (args 1)
    let split : LeafPath (.gate .mul args) ≃ LeafPath (args 0) ⊕ LeafPath (args 1) :=
      { toFun := fun p => match p with
          | .stepMul _ 0 q => .inl q
          | .stepMul _ 1 q => .inr q
        invFun := Sum.elim (.stepMul args 0) (.stepMul args 1)
        left_inv := fun p => by cases p with | stepMul _ j q => fin_cases j <;> rfl
        right_inv := fun x => by rcases x with q | q <;> rfl }
    ⟨k₀ + k₁, (split.trans (Equiv.sumCongr e₀ e₁)).trans finSumFinEquiv,
      by simp [Fin.sum_univ_two]; omega⟩

/-- **Lemma 3.4**: Let `n = 2 * m ≥ 2 ^ 128`. Let `Φ` be a syntactic multilinear formula on
`Fin (2 * m)` in which every variable occurs, with `|Φ| ≤ n ^ (10⁻⁶ * log n)`. Then for a random
partition `A`, with probability at least `1 - n ^ (-(1/256) * log n)`, the formula `Φ_A` is
`n^(1/8)`-weak. -/
theorem lemma_3_4 {m : ℕ} (hm : 2 ^ 127 ≤ m)
    {Φ : Formula (arithSignature F) (2 * m)}
    (hvars : formulaVars Φ = Finset.univ)
    (hsize : (Φ.nodeCount : ℝ) ≤
      ((2 * m : ℕ) : ℝ) ^ ((1e-6 : ℝ) * Real.log (2 * m : ℕ))) :
    1 - ((2 * m : ℕ) : ℝ) ^ (-(1 / 256 : ℝ) * Real.log (2 * m : ℕ)) ≤
      probEvent m (fun A =>
        FormulaIsWeak m (((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 8)) (applyPartitionFormula A Φ)) := by
  classical
  let n := 2 * m
  let k : ℝ := (n : ℝ) ^ ((1 : ℝ) / 8)
  have hcomp := probEvent_not m (fun A => FormulaIsWeak m k (applyPartitionFormula A Φ))
  suffices hbad :
      probEvent m (fun A => ¬ FormulaIsWeak m k (applyPartitionFormula A Φ)) ≤
        (n : ℝ) ^ (-(1 / 256 : ℝ) * Real.log n) by
    linarith
  obtain ⟨numP, eP, hnumP⟩ := leafPathEquivFin Φ
  have hbad_sub :
      (Finset.univ.filter fun A : VarPartition m =>
          ¬ FormulaIsWeak m k (applyPartitionFormula A Φ)) ⊆
        (Finset.univ : Finset (Fin numP)).biUnion fun j =>
          if (eP.symm j).IsCentral then
            Finset.univ.filter fun A : VarPartition m =>
              ¬ ((eP.symm j).rename (A.trans (sumToFin2 m))).HasUnbalanced m k
          else ∅ := by
    intro A hA
    have hnot : ¬ FormulaIsWeak m k (applyPartitionFormula A Φ) := (Finset.mem_filter.mp hA).2
    obtain ⟨p', hp'_cent, hp'_not⟩ := exists_central_not_hasUnbalanced_of_not_weak hnot
    let p : LeafPath Φ := (LeafPath.renameEquiv (A.trans (sumToFin2 m)) Φ).symm p'
    have hp_eq : p.rename (A.trans (sumToFin2 m)) = p' :=
      (LeafPath.renameEquiv (A.trans (sumToFin2 m)) Φ).apply_symm_apply p'
    have hp_cent : p.IsCentral :=
      (LeafPath.isCentral_rename (A.trans (sumToFin2 m)) p).mp (hp_eq ▸ hp'_cent)
    refine Finset.mem_biUnion.mpr ⟨eP p, Finset.mem_univ _, ?_⟩
    simp only [Equiv.symm_apply_apply, hp_cent, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
      true_and, hp_eq]
    exact hp'_not
  have hcard_union :
      ((Finset.univ.filter fun A : VarPartition m =>
          ¬ FormulaIsWeak m k (applyPartitionFormula A Φ)).card : ℝ) ≤
        ∑ j : Fin numP,
          (if (eP.symm j).IsCentral then
            ((Finset.univ.filter fun A : VarPartition m =>
              ¬ ((eP.symm j).rename (A.trans (sumToFin2 m))).HasUnbalanced m k).card : ℝ)
          else 0) := by
    have h1 := (Finset.card_le_card hbad_sub).trans Finset.card_biUnion_le
    have h1R : ((Finset.univ.filter fun A : VarPartition m =>
          ¬ FormulaIsWeak m k (applyPartitionFormula A Φ)).card : ℝ) ≤
        ∑ j : Fin numP,
          ((if (eP.symm j).IsCentral then
            Finset.univ.filter fun A : VarPartition m =>
              ¬ ((eP.symm j).rename (A.trans (sumToFin2 m))).HasUnbalanced m k
          else ∅).card : ℝ) := by exact_mod_cast h1
    refine h1R.trans_eq (Finset.sum_congr rfl fun j _ => ?_)
    split_ifs <;> simp
  have hprob_sum :
      probEvent m (fun A => ¬ FormulaIsWeak m k (applyPartitionFormula A Φ)) ≤
        ∑ j : Fin numP,
          if (eP.symm j).IsCentral then
            probEvent m (fun A =>
              ¬ ((eP.symm j).rename (A.trans (sumToFin2 m))).HasUnbalanced m k)
          else 0 := by
    rw [probEvent_eq_card_div]
    have hden_nn : (0 : ℝ) ≤ (Fintype.card (VarPartition m) : ℝ) := Nat.cast_nonneg _
    calc _ ≤ (∑ j : Fin numP,
              if (eP.symm j).IsCentral then
                ((Finset.univ.filter fun A : VarPartition m =>
                  ¬ ((eP.symm j).rename (A.trans (sumToFin2 m))).HasUnbalanced m k).card : ℝ)
              else 0) / (Fintype.card (VarPartition m) : ℝ) :=
            div_le_div_of_nonneg_right hcard_union hden_nn
      _ = _ := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs
          · rw [probEvent_eq_card_div]
          · simp
  have hterm_le : ∀ j : Fin numP,
      (if (eP.symm j).IsCentral then
        probEvent m (fun A =>
          ¬ ((eP.symm j).rename (A.trans (sumToFin2 m))).HasUnbalanced m k)
      else 0) ≤ (n : ℝ) ^ (-(1 / 128 : ℝ) * Real.log n) := by
    intro j
    split_ifs with hc
    · exact claim_4_2 hm hvars (eP.symm j) hc
    · positivity
  have hnumP_R : (numP : ℝ) ≤ (Φ.nodeCount : ℝ) := by exact_mod_cast hnumP
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg hn_ge1
  calc probEvent m (fun A => ¬ FormulaIsWeak m k (applyPartitionFormula A Φ))
      ≤ ∑ _j : Fin numP, (n : ℝ) ^ (-(1 / 128 : ℝ) * Real.log n) :=
          hprob_sum.trans (Finset.sum_le_sum fun j _ => hterm_le j)
    _ = (numP : ℝ) * (n : ℝ) ^ (-(1 / 128 : ℝ) * Real.log n) := by simp
    _ ≤ (Φ.nodeCount : ℝ) * (n : ℝ) ^ (-(1 / 128 : ℝ) * Real.log n) :=
        mul_le_mul_of_nonneg_right hnumP_R (by positivity)
    _ ≤ (n : ℝ) ^ ((1e-6 : ℝ) * Real.log n) * (n : ℝ) ^ (-(1 / 128 : ℝ) * Real.log n) :=
        mul_le_mul_of_nonneg_right hsize (by positivity)
    _ = (n : ℝ) ^ (((1e-6 : ℝ) - 1 / 128) * Real.log n) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
    _ ≤ (n : ℝ) ^ (-(1 / 256 : ℝ) * Real.log n) := by
        refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
        nlinarith

end Claim4_2AndLemma3_4

end Papers.toc_v002a006
