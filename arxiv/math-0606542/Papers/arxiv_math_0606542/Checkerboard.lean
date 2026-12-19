module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dror Bar-Natan and Kim Morrison,
   "The Karoubi envelope and Lee's degeneration of Khovanov homology",
   arXiv:math/0606542 (v4), https://arxiv.org/abs/math/0606542. Original paper copyright (c)
   2006 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_math_0606542.Planarity

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases
import TauCeti.GroupTheory.Perm.Splice
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Checkerboard 2-Colourability of Planar Even-Degree Ribbon Graphs

This module proves that every planar ribbon graph `(σ₀, σ₁)` whose edge involution `σ₁` is
fixed-point-free and whose vertex cycles `σ₀` all have even length admits a checkerboard
2-colouring (`exists_bipartite_coloring_of_isPlanarPair`), and deduces normalized checkerboard
colourability for every planar tangle and planar wiring diagram
(`exists_checkerboard_of_isPlanarWiring`), together with uniqueness on each connected component
(`eq_checkerboard_of_mem_monodromyOrbit`).
-/

public section

namespace Papers.arxiv_math_0606542

open Equiv Equiv.Perm TauCeti

private theorem ne_self_of_even_minimalPeriod {α : Type*} {σ : Perm α}
    (heven : ∀ x, Even (Function.minimalPeriod σ x)) (x : α) : σ x ≠ x := by
  intro h
  have h1 : Function.minimalPeriod σ x = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.mpr h
  rcases heven x with ⟨k, hk⟩
  omega

private theorem col_iterate_of_flip {α : Type*} {f : α → α} {col : α → Bool}
    (hflip : ∀ x, col (f x) = !col x) (n : ℕ) (x : α) :
    col ((f^[n]) x) = if n % 2 = 0 then col x else !col x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', hflip, ih]
    split_ifs with h1 h2 h2 <;> simp_all <;> omega

/-! ### Shared Edge-Deletion Restriction -/

private def cbEdgeExt {α : Type*} [DecidableEq α] (σ₁ : Perm α) (a b : α) : Perm α :=
  σ₁ * Equiv.swap a b

private theorem cb_edgeExt_a {α : Type*} [DecidableEq α] {σ₁ : Perm α} {a b : α}
    (hσ₁b : σ₁ b = a) : cbEdgeExt σ₁ a b a = a := by
  simp [cbEdgeExt, hσ₁b]

private theorem cb_edgeExt_b {α : Type*} [DecidableEq α] {σ₁ : Perm α} {a b : α}
    (hσ₁a : σ₁ a = b) : cbEdgeExt σ₁ a b b = b := by
  simp [cbEdgeExt, hσ₁a]

private theorem cb_edgeExt_other {α : Type*} [DecidableEq α] (σ₁ : Perm α) {a b x : α}
    (hxa : x ≠ a) (hxb : x ≠ b) : cbEdgeExt σ₁ a b x = σ₁ x := by
  simp [cbEdgeExt, Equiv.swap_apply_of_ne_of_ne hxa hxb]

private def cbEdgeTau {α : Type*} [DecidableEq α] (σ₁ : Perm α) (a : α)
    (hσ₁_inv : ∀ x, σ₁ (σ₁ x) = x) : Perm {x : α // x ≠ a ∧ x ≠ σ₁ a} :=
  restrictTwoFixed (cbEdgeExt σ₁ a (σ₁ a)) (cb_edgeExt_a (hσ₁_inv a)) (cb_edgeExt_b rfl)

private theorem cb_edgeTau_apply_val {α : Type*} [DecidableEq α] (σ₁ : Perm α) (a : α)
    (hσ₁_inv : ∀ x, σ₁ (σ₁ x) = x) (x : {x : α // x ≠ a ∧ x ≠ σ₁ a}) :
    (cbEdgeTau σ₁ a hσ₁_inv x).val = σ₁ x.val := by
  rw [cbEdgeTau, restrictTwoFixed_apply_val, cb_edgeExt_other σ₁ x.property.left x.property.right]

private theorem cb_edgeTau_inv {α : Type*} [DecidableEq α] {σ₁ : Perm α} {a : α}
    (hσ₁_inv : ∀ x, σ₁ (σ₁ x) = x) (x : {x : α // x ≠ a ∧ x ≠ σ₁ a}) :
    cbEdgeTau σ₁ a hσ₁_inv (cbEdgeTau σ₁ a hσ₁_inv x) = x := by
  apply Subtype.ext
  rw [cb_edgeTau_apply_val, cb_edgeTau_apply_val, hσ₁_inv]

private theorem cb_edgeTau_ne {α : Type*} [DecidableEq α] {σ₁ : Perm α} {a : α}
    (hσ₁_inv : ∀ x, σ₁ (σ₁ x) = x) (hσ₁_ne : ∀ x, σ₁ x ≠ x)
    (x : {x : α // x ≠ a ∧ x ≠ σ₁ a}) : cbEdgeTau σ₁ a hσ₁_inv x ≠ x := by
  intro h
  have hv := congrArg Subtype.val h
  rw [cb_edgeTau_apply_val] at hv
  exact hσ₁_ne x.val hv

private theorem cb_edgeTau_orbitCount {α : Type*} [Finite α] [DecidableEq α]
    {σ₁ : Perm α} (a : α) (hσ₁_inv : ∀ x, σ₁ (σ₁ x) = x) (hσ₁_ne : ∀ x, σ₁ x ≠ x) :
    orbitCount (cbEdgeTau σ₁ a hσ₁_inv) + 1 = orbitCount σ₁ := by
  have hab : a ≠ σ₁ a := (hσ₁_ne a).symm
  have h1 : orbitCount (cbEdgeExt σ₁ a (σ₁ a)) = orbitCount σ₁ + 1 :=
    orbitCount_mul_swap_twoCycle hab rfl (hσ₁_inv a)
  have h2 : orbitCount (cbEdgeTau σ₁ a hσ₁_inv) + 2 = orbitCount (cbEdgeExt σ₁ a (σ₁ a)) :=
    orbitCount_restrictTwoFixed hab (cbEdgeExt σ₁ a (σ₁ a))
      (cb_edgeExt_a (hσ₁_inv a)) (cb_edgeExt_b rfl)
  omega

/-! ### Edge Contraction Step Helpers -/

private def cbContractSigma0 {α : Type*} [DecidableEq α] (σ₀ : Perm α) (a b : α) : Perm α :=
  Equiv.swap b (σ₀ b) * Equiv.swap a (σ₀ a) * Equiv.swap a b * σ₀

private theorem cb_contract_sigma0_apply {α : Type*} [DecidableEq α]
    {σ₀ : Perm α} {a b : α} (hdiff : ¬ σ₀.SameCycle a b)
    (hσ₀_even : ∀ x, Even (Function.minimalPeriod σ₀ x)) :
    cbContractSigma0 σ₀ a b a = a ∧
    cbContractSigma0 σ₀ a b b = b ∧
    cbContractSigma0 σ₀ a b (σ₀⁻¹ a) = σ₀ b ∧
    cbContractSigma0 σ₀ a b (σ₀⁻¹ b) = σ₀ a ∧
    (∀ x, x ≠ a → x ≠ b → x ≠ σ₀⁻¹ a → x ≠ σ₀⁻¹ b → cbContractSigma0 σ₀ a b x = σ₀ x) := by
  have hab : a ≠ b := fun h => hdiff (h ▸ SameCycle.refl σ₀ a)
  have ha_ne : σ₀ a ≠ a := ne_self_of_even_minimalPeriod hσ₀_even a
  have hb_ne : σ₀ b ≠ b := ne_self_of_even_minimalPeriod hσ₀_even b
  have ha_ne_b : σ₀ a ≠ b := fun h => hdiff ⟨1, by simpa using h⟩
  have hb_ne_a : σ₀ b ≠ a := fun h => hdiff (SameCycle.symm ⟨1, by simpa using h⟩)
  have hsa_ne_sb : σ₀ a ≠ σ₀ b := fun h => hab (σ₀.injective h)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [cbContractSigma0, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne ha_ne ha_ne_b,
      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab hb_ne_a.symm]
  · simp only [cbContractSigma0, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hb_ne_a hb_ne,
      Equiv.swap_apply_of_ne_of_ne hb_ne_a hsa_ne_sb.symm, Equiv.swap_apply_right]
  · simp only [cbContractSigma0, Perm.mul_apply, perm_apply_inv, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hab.symm ha_ne_b.symm]
  · simp only [cbContractSigma0, Perm.mul_apply, perm_apply_inv, Equiv.swap_apply_right,
      Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ha_ne_b hsa_ne_sb]
  · intro x hxa hxb hxia hxib
    have h1 : σ₀ x ≠ a := fun h => hxia (σ₀.injective (by rw [perm_apply_inv]; exact h))
    have h2 : σ₀ x ≠ b := fun h => hxib (σ₀.injective (by rw [perm_apply_inv]; exact h))
    have h3 : σ₀ x ≠ σ₀ a := fun h => hxa (σ₀.injective h)
    have h4 : σ₀ x ≠ σ₀ b := fun h => hxb (σ₀.injective h)
    simp only [cbContractSigma0, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2,
      Equiv.swap_apply_of_ne_of_ne h1 h3, Equiv.swap_apply_of_ne_of_ne h2 h4]

private theorem cb_contract_orbitCounts {α : Type*} [Finite α] [DecidableEq α]
    {σ₀ σ₁ : Perm α} {a : α} (hσ₁_inv : ∀ x, σ₁ (σ₁ x) = x) (hσ₁_ne : ∀ x, σ₁ x ≠ x)
    (hσ₀_even : ∀ x, Even (Function.minimalPeriod σ₀ x))
    (hdiff : ¬ σ₀.SameCycle a (σ₁ a))
    (hσ₀_a : cbContractSigma0 σ₀ a (σ₁ a) a = a)
    (hσ₀_b : cbContractSigma0 σ₀ a (σ₁ a) (σ₁ a) = σ₁ a) :
    orbitCount (restrictTwoFixed (cbContractSigma0 σ₀ a (σ₁ a)) hσ₀_a hσ₀_b) + 1 =
      orbitCount σ₀ ∧
    orbitCount (cbEdgeTau σ₁ a hσ₁_inv *
      restrictTwoFixed (cbContractSigma0 σ₀ a (σ₁ a)) hσ₀_a hσ₀_b) =
      orbitCount (σ₁ * σ₀) := by
  set b := σ₁ a
  have hab : a ≠ b := (hσ₁_ne a).symm
  have hσ₁b : σ₁ b = a := hσ₁_inv a
  have ha_ne : σ₀ a ≠ a := ne_self_of_even_minimalPeriod hσ₀_even a
  have hb_ne : σ₀ b ≠ b := ne_self_of_even_minimalPeriod hσ₀_even b
  have ha_ne_b : σ₀ a ≠ b := fun h => hdiff ⟨1, by simpa using h⟩
  have hb_ne_a : σ₀ b ≠ a := fun h => hdiff (SameCycle.symm ⟨1, by simpa using h⟩)
  have hia_ne_a : σ₀⁻¹ a ≠ a := fun h => ha_ne (by
    have := congrArg σ₀ h; rw [perm_apply_inv] at this; exact this.symm)
  have hib_ne_b : σ₀⁻¹ b ≠ b := fun h => hb_ne (by
    have := congrArg σ₀ h; rw [perm_apply_inv] at this; exact this.symm)
  have hia_ne_b : σ₀⁻¹ a ≠ b := fun h => hdiff ⟨-1, by simpa using h⟩
  have hib_ne_a : σ₀⁻¹ b ≠ a := fun h => hdiff (SameCycle.symm ⟨-1, by simpa using h⟩)
  have hia_ne_ib : σ₀⁻¹ a ≠ σ₀⁻¹ b := fun h => hab (σ₀⁻¹.injective h)
  have hsa_ne_sb : σ₀ a ≠ σ₀ b := fun h => hab (σ₀.injective h)
  obtain ⟨_, _, hσ₀_ia, hσ₀_ib, hσ₀_other⟩ := cb_contract_sigma0_apply hdiff hσ₀_even
  let σ₀_ext := cbContractSigma0 σ₀ a b
  let σ₁_ext := cbEdgeExt σ₁ a b
  let ρ₁ : Perm α := Equiv.swap a b * σ₀
  have hρ₁_oc : orbitCount ρ₁ + 1 = orbitCount σ₀ :=
    orbitCount_swap_mul_add_one_of_not_sameCycle hdiff
  have hρ₁_sc : ρ₁.SameCycle a (σ₀ a) :=
    ⟨1, by simp [ρ₁, Equiv.swap_apply_of_ne_of_ne ha_ne ha_ne_b]⟩
  let ρ₂ : Perm α := Equiv.swap a (σ₀ a) * ρ₁
  have hρ₂_oc : orbitCount ρ₂ = orbitCount ρ₁ + 1 :=
    orbitCount_swap_mul_of_sameCycle ha_ne.symm hρ₁_sc
  have hρ₂_sc : ρ₂.SameCycle b (σ₀ b) := by
    refine ⟨1, ?_⟩
    have h1 : ρ₁ b = σ₀ b := by simp [ρ₁, Equiv.swap_apply_of_ne_of_ne hb_ne_a hb_ne]
    simp [ρ₂, h1, Equiv.swap_apply_of_ne_of_ne hb_ne_a hsa_ne_sb.symm]
  have hσ₀_ext_oc : orbitCount σ₀_ext = orbitCount ρ₂ + 1 := by
    have heq : σ₀_ext = Equiv.swap b (σ₀ b) * ρ₂ := by
      simp [σ₀_ext, cbContractSigma0, ρ₂, ρ₁, mul_assoc]
    rw [heq]; exact orbitCount_swap_mul_of_sameCycle hb_ne.symm hρ₂_sc
  have hτ₀_oc : orbitCount (restrictTwoFixed σ₀_ext hσ₀_a hσ₀_b) + 1 = orbitCount σ₀ := by
    have h := orbitCount_restrictTwoFixed hab σ₀_ext hσ₀_a hσ₀_b
    omega
  have hface_eq : σ₁ * σ₀ =
      (σ₁_ext * σ₀_ext) * Equiv.swap (σ₀⁻¹ a) b * Equiv.swap (σ₀⁻¹ b) a := by
    ext x
    by_cases hxa : x = a
    · subst x
      simp only [Perm.mul_apply, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hia_ne_ib.symm hib_ne_b,
        σ₀_ext, hσ₀_ib, σ₁_ext, cb_edgeExt_other σ₁ ha_ne ha_ne_b]
    · by_cases hxb : x = b
      · subst x
        simp only [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hib_ne_b.symm hab.symm,
          Equiv.swap_apply_right, σ₀_ext, hσ₀_ia, σ₁_ext, cb_edgeExt_other σ₁ hb_ne_a hb_ne]
      · by_cases hxia : x = σ₀⁻¹ a
        · subst x
          simp only [Perm.mul_apply, perm_apply_inv,
            Equiv.swap_apply_of_ne_of_ne hia_ne_ib hia_ne_a,
            Equiv.swap_apply_left, σ₀_ext, hσ₀_b, σ₁_ext,
            cb_edgeExt_b (show σ₁ a = b from rfl), b]
        · by_cases hxib : x = σ₀⁻¹ b
          · subst x
            simp only [Perm.mul_apply, perm_apply_inv, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne hia_ne_a.symm hab, σ₀_ext, hσ₀_a,
              σ₁_ext, cb_edgeExt_a hσ₁b, hσ₁b]
          · have h1 : σ₀ x ≠ a := fun h => hxia (σ₀.injective (by rw [perm_apply_inv]; exact h))
            have h2 : σ₀ x ≠ b := fun h => hxib (σ₀.injective (by rw [perm_apply_inv]; exact h))
            simp only [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxib hxa,
              Equiv.swap_apply_of_ne_of_ne hxia hxb,
              σ₀_ext, hσ₀_other x hxa hxb hxia hxib, σ₁_ext, cb_edgeExt_other σ₁ h1 h2]
  have hface_ext_a : (σ₁_ext * σ₀_ext) a = a := by
    simp [σ₀_ext, hσ₀_a, σ₁_ext, cb_edgeExt_a hσ₁b]
  have hface_ext_b : (σ₁_ext * σ₀_ext) b = b := by
    simp [σ₀_ext, hσ₀_b, σ₁_ext, cb_edgeExt_b (show σ₁ a = b from rfl)]
  have hface_mid_a : ((σ₁_ext * σ₀_ext) * Equiv.swap (σ₀⁻¹ a) b) a = a := by
    simp only [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hia_ne_a.symm hab,
      σ₀_ext, hσ₀_a, σ₁_ext, cb_edgeExt_a hσ₁b]
  have h1 := orbitCount_mul_swap_add_one hface_ext_b hia_ne_b
  have h2 : orbitCount (σ₁ * σ₀) + 1 =
      orbitCount ((σ₁_ext * σ₀_ext) * Equiv.swap (σ₀⁻¹ a) b) := by
    rw [hface_eq]; exact orbitCount_mul_swap_add_one hface_mid_a hib_ne_a
  have hτf : cbEdgeTau σ₁ a hσ₁_inv * restrictTwoFixed σ₀_ext hσ₀_a hσ₀_b =
      restrictTwoFixed (σ₁_ext * σ₀_ext) hface_ext_a hface_ext_b :=
    restrictTwoFixed_mul σ₁_ext σ₀_ext (cb_edgeExt_a hσ₁b)
      (cb_edgeExt_b (show σ₁ a = b from rfl)) hσ₀_a hσ₀_b
  have h3 := orbitCount_restrictTwoFixed hab (σ₁_ext * σ₀_ext) hface_ext_a hface_ext_b
  rw [hτf]
  exact ⟨hτ₀_oc, by omega⟩

private theorem cb_contract_step_b_eq {α : Type*} [Finite α] [DecidableEq α]
    {σ₀ : Perm α} {a b : α} (hdiff : ¬ σ₀.SameCycle a b)
    (hσ₀_even : ∀ x, Even (Function.minimalPeriod σ₀ x))
    (hσ₀_a : cbContractSigma0 σ₀ a b a = a)
    (hσ₀_b : cbContractSigma0 σ₀ a b b = b)
    (xSb xIb : {x : α // x ≠ a ∧ x ≠ b}) (hxSb : xSb.val = σ₀ b) (hxIb : xIb.val = σ₀⁻¹ b) :
    ((restrictTwoFixed (cbContractSigma0 σ₀ a b) hσ₀_a hσ₀_b)^[Function.minimalPeriod σ₀ b - 2])
      xSb = xIb := by
  set τ₀ := restrictTwoFixed (cbContractSigma0 σ₀ a b) hσ₀_a hσ₀_b
  obtain ⟨_, _, _, _, hσ₀_other⟩ := cb_contract_sigma0_apply hdiff hσ₀_even
  have hwalk_b : ∀ k : ℕ, k ≤ Function.minimalPeriod σ₀ b - 2 →
      ((τ₀^[k]) xSb).val = (σ₀^[k + 1]) b := by
    intro k hk
    induction k with
    | zero => exact hxSb
    | succ k ihk =>
      rw [Function.iterate_succ_apply']
      have hprev := ihk (by omega)
      have hne_ia : ((τ₀^[k]) xSb).val ≠ σ₀⁻¹ a := fun h => by
        rw [hprev] at h
        have h' : (σ₀^[k + 2]) b = a := by
          rw [Function.iterate_succ_apply']
          exact (congrArg σ₀ h).trans (perm_apply_inv σ₀ a)
        exact hdiff (SameCycle.symm
          ⟨((k + 2 : ℕ) : ℤ), by rw [zpow_natCast, Perm.coe_pow]; exact h'⟩)
      have hne_ib : ((τ₀^[k]) xSb).val ≠ σ₀⁻¹ b := fun h => by
        rw [hprev] at h
        have h' : (σ₀^[k + 2]) b = b := by
          rw [Function.iterate_succ_apply']
          exact (congrArg σ₀ h).trans (perm_apply_inv σ₀ b)
        have := Function.iterate_injOn_Iio_minimalPeriod
          (Set.mem_Iio.mpr (show k + 2 < Function.minimalPeriod σ₀ b by omega))
          (Set.mem_Iio.mpr (show 0 < Function.minimalPeriod σ₀ b by omega)) h'
        omega
      rw [restrictTwoFixed_apply_val,
        hσ₀_other _ ((τ₀^[k]) xSb).property.left ((τ₀^[k]) xSb).property.right hne_ia hne_ib,
        hprev, ← Function.iterate_succ_apply' σ₀]
  have hpb_ge : 2 ≤ Function.minimalPeriod σ₀ b := by
    rcases hσ₀_even b with ⟨m, hm⟩
    have hpos := Function.minimalPeriod_pos_of_mem_periodicPts (σ₀.injective.mem_periodicPts b)
    omega
  apply Subtype.ext
  rw [hwalk_b (Function.minimalPeriod σ₀ b - 2) le_rfl, hxIb]
  apply σ₀.injective
  have hstep1 : σ₀ ((σ₀^[Function.minimalPeriod σ₀ b - 2 + 1]) b) =
      (σ₀^[Function.minimalPeriod σ₀ b]) b := by
    rw [← Function.iterate_succ_apply' σ₀]; congr 1; omega
  rw [hstep1, Function.iterate_minimalPeriod, perm_apply_inv]

private theorem cb_contract_monodromy_fwd {α : Type*} [DecidableEq α]
    {σ₀ σ₁ : Perm α} {a : α} (hσ₁_inv : ∀ x, σ₁ (σ₁ x) = x)
    (hσ₀_even : ∀ x, Even (Function.minimalPeriod σ₀ x))
    (hdiff : ¬ σ₀.SameCycle a (σ₁ a))
    (hσ₀_a : cbContractSigma0 σ₀ a (σ₁ a) a = a)
    (hσ₀_b : cbContractSigma0 σ₀ a (σ₁ a) (σ₁ a) = σ₁ a) :
    ∀ g' ∈ Subgroup.closure
      ({restrictTwoFixed (cbContractSigma0 σ₀ a (σ₁ a)) hσ₀_a hσ₀_b,
        cbEdgeTau σ₁ a hσ₁_inv} : Set (Perm {x : α // x ≠ a ∧ x ≠ σ₁ a})),
      ∀ x : {x : α // x ≠ a ∧ x ≠ σ₁ a},
        (g' x).val ∈ MulAction.orbit (Subgroup.closure ({σ₀, σ₁} : Set (Perm α))) x.val := by
  set b := σ₁ a
  have hσ₁b : σ₁ b = a := hσ₁_inv a
  obtain ⟨_, _, hσ₀_ia, hσ₀_ib, hσ₀_other⟩ := cb_contract_sigma0_apply hdiff hσ₀_even
  let G := Subgroup.closure ({σ₀, σ₁} : Set (Perm α))
  have hσ₀_mem : σ₀ ∈ G := Subgroup.subset_closure (by simp)
  have hσ₁_mem : σ₁ ∈ G := Subgroup.subset_closure (by simp)
  intro g' hg'
  refine Subgroup.closure_induction
    (p := fun g' _ => ∀ x : {x : α // x ≠ a ∧ x ≠ b}, (g' x).val ∈ MulAction.orbit G x.val)
    ?_ ?_ ?_ ?_ hg'
  · intro g hg x
    rcases hg with h | h
    · rw [h, restrictTwoFixed_apply_val]
      by_cases h1 : x.val = σ₀⁻¹ a
      · rw [h1, hσ₀_ia]
        exact ⟨⟨σ₀ * σ₁ * σ₀, mul_mem (mul_mem hσ₀_mem hσ₁_mem) hσ₀_mem⟩, by
          -- unfold permutation group action on α
          change σ₀ (σ₁ (σ₀ (σ₀⁻¹ a))) = σ₀ b; rw [perm_apply_inv]⟩
      · by_cases h2 : x.val = σ₀⁻¹ b
        · rw [h2, hσ₀_ib]
          exact ⟨⟨σ₀ * σ₁ * σ₀, mul_mem (mul_mem hσ₀_mem hσ₁_mem) hσ₀_mem⟩, by
            -- unfold permutation group action on α
            change σ₀ (σ₁ (σ₀ (σ₀⁻¹ b))) = σ₀ a; rw [perm_apply_inv, hσ₁b]⟩
        · rw [hσ₀_other x.val x.property.left x.property.right h1 h2]
          exact ⟨⟨σ₀, hσ₀_mem⟩, rfl⟩
    · rw [h, cb_edgeTau_apply_val]
      exact ⟨⟨σ₁, hσ₁_mem⟩, rfl⟩
  · intro x; exact MulAction.mem_orbit_self x.val
  · intro g₁ g₂ _ _ ih₁ ih₂ x; exact MulAction.orbit_eq_iff.mpr (ih₂ x) ▸ ih₁ (g₂ x)
  · intro g _ ih x
    have h := ih (g⁻¹ x); rw [perm_apply_inv] at h; exact MulAction.mem_orbit_symm.mp h

private theorem cb_contract_monodromy_bwd {α : Type*} [Finite α] [DecidableEq α]
    {σ₀ σ₁ : Perm α} {a : α} (hσ₁_inv : ∀ x, σ₁ (σ₁ x) = x) (hσ₁_ne : ∀ x, σ₁ x ≠ x)
    (hσ₀_even : ∀ x, Even (Function.minimalPeriod σ₀ x))
    (hdiff : ¬ σ₀.SameCycle a (σ₁ a))
    (hσ₀_a : cbContractSigma0 σ₀ a (σ₁ a) a = a)
    (hσ₀_b : cbContractSigma0 σ₀ a (σ₁ a) (σ₁ a) = σ₁ a)
    (xIa xIb : {x : α // x ≠ a ∧ x ≠ σ₁ a})
    (hxIa : xIa.val = σ₀⁻¹ a) (hxIb : xIb.val = σ₀⁻¹ (σ₁ a)) :
    let π : α → {x : α // x ≠ a ∧ x ≠ σ₁ a} := fun z =>
      if hza : z = a then xIa else if hzb : z = σ₁ a then xIb else ⟨z, hza, hzb⟩
    ∀ g ∈ Subgroup.closure ({σ₀, σ₁} : Set (Perm α)), ∀ z : α,
      π (g z) ∈ MulAction.orbit
        (Subgroup.closure
          ({restrictTwoFixed (cbContractSigma0 σ₀ a (σ₁ a)) hσ₀_a hσ₀_b,
            cbEdgeTau σ₁ a hσ₁_inv} : Set (Perm {x : α // x ≠ a ∧ x ≠ σ₁ a})))
        (π z) := by
  let b := σ₁ a
  let α' := {x : α // x ≠ a ∧ x ≠ b}
  let τ₀ : Perm α' := restrictTwoFixed (cbContractSigma0 σ₀ a b) hσ₀_a hσ₀_b
  let τ₁ : Perm α' := cbEdgeTau σ₁ a hσ₁_inv
  have hba : b ≠ a := hσ₁_ne a
  have hσ₁b : σ₁ b = a := hσ₁_inv a
  have ha_ne : σ₀ a ≠ a := ne_self_of_even_minimalPeriod hσ₀_even a
  have hb_ne : σ₀ b ≠ b := ne_self_of_even_minimalPeriod hσ₀_even b
  have ha_ne_b : σ₀ a ≠ b := fun h => hdiff ⟨1, by simpa using h⟩
  have hb_ne_a : σ₀ b ≠ a := fun h => hdiff (SameCycle.symm ⟨1, by simpa using h⟩)
  obtain ⟨_, _, hσ₀_ia, hσ₀_ib, hσ₀_other⟩ := cb_contract_sigma0_apply hdiff hσ₀_even
  let G' := Subgroup.closure ({τ₀, τ₁} : Set (Perm α'))
  have hτ₀_mem : τ₀ ∈ G' := Subgroup.subset_closure (by simp)
  have hτ₁_mem : τ₁ ∈ G' := Subgroup.subset_closure (by simp)
  let xSa : α' := ⟨σ₀ a, ha_ne, ha_ne_b⟩
  let xSb : α' := ⟨σ₀ b, hb_ne_a, hb_ne⟩
  have hstep_b_eq : (τ₀^[Function.minimalPeriod σ₀ b - 2]) xSb = xIb :=
    cb_contract_step_b_eq hdiff hσ₀_even hσ₀_a hσ₀_b xSb xIb rfl hxIb
  have hxIa_Sb : xSb ∈ MulAction.orbit G' xIa :=
    ⟨⟨τ₀, hτ₀_mem⟩, Subtype.ext (by
      -- unfold permutation action on α'
      change (τ₀ xIa).val = xSb.val
      dsimp only [τ₀]; rw [restrictTwoFixed_apply_val, hxIa]; exact hσ₀_ia)⟩
  have hxIa_eq_xIb : xIb ∈ MulAction.orbit G' xIa := by
    have h2 : xIb ∈ MulAction.orbit G' xSb :=
      ⟨⟨τ₀ ^ (Function.minimalPeriod σ₀ b - 2), pow_mem hτ₀_mem _⟩, by
        -- unfold power action on α'
        change (τ₀ ^ (Function.minimalPeriod σ₀ b - 2)) xSb = xIb
        rw [Perm.coe_pow]; exact hstep_b_eq⟩
    exact MulAction.orbit_eq_iff.mpr hxIa_Sb ▸ h2
  have hxSa_eq_xIa : xSa ∈ MulAction.orbit G' xIa :=
    MulAction.orbit_eq_iff.mpr hxIa_eq_xIb ▸
      ⟨⟨τ₀, hτ₀_mem⟩, Subtype.ext (by
        -- unfold permutation action on α'
        change (τ₀ xIb).val = xSa.val
        dsimp only [τ₀]; rw [restrictTwoFixed_apply_val, hxIb]; exact hσ₀_ib)⟩
  have hia_ne_a : σ₀⁻¹ a ≠ a := hxIa ▸ xIa.property.left
  have hia_ne_b : σ₀⁻¹ a ≠ b := hxIa ▸ xIa.property.right
  have hib_ne_a : σ₀⁻¹ b ≠ a := hxIb ▸ xIb.property.left
  have hib_ne_b : σ₀⁻¹ b ≠ b := hxIb ▸ xIb.property.right
  intro π g hg
  refine Subgroup.closure_induction
    (p := fun g _ => ∀ z : α, π (g z) ∈ MulAction.orbit G' (π z)) ?_ ?_ ?_ ?_ hg
  · intro s hs z
    rcases hs with h | h
    · rw [h]
      by_cases hza : z = a
      · subst z; simp only [π, ← show b = σ₁ a from rfl, ↓reduceDIte, ha_ne, ha_ne_b]
        exact hxSa_eq_xIa
      · by_cases hzb : z = b
        · subst z; simp only [π, ← show b = σ₁ a from rfl, hba, ↓reduceDIte, hb_ne_a, hb_ne]
          exact MulAction.orbit_eq_iff.mpr (MulAction.mem_orbit_symm.mp hxIa_eq_xIb) ▸ hxIa_Sb
        · by_cases hzia : z = σ₀⁻¹ a
          · subst z
            simp only [π, ← show b = σ₁ a from rfl, hia_ne_a, hia_ne_b, perm_apply_inv, ↓reduceDIte]
            have hsub : (⟨σ₀⁻¹ a, hia_ne_a, hia_ne_b⟩ : α') = xIa := Subtype.ext hxIa.symm
            rw [hsub]; exact MulAction.mem_orbit_self xIa
          · by_cases hzib : z = σ₀⁻¹ b
            · subst z
              simp only [π, ← show b = σ₁ a from rfl, hib_ne_a, hib_ne_b,
                perm_apply_inv, hba, ↓reduceDIte]
              have hsub : (⟨σ₀⁻¹ b, hib_ne_a, hib_ne_b⟩ : α') = xIb := Subtype.ext hxIb.symm
              rw [hsub]; exact MulAction.mem_orbit_self xIb
            · have h1 : σ₀ z ≠ a := fun h' =>
                hzia (σ₀.injective (by rw [perm_apply_inv]; exact h'))
              have h2 : σ₀ z ≠ b := fun h' =>
                hzib (σ₀.injective (by rw [perm_apply_inv]; exact h'))
              simp only [π, ← show b = σ₁ a from rfl, hza, hzb, h1, h2, ↓reduceDIte]
              exact ⟨⟨τ₀, hτ₀_mem⟩, Subtype.ext (by
                -- unfold permutation action on α'
                change (τ₀ ⟨z, hza, hzb⟩).val = σ₀ z
                dsimp only [τ₀]
                rw [restrictTwoFixed_apply_val]; exact hσ₀_other z hza hzb hzia hzib)⟩
    · rw [h]
      by_cases hza : z = a
      · subst z; simp only [π, ← show b = σ₁ a from rfl, ↓reduceDIte, hba]; exact hxIa_eq_xIb
      · by_cases hzb : z = b
        · subst z; simp only [π, ← show b = σ₁ a from rfl, hba, ↓reduceDIte, hσ₁b]
          exact MulAction.mem_orbit_symm.mp hxIa_eq_xIb
        · have h1 : σ₁ z ≠ a := fun h' => hzb (by rw [← hσ₁_inv z, h'])
          have h2 : σ₁ z ≠ b := fun h' => hza (by rw [← hσ₁_inv z, h', hσ₁b])
          simp only [π, ← show b = σ₁ a from rfl, hza, hzb, h1, h2, ↓reduceDIte]
          exact ⟨⟨τ₁, hτ₁_mem⟩, Subtype.ext (by
            -- unfold permutation action on α'
            change (τ₁ ⟨z, hza, hzb⟩).val = σ₁ z
            exact cb_edgeTau_apply_val σ₁ a hσ₁_inv ⟨z, hza, hzb⟩)⟩
  · intro z; exact MulAction.mem_orbit_self (π z)
  · intro g₁ g₂ _ _ ih₁ ih₂ z; exact MulAction.orbit_eq_iff.mpr (ih₂ z) ▸ ih₁ (g₂ z)
  · intro g _ ih z
    have h := ih (g⁻¹ z); rw [perm_apply_inv] at h; exact MulAction.mem_orbit_symm.mp h

private theorem cb_contract_monodromy_eq {α : Type*} [Finite α] [DecidableEq α]
    {σ₀ σ₁ : Perm α} {a : α} (hσ₁_inv : ∀ x, σ₁ (σ₁ x) = x) (hσ₁_ne : ∀ x, σ₁ x ≠ x)
    (hσ₀_even : ∀ x, Even (Function.minimalPeriod σ₀ x))
    (hdiff : ¬ σ₀.SameCycle a (σ₁ a))
    (hσ₀_a : cbContractSigma0 σ₀ a (σ₁ a) a = a)
    (hσ₀_b : cbContractSigma0 σ₀ a (σ₁ a) (σ₁ a) = σ₁ a) :
    Nat.card (MulAction.orbitRel.Quotient
      (Subgroup.closure
        ({restrictTwoFixed (cbContractSigma0 σ₀ a (σ₁ a)) hσ₀_a hσ₀_b,
          cbEdgeTau σ₁ a hσ₁_inv} : Set (Perm {x : α // x ≠ a ∧ x ≠ σ₁ a})))
      {x : α // x ≠ a ∧ x ≠ σ₁ a}) =
      Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure {σ₀, σ₁}) α) := by
  set b := σ₁ a
  let α' := {x : α // x ≠ a ∧ x ≠ b}
  have hba : b ≠ a := hσ₁_ne a
  have ha_ne : σ₀ a ≠ a := ne_self_of_even_minimalPeriod hσ₀_even a
  have hb_ne : σ₀ b ≠ b := ne_self_of_even_minimalPeriod hσ₀_even b
  have hia_ne_a : σ₀⁻¹ a ≠ a := fun h => ha_ne (by
    have := congrArg σ₀ h; rw [perm_apply_inv] at this; exact this.symm)
  have hib_ne_b : σ₀⁻¹ b ≠ b := fun h => hb_ne (by
    have := congrArg σ₀ h; rw [perm_apply_inv] at this; exact this.symm)
  have hia_ne_b : σ₀⁻¹ a ≠ b := fun h => hdiff ⟨-1, by simpa using h⟩
  have hib_ne_a : σ₀⁻¹ b ≠ a := fun h => hdiff (SameCycle.symm ⟨-1, by simpa using h⟩)
  let xIa : α' := ⟨σ₀⁻¹ a, hia_ne_a, hia_ne_b⟩
  let xIb : α' := ⟨σ₀⁻¹ b, hib_ne_a, hib_ne_b⟩
  let π : α → α' := fun z =>
    if hza : z = a then xIa else if hzb : z = b then xIb else ⟨z, hza, hzb⟩
  have hfwd := cb_contract_monodromy_fwd hσ₁_inv hσ₀_even hdiff hσ₀_a hσ₀_b
  have hbwd := cb_contract_monodromy_bwd hσ₁_inv hσ₁_ne hσ₀_even hdiff hσ₀_a hσ₀_b xIa xIb rfl rfl
  let G := Subgroup.closure ({σ₀, σ₁} : Set (Perm α))
  have hσ₀_mem : σ₀ ∈ G := Subgroup.subset_closure (by simp)
  refine Nat.card_congr
    { toFun := Quotient.map Subtype.val (fun x y ⟨⟨g', hg'⟩, h⟩ => by
        have h' : (g' y).val = x.val := congrArg Subtype.val h
        rw [← h']; exact hfwd g' hg' y)
      invFun := Quotient.map π (fun x y ⟨⟨g, hg⟩, h⟩ => by
        have h' : g y = x := h
        rw [← h']; exact hbwd g hg y)
      left_inv := fun q => by
        induction q using Quotient.inductionOn with
        | _ x =>
          exact congrArg (Quotient.mk _) (by simp [π, b, x.property.left, x.property.right])
      right_inv := fun q => by
        induction q using Quotient.inductionOn with
        | _ z =>
          apply Quotient.sound
          -- unfold orbit relation membership to MulAction.orbit
          change (π z).val ∈ MulAction.orbit G z
          by_cases hza : z = a
          · subst z; simp only [π, ↓reduceDIte]; exact ⟨⟨σ₀⁻¹, inv_mem hσ₀_mem⟩, rfl⟩
          · by_cases hzb : z = b
            · subst z; simp only [π, hba, ↓reduceDIte]; exact ⟨⟨σ₀⁻¹, inv_mem hσ₀_mem⟩, rfl⟩
            · simp only [π, hza, hzb, ↓reduceDIte]; exact MulAction.mem_orbit_self z }

private theorem cb_contract_sameCycle_rho1 {α : Type*} [Finite α] [DecidableEq α]
    {σ₀ : Perm α} {a b : α} (hdiff : ¬ σ₀.SameCycle a b)
    (hσ₀_even : ∀ x, Even (Function.minimalPeriod σ₀ x))
    (hσ₀_a : cbContractSigma0 σ₀ a b a = a)
    (hσ₀_b : cbContractSigma0 σ₀ a b b = b) :
    (∀ u v : {x : α // x ≠ a ∧ x ≠ b},
      (restrictTwoFixed (cbContractSigma0 σ₀ a b) hσ₀_a hσ₀_b).SameCycle u v ↔
        (Equiv.swap a b * σ₀).SameCycle u.val v.val) ∧
    (∀ z : α, (Equiv.swap a b * σ₀).SameCycle a z ↔ σ₀.SameCycle a z ∨ σ₀.SameCycle b z) := by
  have hab : a ≠ b := fun h => hdiff (h ▸ SameCycle.refl σ₀ a)
  have ha_ne : σ₀ a ≠ a := ne_self_of_even_minimalPeriod hσ₀_even a
  have hb_ne : σ₀ b ≠ b := ne_self_of_even_minimalPeriod hσ₀_even b
  have ha_ne_b : σ₀ a ≠ b := fun h => hdiff ⟨1, by simpa using h⟩
  have hb_ne_a : σ₀ b ≠ a := fun h => hdiff (SameCycle.symm ⟨1, by simpa using h⟩)
  have hia_ne_a : σ₀⁻¹ a ≠ a := fun h => ha_ne (by
    have := congrArg σ₀ h; rw [perm_apply_inv] at this; exact this.symm)
  have hib_ne_b : σ₀⁻¹ b ≠ b := fun h => hb_ne (by
    have := congrArg σ₀ h; rw [perm_apply_inv] at this; exact this.symm)
  have hia_ne_ib : σ₀⁻¹ a ≠ σ₀⁻¹ b := fun h => hab (σ₀⁻¹.injective h)
  obtain ⟨_, _, hσ₀_ia, hσ₀_ib, hσ₀_other⟩ := cb_contract_sigma0_apply hdiff hσ₀_even
  let σ₀_ext := cbContractSigma0 σ₀ a b
  have hρ₁_from_ext : Equiv.swap a b * σ₀ =
      σ₀_ext * Equiv.swap (σ₀⁻¹ b) a * Equiv.swap (σ₀⁻¹ a) b := by
    ext z
    by_cases h1 : z = a
    · subst z
      simp only [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hia_ne_a.symm hab,
        Equiv.swap_apply_right, σ₀_ext, hσ₀_ib, Equiv.swap_apply_of_ne_of_ne ha_ne ha_ne_b]
    · by_cases h2 : z = b
      · subst z
        simp only [Perm.mul_apply, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne hia_ne_ib hia_ne_a, σ₀_ext, hσ₀_ia,
          Equiv.swap_apply_of_ne_of_ne hb_ne_a hb_ne]
      · by_cases h3 : z = σ₀⁻¹ a
        · subst z
          simp only [Perm.mul_apply, perm_apply_inv, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hib_ne_b.symm hab.symm, σ₀_ext, hσ₀_b]
        · by_cases h4 : z = σ₀⁻¹ b
          · subst z
            simp only [Perm.mul_apply, perm_apply_inv, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne hia_ne_ib.symm hib_ne_b, Equiv.swap_apply_left,
              σ₀_ext, hσ₀_a]
          · have hs1 : σ₀ z ≠ a := fun h => h3 (σ₀.injective (by rw [perm_apply_inv]; exact h))
            have hs2 : σ₀ z ≠ b := fun h => h4 (σ₀.injective (by rw [perm_apply_inv]; exact h))
            simp only [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h3 h2,
              Equiv.swap_apply_of_ne_of_ne h4 h1, Equiv.swap_apply_of_ne_of_ne hs1 hs2,
              σ₀_ext, hσ₀_other z h1 h2 h3 h4]
  have hmid_b : (σ₀_ext * Equiv.swap (σ₀⁻¹ b) a) b = b := by
    simp only [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hib_ne_b.symm hab.symm, σ₀_ext, hσ₀_b]
  refine ⟨fun u v => ?_, fun z => ?_⟩
  · rw [restrictTwoFixed_sameCycle_iff, hρ₁_from_ext,
      Equiv.Perm.sameCycle_mul_swap_iff_of_apply_eq_self hmid_b u.property.right v.property.right,
      Equiv.Perm.sameCycle_mul_swap_iff_of_apply_eq_self hσ₀_a u.property.left v.property.left]
  · constructor
    · intro h
      rcases Equiv.Perm.SameCycle.sameCycle_or_of_swap_mul h with h1 | ⟨_, h2 | h2⟩
      · exact Or.inl h1
      · exact Or.inl h2.symm
      · exact Or.inr h2.symm
    · have hstep_from : ∀ p q : α, ¬ σ₀.SameCycle p q → ∀ z, σ₀.SameCycle p z →
          (Equiv.swap p q * σ₀).SameCycle p z := by
        intro p q hpq z hz
        obtain ⟨m, hmlt, hm⟩ := exists_lt_minimalPeriod_iterate_eq hz
        rw [← hm]; clear hm hz
        induction m with
        | zero => exact SameCycle.refl _ p
        | succ m ihm =>
          have hne_p : (σ₀^[m + 1]) p ≠ p := fun h => by
            have h0 : 0 < Function.minimalPeriod σ₀ p := by omega
            have := Function.iterate_injOn_Iio_minimalPeriod
              (Set.mem_Iio.mpr hmlt) (Set.mem_Iio.mpr h0) h
            omega
          have hne_q : (σ₀^[m + 1]) p ≠ q := fun h =>
            hpq ⟨((m + 1 : ℕ) : ℤ), by rw [zpow_natCast, Perm.coe_pow]; exact h⟩
          have hρm : (Equiv.swap p q * σ₀) ((σ₀^[m]) p) = (σ₀^[m + 1]) p := by
            rw [Perm.mul_apply, ← Function.iterate_succ_apply' σ₀]
            exact Equiv.swap_apply_of_ne_of_ne hne_p hne_q
          exact (ihm (by omega)).trans ⟨1, by simpa using hρm⟩
      have hba' : (Equiv.swap a b * σ₀).SameCycle a b :=
        sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
          (σ₀.injective.mem_periodicPts b) hdiff
      rintro (ha' | hb')
      · exact hstep_from a b hdiff z ha'
      · have hcomm : Equiv.swap b a = Equiv.swap a b := Equiv.swap_comm b a
        exact hba'.trans (by simpa [hcomm] using hstep_from b a (fun h => hdiff h.symm) z hb')

private theorem cb_contract_tau0_even {α : Type*} [Finite α] [DecidableEq α]
    {σ₀ : Perm α} {a b : α} (hdiff : ¬ σ₀.SameCycle a b)
    (hσ₀_even : ∀ x, Even (Function.minimalPeriod σ₀ x))
    (hσ₀_a : cbContractSigma0 σ₀ a b a = a)
    (hσ₀_b : cbContractSigma0 σ₀ a b b = b)
    (x : {x : α // x ≠ a ∧ x ≠ b}) :
    Even (Function.minimalPeriod (restrictTwoFixed (cbContractSigma0 σ₀ a b) hσ₀_a hσ₀_b) x) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let α' := {x : α // x ≠ a ∧ x ≠ b}
  let τ₀ : Perm α' := restrictTwoFixed (cbContractSigma0 σ₀ a b) hσ₀_a hσ₀_b
  let ρ₁ : Perm α := Equiv.swap a b * σ₀
  obtain ⟨hsc_τ_ρ₁, hρ₁_eq⟩ := cb_contract_sameCycle_rho1 hdiff hσ₀_even hσ₀_a hσ₀_b
  rw [← card_sameCycle_eq_minimalPeriod τ₀ x]
  by_cases hxa : σ₀.SameCycle a x.val ∨ σ₀.SameCycle b x.val
  · have hsc_ab : ∀ y : α',
        τ₀.SameCycle x y ↔ σ₀.SameCycle a y.val ∨ σ₀.SameCycle b y.val := fun y => by
      rw [hsc_τ_ρ₁]
      have hxρ : ρ₁.SameCycle a x.val := (hρ₁_eq x.val).mpr hxa
      exact ⟨fun h => (hρ₁_eq y.val).mp (hxρ.trans h),
        fun h => hxρ.symm.trans ((hρ₁_eq y.val).mpr h)⟩
    let eMerge :
        {y : α' // τ₀.SameCycle x y} ⊕ Bool ≃
          {z : α // σ₀.SameCycle a z} ⊕ {z : α // σ₀.SameCycle b z} :=
      { toFun := fun
          | .inl y =>
            if hya : σ₀.SameCycle a y.val.val then .inl ⟨y.val.val, hya⟩
            else .inr ⟨y.val.val, ((hsc_ab y.val).mp y.property).resolve_left hya⟩
          | .inr false => .inl ⟨a, SameCycle.refl σ₀ a⟩
          | .inr true => .inr ⟨b, SameCycle.refl σ₀ b⟩
        invFun := fun
          | .inl z =>
            if hza : z.val = a then .inr false
            else .inl ⟨⟨z.val, hza, fun h => hdiff (by have hp := z.property; rwa [h] at hp)⟩,
              (hsc_ab _).mpr (Or.inl z.property)⟩
          | .inr z =>
            if hzb : z.val = b then .inr true
            else .inl ⟨⟨z.val, fun h => hdiff (by
                have hp := z.property; rw [h] at hp; exact hp.symm), hzb⟩,
              (hsc_ab _).mpr (Or.inr z.property)⟩
        left_inv := fun s => by
          rcases s with y | c
          · by_cases hya : σ₀.SameCycle a y.val.val
            · simp [hya, y.val.property.left]
            · simp [hya, y.val.property.right]
          · cases c <;> simp
        right_inv := fun s => by
          rcases s with z | z
          · by_cases hza : z.val = a
            · simp only [dite_eq_left hza]; exact congrArg Sum.inl (Subtype.ext hza.symm)
            · simp [hza, z.property]
          · by_cases hzb : z.val = b
            · simp only [dite_eq_left hzb]; exact congrArg Sum.inr (Subtype.ext hzb.symm)
            · have hna : ¬ σ₀.SameCycle a z.val := fun h => hdiff (h.trans z.property.symm)
              simp [hzb, hna] }
    have hcard := Fintype.card_congr eMerge
    simp only [Fintype.card_sum, Fintype.card_bool, card_sameCycle_eq_minimalPeriod] at hcard
    have hpa : 0 < Function.minimalPeriod σ₀ a :=
      Function.minimalPeriod_pos_of_mem_periodicPts (σ₀.injective.mem_periodicPts a)
    have hpb : 0 < Function.minimalPeriod σ₀ b :=
      Function.minimalPeriod_pos_of_mem_periodicPts (σ₀.injective.mem_periodicPts b)
    rcases hσ₀_even a with ⟨ma, hma⟩
    rcases hσ₀_even b with ⟨mb, hmb⟩
    exact ⟨ma + mb - 1, by rw [card_sameCycle_eq_minimalPeriod]; omega⟩
  · push Not at hxa
    have hsc_same : ∀ y : α', τ₀.SameCycle x y ↔ σ₀.SameCycle x.val y.val := fun y => by
      rw [hsc_τ_ρ₁]
      constructor
      · intro h
        rcases Equiv.Perm.SameCycle.sameCycle_or_of_swap_mul h with h1 | ⟨h1 | h1, _⟩
        · exact h1
        · exact absurd h1.symm hxa.left
        · exact absurd h1.symm hxa.right
      · intro h
        obtain ⟨m, -, hm⟩ := exists_lt_minimalPeriod_iterate_eq h
        rw [← hm]
        have hiter : ∀ k : ℕ, ρ₁.SameCycle x.val ((σ₀^[k]) x.val) := by
          intro k
          induction k with
          | zero => exact SameCycle.refl ρ₁ x.val
          | succ k ihk =>
            have h1 : (σ₀^[k + 1]) x.val ≠ a := fun heq =>
              hxa.left (SameCycle.symm ⟨((k + 1 : ℕ) : ℤ), by
                rw [zpow_natCast, Perm.coe_pow]; exact heq⟩)
            have h2 : (σ₀^[k + 1]) x.val ≠ b := fun heq =>
              hxa.right (SameCycle.symm ⟨((k + 1 : ℕ) : ℤ), by
                rw [zpow_natCast, Perm.coe_pow]; exact heq⟩)
            have hρm : ρ₁ ((σ₀^[k]) x.val) = (σ₀^[k + 1]) x.val := by
              rw [Perm.mul_apply, ← Function.iterate_succ_apply' σ₀]
              exact Equiv.swap_apply_of_ne_of_ne h1 h2
            exact ihk.trans ⟨1, by simpa using hρm⟩
        exact hiter m
    let eSame : {y : α' // τ₀.SameCycle x y} ≃ {z : α // σ₀.SameCycle x.val z} :=
      { toFun := fun y => ⟨y.val.val, (hsc_same y.val).mp y.property⟩
        invFun := fun z =>
          ⟨⟨z.val, fun h => hxa.left (by have hp := z.property.symm; rwa [h] at hp),
            fun h => hxa.right (by have hp := z.property.symm; rwa [h] at hp)⟩,
            (hsc_same _).mpr z.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr eSame, card_sameCycle_eq_minimalPeriod]
    exact hσ₀_even x.val

private theorem cb_contract_lift_coloring {α : Type*} [Finite α] [DecidableEq α]
    {σ₀ σ₁ : Perm α} {a : α} (hσ₁_inv : ∀ x, σ₁ (σ₁ x) = x) (hσ₁_ne : ∀ x, σ₁ x ≠ x)
    (hσ₀_even : ∀ x, Even (Function.minimalPeriod σ₀ x))
    (hdiff : ¬ σ₀.SameCycle a (σ₁ a))
    (hσ₀_a : cbContractSigma0 σ₀ a (σ₁ a) a = a)
    (hσ₀_b : cbContractSigma0 σ₀ a (σ₁ a) (σ₁ a) = σ₁ a)
    (col' : {x : α // x ≠ a ∧ x ≠ σ₁ a} → Bool)
    (hcol'0 : ∀ x, col' (restrictTwoFixed (cbContractSigma0 σ₀ a (σ₁ a)) hσ₀_a hσ₀_b x) = !col' x)
    (hcol'1 : ∀ x, col' (cbEdgeTau σ₁ a hσ₁_inv x) = !col' x) :
    ∃ col : α → Bool, (∀ x, col (σ₀ x) = !col x) ∧ (∀ x, col (σ₁ x) = !col x) := by
  let b := σ₁ a
  let α' := {x : α // x ≠ a ∧ x ≠ b}
  let τ₀ : Perm α' := restrictTwoFixed (cbContractSigma0 σ₀ a b) hσ₀_a hσ₀_b
  let τ₁ : Perm α' := cbEdgeTau σ₁ a hσ₁_inv
  have hba : b ≠ a := hσ₁_ne a
  have hσ₁b : σ₁ b = a := hσ₁_inv a
  have ha_ne : σ₀ a ≠ a := ne_self_of_even_minimalPeriod hσ₀_even a
  have hb_ne : σ₀ b ≠ b := ne_self_of_even_minimalPeriod hσ₀_even b
  have ha_ne_b : σ₀ a ≠ b := fun h => hdiff ⟨1, by simpa using h⟩
  have hb_ne_a : σ₀ b ≠ a := fun h => hdiff (SameCycle.symm ⟨1, by simpa using h⟩)
  have hia_ne_a : σ₀⁻¹ a ≠ a := fun h => ha_ne (by
    have := congrArg σ₀ h; rw [perm_apply_inv] at this; exact this.symm)
  have hib_ne_b : σ₀⁻¹ b ≠ b := fun h => hb_ne (by
    have := congrArg σ₀ h; rw [perm_apply_inv] at this; exact this.symm)
  have hia_ne_b : σ₀⁻¹ a ≠ b := fun h => hdiff ⟨-1, by simpa using h⟩
  have hib_ne_a : σ₀⁻¹ b ≠ a := fun h => hdiff (SameCycle.symm ⟨-1, by simpa using h⟩)
  obtain ⟨_, _, hσ₀_ia, hσ₀_ib, hσ₀_other⟩ := cb_contract_sigma0_apply hdiff hσ₀_even
  let xIa : α' := ⟨σ₀⁻¹ a, hia_ne_a, hia_ne_b⟩
  let xIb : α' := ⟨σ₀⁻¹ b, hib_ne_a, hib_ne_b⟩
  let xSa : α' := ⟨σ₀ a, ha_ne, ha_ne_b⟩
  let xSb : α' := ⟨σ₀ b, hb_ne_a, hb_ne⟩
  have hstep_b_eq : (τ₀^[Function.minimalPeriod σ₀ b - 2]) xSb = xIb :=
    cb_contract_step_b_eq hdiff hσ₀_even hσ₀_a hσ₀_b xSb xIb rfl rfl
  have hcol_Sb_eq_Ib : col' xIb = col' xSb := by
    rw [← hstep_b_eq, col_iterate_of_flip hcol'0]
    rcases hσ₀_even b with ⟨m, hm⟩
    simp [show (Function.minimalPeriod σ₀ b - 2) % 2 = 0 by omega]
  have hcol_Ia_Sb : col' xSb = !col' xIa := by
    have h : τ₀ xIa = xSb := Subtype.ext (by
      dsimp only [τ₀]; rw [restrictTwoFixed_apply_val]; exact hσ₀_ia)
    rw [← h, hcol'0]
  have hcol_Ib_Sa : col' xSa = !col' xIb := by
    have h : τ₀ xIb = xSa := Subtype.ext (by
      dsimp only [τ₀]; rw [restrictTwoFixed_apply_val]; exact hσ₀_ib)
    rw [← h, hcol'0]
  have hcol_Ib_eq_not_Ia : col' xIb = !col' xIa := hcol_Sb_eq_Ib.trans hcol_Ia_Sb
  have hcol_Sa_eq_Ia : col' xSa = col' xIa := by
    rw [hcol_Ib_Sa, hcol_Ib_eq_not_Ia, Bool.not_not]
  refine ⟨fun z =>
    if hza : z = a then !col' xIa else if hzb : z = b then col' xIa else col' ⟨z, hza, hzb⟩,
    ?_, ?_⟩
  · intro z; dsimp only
    by_cases hza : z = a
    · subst z; simp only [↓reduceDIte, ha_ne, ha_ne_b, Bool.not_not]; exact hcol_Sa_eq_Ia
    · by_cases hzb : z = b
      · subst z; simp only [hba, ↓reduceDIte, hb_ne_a, hb_ne]; exact hcol_Ia_Sb
      · by_cases hzia : z = σ₀⁻¹ a
        · subst z; simp only [perm_apply_inv, ↓reduceDIte, hia_ne_a, hia_ne_b]; rfl
        · by_cases hzib : z = σ₀⁻¹ b
          · subst z; simp only [perm_apply_inv, hba, ↓reduceDIte, hib_ne_a, hib_ne_b]
            rw [hcol_Ib_eq_not_Ia, Bool.not_not]
          · have h1 : σ₀ z ≠ a := fun h => hzia (σ₀.injective (by rw [perm_apply_inv]; exact h))
            have h2 : σ₀ z ≠ b := fun h => hzib (σ₀.injective (by rw [perm_apply_inv]; exact h))
            simp only [hza, hzb, h1, h2, ↓reduceDIte]
            have hτ : τ₀ ⟨z, hza, hzb⟩ = ⟨σ₀ z, h1, h2⟩ := Subtype.ext (by
              dsimp only [τ₀]; rw [restrictTwoFixed_apply_val]; exact hσ₀_other z hza hzb hzia hzib)
            rw [← hτ, hcol'0]
  · intro z; dsimp only
    by_cases hza : z = a
    · subst z; simp only [show σ₁ a = b from rfl, ↓reduceDIte, hba, Bool.not_not]
    · by_cases hzb : z = b
      · subst z; simp only [hσ₁b, ↓reduceDIte, hba]
      · have h1 : σ₁ z ≠ a := fun h => hzb (by rw [← hσ₁_inv z, h])
        have h2 : σ₁ z ≠ b := fun h => hza (by rw [← hσ₁_inv z, h, hσ₁b])
        simp only [hza, hzb, h1, h2, ↓reduceDIte]
        have hτ : τ₁ ⟨z, hza, hzb⟩ = ⟨σ₁ z, h1, h2⟩ :=
          Subtype.ext (cb_edgeTau_apply_val σ₁ a hσ₁_inv ⟨z, hza, hzb⟩)
        rw [← hτ, hcol'1]

/-- Edge contraction step when `a` and `b = σ₁ a` lie in distinct `σ₀`-cycles. -/
private theorem exists_coloring_step_contract {α : Type} [Finite α]
    {σ₀ σ₁ : Perm α}
    (hplanar : IsPlanarPair σ₀ σ₁)
    (hσ₁_inv : ∀ x, σ₁ (σ₁ x) = x) (hσ₁_ne : ∀ x, σ₁ x ≠ x)
    (hσ₀_even : ∀ x, Even (Function.minimalPeriod σ₀ x))
    {a : α} (hdiff : ¬ σ₀.SameCycle a (σ₁ a))
    (ih : ∀ (β : Type) [Finite β], Nat.card β < Nat.card α →
      ∀ {τ₀ τ₁ : Perm β}, IsPlanarPair τ₀ τ₁ → (∀ x, τ₁ (τ₁ x) = x) → (∀ x, τ₁ x ≠ x) →
        (∀ x, Even (Function.minimalPeriod τ₀ x)) →
        ∃ col : β → Bool, (∀ x, col (τ₀ x) = !col x) ∧ (∀ x, col (τ₁ x) = !col x)) :
    ∃ col : α → Bool, (∀ x, col (σ₀ x) = !col x) ∧ (∀ x, col (σ₁ x) = !col x) := by
  classical
  set b := σ₁ a
  have hab : a ≠ b := (hσ₁_ne a).symm
  obtain ⟨hσ₀_a, hσ₀_b, _, _, _⟩ := cb_contract_sigma0_apply hdiff hσ₀_even
  let α' := {x : α // x ≠ a ∧ x ≠ b}
  let τ₀ : Perm α' := restrictTwoFixed (cbContractSigma0 σ₀ a b) hσ₀_a hσ₀_b
  let τ₁ : Perm α' := cbEdgeTau σ₁ a hσ₁_inv
  have hτ₁_oc := cb_edgeTau_orbitCount a hσ₁_inv hσ₁_ne
  obtain ⟨hτ₀_oc, hτ_face_oc⟩ :=
    cb_contract_orbitCounts hσ₁_inv hσ₁_ne hσ₀_even hdiff hσ₀_a hσ₀_b
  have hmon_eq := cb_contract_monodromy_eq hσ₁_inv hσ₁_ne hσ₀_even hdiff hσ₀_a hσ₀_b
  have hcard' : Nat.card α' + 2 = Nat.card α := card_subtype_ne_two hab
  have hplanar' : IsPlanarPair τ₀ τ₁ := by
    rw [isPlanarPair_iff] at hplanar ⊢
    dsimp only [α', b] at hcard'
    dsimp only [τ₀, τ₁, α', b]; omega
  obtain ⟨col', hcol'0, hcol'1⟩ := ih α' (by omega) hplanar'
    (cb_edgeTau_inv hσ₁_inv) (cb_edgeTau_ne hσ₁_inv hσ₁_ne)
    (cb_contract_tau0_even hdiff hσ₀_even hσ₀_a hσ₀_b)
  exact cb_contract_lift_coloring hσ₁_inv hσ₁_ne hσ₀_even hdiff hσ₀_a hσ₀_b col' hcol'0 hcol'1

/-! ### Innermost Loop Peeling Step Helpers -/

private theorem cb_peel_two_sameCycle {α : Type*} [Finite α] [DecidableEq α]
    {σ₀ : Perm α} {a b : α} (hσ₀a : σ₀ a = b) (htwo : σ₀ b = a)
    (hσ₀_even : ∀ x, Even (Function.minimalPeriod σ₀ x))
    (hσ₀_a : (σ₀ * Equiv.swap a b) a = a) (hσ₀_b : (σ₀ * Equiv.swap a b) b = b) :
    (∀ u v : {x : α // x ≠ a ∧ x ≠ b},
      (restrictTwoFixed (σ₀ * Equiv.swap a b) hσ₀_a hσ₀_b).SameCycle u v ↔
        σ₀.SameCycle u.val v.val) ∧
    (∀ x : {x : α // x ≠ a ∧ x ≠ b},
      Even (Function.minimalPeriod (restrictTwoFixed (σ₀ * Equiv.swap a b) hσ₀_a hσ₀_b) x)) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  set σ₀_ext : Perm α := σ₀ * Equiv.swap a b
  set α' := {x : α // x ≠ a ∧ x ≠ b}
  set τ₀ : Perm α' := restrictTwoFixed σ₀_ext hσ₀_a hσ₀_b
  have hσ₀_ext_other : ∀ x, x ≠ a → x ≠ b → σ₀_ext x = σ₀ x := fun x hxa hxb => by
    simp [σ₀_ext, Equiv.swap_apply_of_ne_of_ne hxa hxb]
  have hsc_τ₀ : ∀ u v : α', τ₀.SameCycle u v ↔ σ₀.SameCycle u.val v.val := fun u v => by
    rw [restrictTwoFixed_sameCycle_iff]
    have hstep : ∀ z : α, z ≠ a → z ≠ b → σ₀ z ≠ a ∧ σ₀ z ≠ b := fun z hza hzb =>
      ⟨fun h => hzb (σ₀.injective (h.trans htwo.symm)),
       fun h => hza (σ₀.injective (h.trans hσ₀a.symm))⟩
    have hstep_inv : ∀ z : α, z ≠ a → z ≠ b → σ₀⁻¹ z ≠ a ∧ σ₀⁻¹ z ≠ b := fun z hza hzb =>
      ⟨fun h => hzb (by rw [← hσ₀a, ← h, perm_apply_inv]),
       fun h => hza (by rw [← htwo, ← h, perm_apply_inv])⟩
    have hclose : ∀ k : ℤ,
        (σ₀_ext ^ k) u.val = (σ₀ ^ k) u.val ∧ (σ₀ ^ k) u.val ≠ a ∧ (σ₀ ^ k) u.val ≠ b := by
      intro k
      induction k with
      | zero => exact ⟨rfl, u.property.left, u.property.right⟩
      | succ k ih =>
        rcases ih with ⟨hval, hna, hnb⟩
        rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply,
          zpow_add, zpow_one, Perm.mul_apply, hval]
        exact ⟨hσ₀_ext_other _ hna hnb, hstep _ hna hnb⟩
      | pred k ih =>
        rcases ih with ⟨hval, hna, hnb⟩
        rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply,
          zpow_add, zpow_neg_one, Perm.mul_apply, hval]
        have hinv' := hstep_inv _ hna hnb
        refine ⟨σ₀_ext.injective ?_, hinv'⟩
        rw [perm_apply_inv, hσ₀_ext_other _ hinv'.left hinv'.right, perm_apply_inv]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, (hclose k).left.symm.trans hk⟩,
      fun ⟨k, hk⟩ => ⟨k, (hclose k).left.trans hk⟩⟩
  have hsc_ab_only : ∀ w, σ₀.SameCycle a w → w = a ∨ w = b := fun w hw => by
    obtain ⟨m, -, hm⟩ := exists_lt_minimalPeriod_iterate_eq hw
    rw [← hm]; clear hm hw
    induction m with
    | zero => exact Or.inl rfl
    | succ m ihm =>
      rw [Function.iterate_succ_apply']
      rcases ihm with h1 | h1
      · exact Or.inr (by rw [h1, hσ₀a])
      · exact Or.inl (by rw [h1, htwo])
  refine ⟨hsc_τ₀, fun x => ?_⟩
  rw [← card_sameCycle_eq_minimalPeriod τ₀ x]
  let e : {y : α' // τ₀.SameCycle x y} ≃ {z : α // σ₀.SameCycle x.val z} :=
    { toFun := fun y => ⟨y.val.val, (hsc_τ₀ x y.val).mp y.property⟩
      invFun := fun z =>
        ⟨⟨z.val,
          fun h => by
            have hp := z.property.symm; rw [h] at hp
            rcases hsc_ab_only x.val hp with hx | hx
            · exact x.property.left hx
            · exact x.property.right hx,
          fun h => by
            have hp := z.property.symm; rw [h] at hp
            have hab_sc : σ₀.SameCycle a b := ⟨1, by simp [hσ₀a]⟩
            rcases hsc_ab_only x.val (hab_sc.trans hp) with hx | hx
            · exact x.property.left hx
            · exact x.property.right hx⟩,
          (hsc_τ₀ _ _).mpr z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, card_sameCycle_eq_minimalPeriod]
  exact hσ₀_even x.val

private theorem cb_peel_two_step {α : Type} [Finite α]
    {σ₀ σ₁ : Perm α} (hplanar : IsPlanarPair σ₀ σ₁)
    (hσ₁_inv : ∀ x, σ₁ (σ₁ x) = x) (hσ₁_ne : ∀ x, σ₁ x ≠ x)
    (hσ₀_even : ∀ x, Even (Function.minimalPeriod σ₀ x))
    (hsame : ∀ x, σ₀.SameCycle x (σ₁ x))
    {a : α} (hfix : (σ₁ * σ₀) a = a) (hσ₀a : σ₀ a = σ₁ a) (htwo : σ₀ (σ₁ a) = a)
    (ih : ∀ (β : Type) [Finite β], Nat.card β < Nat.card α →
      ∀ {τ₀ τ₁ : Perm β}, IsPlanarPair τ₀ τ₁ → (∀ x, τ₁ (τ₁ x) = x) → (∀ x, τ₁ x ≠ x) →
        (∀ x, Even (Function.minimalPeriod τ₀ x)) →
        ∃ col : β → Bool, (∀ x, col (τ₀ x) = !col x) ∧ (∀ x, col (τ₁ x) = !col x)) :
    ∃ col : α → Bool, (∀ x, col (σ₀ x) = !col x) ∧ (∀ x, col (σ₁ x) = !col x) := by
  classical
  set b := σ₁ a
  have hab : a ≠ b := (hσ₁_ne a).symm
  have hba : b ≠ a := hab.symm
  have hσ₁b : σ₁ b = a := hσ₁_inv a
  let α' := {x : α // x ≠ a ∧ x ≠ b}
  have hcard' : Nat.card α' + 2 = Nat.card α := card_subtype_ne_two hab
  let σ₀_ext : Perm α := σ₀ * Equiv.swap a b
  have hσ₀_ext_a : σ₀_ext a = a := by simp [σ₀_ext, htwo]
  have hσ₀_ext_b : σ₀_ext b = b := by simp [σ₀_ext, hσ₀a]
  have hσ₀_ext_other : ∀ x, x ≠ a → x ≠ b → σ₀_ext x = σ₀ x := fun x hxa hxb => by
    simp [σ₀_ext, Equiv.swap_apply_of_ne_of_ne hxa hxb]
  let τ₀ : Perm α' := restrictTwoFixed σ₀_ext hσ₀_ext_a hσ₀_ext_b
  let τ₁ : Perm α' := cbEdgeTau σ₁ a hσ₁_inv
  have hτ₁_oc := cb_edgeTau_orbitCount a hσ₁_inv hσ₁_ne
  have hτ₀_oc : orbitCount τ₀ + 1 = orbitCount σ₀ := by
    have h1 : orbitCount σ₀_ext = orbitCount σ₀ + 1 :=
      orbitCount_mul_swap_twoCycle hab hσ₀a htwo
    have h2 : orbitCount τ₀ + 2 = orbitCount σ₀_ext :=
      orbitCount_restrictTwoFixed hab σ₀_ext hσ₀_ext_a hσ₀_ext_b
    omega
  have hface_eq : cbEdgeExt σ₁ a b * σ₀_ext = σ₁ * σ₀ := by
    ext z
    by_cases hza : z = a
    · subst z; simp [hσ₀_ext_a, cb_edgeExt_a hσ₁b, hσ₀a, hσ₁b]
    · by_cases hzb : z = b
      · subst z; simp [hσ₀_ext_b, cb_edgeExt_b (show σ₁ a = b from rfl), htwo, b]
      · have h1 : σ₀ z ≠ a := fun h => hzb (σ₀.injective (h.trans htwo.symm))
        have h2 : σ₀ z ≠ b := fun h => hza (σ₀.injective (h.trans hσ₀a.symm))
        simp [hσ₀_ext_other z hza hzb, cb_edgeExt_other σ₁ h1 h2]
  have hτ_face_oc : orbitCount (τ₁ * τ₀) + 2 = orbitCount (σ₁ * σ₀) := by
    have hfb : (σ₁ * σ₀) b = b := by simp [Perm.mul_apply, htwo, b]
    have hτf : τ₁ * τ₀ = restrictTwoFixed (σ₁ * σ₀) hfix hfb := by
      ext x
      rw [Perm.mul_apply, cb_edgeTau_apply_val, restrictTwoFixed_apply_val,
        restrictTwoFixed_apply_val]
      rw [hσ₀_ext_other x.val x.property.left x.property.right]; rfl
    rw [hτf]; exact orbitCount_restrictTwoFixed hab (σ₁ * σ₀) hfix hfb
  obtain ⟨hsc_τ₀, hτ₀_even⟩ := cb_peel_two_sameCycle hσ₀a htwo hσ₀_even hσ₀_ext_a hσ₀_ext_b
  have hsame' : ∀ x : α', τ₀.SameCycle x (τ₁ x) := fun x => by
    rw [hsc_τ₀, cb_edgeTau_apply_val]; exact hsame x.val
  have hplanar' : IsPlanarPair τ₀ τ₁ := by
    rw [isPlanarPair_iff] at hplanar ⊢
    rw [card_monodromy_eq_orbitCount_of_sameCycle σ₀ σ₁ hsame] at hplanar
    rw [card_monodromy_eq_orbitCount_of_sameCycle τ₀ τ₁ hsame']
    dsimp only [τ₁, b] at hτ₁_oc hτ_face_oc ⊢; omega
  obtain ⟨col', hcol'0, hcol'1⟩ := ih α' (by omega) hplanar'
    (cb_edgeTau_inv hσ₁_inv) (cb_edgeTau_ne hσ₁_inv hσ₁_ne) hτ₀_even
  refine ⟨fun z =>
    if hza : z = a then false else if hzb : z = b then true else col' ⟨z, hza, hzb⟩, ?_, ?_⟩
  · intro z
    by_cases hza : z = a
    · subst z; simp [hσ₀a, hba]
    · by_cases hzb : z = b
      · subst z; simp [htwo, hba]
      · have h1 : σ₀ z ≠ a := fun h => hzb (σ₀.injective (h.trans htwo.symm))
        have h2 : σ₀ z ≠ b := fun h => hza (σ₀.injective (h.trans hσ₀a.symm))
        simp only [dite_eq_right hza, dite_eq_right hzb, dite_eq_right h1, dite_eq_right h2]
        have hτ : τ₀ ⟨z, hza, hzb⟩ = ⟨σ₀ z, h1, h2⟩ :=
          Subtype.ext (by rw [restrictTwoFixed_apply_val]; exact hσ₀_ext_other z hza hzb)
        rw [← hτ, hcol'0]
  · intro z
    by_cases hza : z = a
    · subst z; simp [b, hba]
    · by_cases hzb : z = b
      · subst z; simp [hσ₁b, hba]
      · have h1 : σ₁ z ≠ a := fun h => hzb (by rw [← hσ₁_inv z, h])
        have h2 : σ₁ z ≠ b := fun h => hza (by rw [← hσ₁_inv z, h, hσ₁b])
        simp only [dite_eq_right hza, dite_eq_right hzb, dite_eq_right h1, dite_eq_right h2]
        have hτ : τ₁ ⟨z, hza, hzb⟩ = ⟨σ₁ z, h1, h2⟩ :=
          Subtype.ext (cb_edgeTau_apply_val σ₁ a hσ₁_inv ⟨z, hza, hzb⟩)
        rw [← hτ, hcol'1]

private def cbPeelSigma0 {α : Type*} [DecidableEq α] (σ₀ : Perm α) (a b : α) : Perm α :=
  Equiv.swap b (σ₀ b) * Equiv.swap a b * σ₀

private theorem cb_peel_long_apply {α : Type*} [DecidableEq α]
    {σ₀ : Perm α} {a b : α} (hab : a ≠ b) (hσ₀a : σ₀ a = b) (htwo : σ₀ b ≠ a)
    (hσ₀_even : ∀ x, Even (Function.minimalPeriod σ₀ x)) :
    cbPeelSigma0 σ₀ a b a = a ∧
    cbPeelSigma0 σ₀ a b b = b ∧
    cbPeelSigma0 σ₀ a b (σ₀⁻¹ a) = σ₀ b ∧
    (∀ x, x ≠ a → x ≠ b → x ≠ σ₀⁻¹ a → cbPeelSigma0 σ₀ a b x = σ₀ x) := by
  have hsb_ne_b : σ₀ b ≠ b := ne_self_of_even_minimalPeriod hσ₀_even b
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [cbPeelSigma0, Perm.mul_apply, hσ₀a, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hab htwo.symm]
  · simp only [cbPeelSigma0, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne htwo hsb_ne_b,
      Equiv.swap_apply_right]
  · simp only [cbPeelSigma0, Perm.mul_apply, perm_apply_inv, Equiv.swap_apply_left]
  · intro x hxa hxb hxia
    have h1 : σ₀ x ≠ a := fun h => hxia (σ₀.injective (by rw [perm_apply_inv]; exact h))
    have h2 : σ₀ x ≠ b := fun h => hxa (σ₀.injective (h.trans hσ₀a.symm))
    have h3 : σ₀ x ≠ σ₀ b := fun h => hxb (σ₀.injective h)
    simp only [cbPeelSigma0, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2,
      Equiv.swap_apply_of_ne_of_ne h2 h3]

private theorem cb_peel_long_counts {α : Type*} [Finite α] [DecidableEq α]
    {σ₀ σ₁ : Perm α} {a : α} (hσ₁_inv : ∀ x, σ₁ (σ₁ x) = x) (hσ₁_ne : ∀ x, σ₁ x ≠ x)
    (hσ₀_even : ∀ x, Even (Function.minimalPeriod σ₀ x))
    (hσ₀a : σ₀ a = σ₁ a) (htwo : σ₀ (σ₁ a) ≠ a)
    (hσ₀_a : cbPeelSigma0 σ₀ a (σ₁ a) a = a) (hσ₀_b : cbPeelSigma0 σ₀ a (σ₁ a) (σ₁ a) = σ₁ a) :
    orbitCount (restrictTwoFixed (cbPeelSigma0 σ₀ a (σ₁ a)) hσ₀_a hσ₀_b) = orbitCount σ₀ ∧
    orbitCount (cbEdgeTau σ₁ a hσ₁_inv * restrictTwoFixed (cbPeelSigma0 σ₀ a (σ₁ a)) hσ₀_a hσ₀_b) +
      1 = orbitCount (σ₁ * σ₀) ∧
    (∀ u v : {x : α // x ≠ a ∧ x ≠ σ₁ a},
      (restrictTwoFixed (cbPeelSigma0 σ₀ a (σ₁ a)) hσ₀_a hσ₀_b).SameCycle u v ↔
        σ₀.SameCycle u.val v.val) := by
  set b := σ₁ a
  have hab : a ≠ b := (hσ₁_ne a).symm
  have hσ₁b : σ₁ b = a := hσ₁_inv a
  have hia_ne_a : σ₀⁻¹ a ≠ a := fun h => hab (by
    have := congrArg σ₀ h; rw [perm_apply_inv, hσ₀a] at this; exact this)
  have hia_ne_b : σ₀⁻¹ a ≠ b := fun h => htwo (by
    have := congrArg σ₀ h; rw [perm_apply_inv] at this; exact this.symm)
  have hsb_ne_b : σ₀ b ≠ b := ne_self_of_even_minimalPeriod hσ₀_even b
  obtain ⟨_, _, hσ₀_ia, hσ₀_other⟩ := cb_peel_long_apply hab hσ₀a htwo hσ₀_even
  let σ₀_ext := cbPeelSigma0 σ₀ a b
  let σ₁_ext := cbEdgeExt σ₁ a b
  have hσ₀_from_ext : σ₀ = σ₀_ext * Equiv.swap (σ₀⁻¹ a) b * Equiv.swap (σ₀⁻¹ a) a := by
    ext z
    by_cases hza : z = a
    · subst z
      simp only [Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left, σ₀_ext, hσ₀_b, hσ₀a]
    · by_cases hzb : z = b
      · subst z
        simp only [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hia_ne_b.symm hab.symm,
          Equiv.swap_apply_right, σ₀_ext, hσ₀_ia]
      · by_cases hzia : z = σ₀⁻¹ a
        · subst z
          simp only [Perm.mul_apply, perm_apply_inv, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hia_ne_a.symm hab, σ₀_ext, hσ₀_a]
        · simp only [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzia hza,
            Equiv.swap_apply_of_ne_of_ne hzia hzb, σ₀_ext, hσ₀_other z hza hzb hzia]
  have hσ₀_mid_a : (σ₀_ext * Equiv.swap (σ₀⁻¹ a) b) a = a := by
    simp only [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hia_ne_a.symm hab, σ₀_ext, hσ₀_a]
  have hτ₀_oc : orbitCount (restrictTwoFixed σ₀_ext hσ₀_a hσ₀_b) = orbitCount σ₀ := by
    have h1 := orbitCount_mul_swap_add_one hσ₀_b hia_ne_b
    have h2 : orbitCount σ₀ + 1 = orbitCount (σ₀_ext * Equiv.swap (σ₀⁻¹ a) b) := by
      conv_lhs => rw [hσ₀_from_ext]
      exact orbitCount_mul_swap_add_one hσ₀_mid_a hia_ne_a
    have h3 := orbitCount_restrictTwoFixed hab σ₀_ext hσ₀_a hσ₀_b
    dsimp only [σ₀_ext] at h1 h2 h3 ⊢
    omega
  have hface_eq : σ₁ * σ₀ = (σ₁_ext * σ₀_ext) * Equiv.swap (σ₀⁻¹ a) b := by
    ext z
    by_cases hza : z = a
    · subst z
      simp only [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hia_ne_a.symm hab,
        σ₀_ext, hσ₀_a, σ₁_ext, cb_edgeExt_a hσ₁b, hσ₀a, hσ₁b]
    · by_cases hzb : z = b
      · subst z
        simp only [Perm.mul_apply, Equiv.swap_apply_right, σ₀_ext, hσ₀_ia,
          σ₁_ext, cb_edgeExt_other σ₁ htwo hsb_ne_b]
      · by_cases hzia : z = σ₀⁻¹ a
        · subst z
          simp only [Perm.mul_apply, perm_apply_inv, Equiv.swap_apply_left,
            σ₀_ext, hσ₀_b, σ₁_ext, cb_edgeExt_b (show σ₁ a = b from rfl), b]
        · have h1 : σ₀ z ≠ a := fun h => hzia (σ₀.injective (by rw [perm_apply_inv]; exact h))
          have h2 : σ₀ z ≠ b := fun h => hza (σ₀.injective (h.trans hσ₀a.symm))
          simp only [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzia hzb,
            σ₀_ext, hσ₀_other z hza hzb hzia, σ₁_ext, cb_edgeExt_other σ₁ h1 h2]
  have hface_ext_a : (σ₁_ext * σ₀_ext) a = a := by
    simp [σ₀_ext, hσ₀_a, σ₁_ext, cb_edgeExt_a hσ₁b]
  have hface_ext_b : (σ₁_ext * σ₀_ext) b = b := by
    simp [σ₀_ext, hσ₀_b, σ₁_ext, cb_edgeExt_b (show σ₁ a = b from rfl)]
  have hτ_face_oc :
      orbitCount (cbEdgeTau σ₁ a hσ₁_inv * restrictTwoFixed σ₀_ext hσ₀_a hσ₀_b) + 1 =
        orbitCount (σ₁ * σ₀) := by
    have h1 : orbitCount (σ₁ * σ₀) + 1 = orbitCount (σ₁_ext * σ₀_ext) := by
      rw [hface_eq]; exact orbitCount_mul_swap_add_one hface_ext_b hia_ne_b
    have hτf : cbEdgeTau σ₁ a hσ₁_inv * restrictTwoFixed σ₀_ext hσ₀_a hσ₀_b =
        restrictTwoFixed (σ₁_ext * σ₀_ext) hface_ext_a hface_ext_b :=
      restrictTwoFixed_mul σ₁_ext σ₀_ext (cb_edgeExt_a hσ₁b)
        (cb_edgeExt_b (show σ₁ a = b from rfl)) hσ₀_a hσ₀_b
    rw [hτf]
    have h2 := orbitCount_restrictTwoFixed hab (σ₁_ext * σ₀_ext) hface_ext_a hface_ext_b
    omega
  refine ⟨hτ₀_oc, hτ_face_oc, fun u v => ?_⟩
  rw [restrictTwoFixed_sameCycle_iff]
  conv_rhs => rw [hσ₀_from_ext]
  rw [Equiv.Perm.sameCycle_mul_swap_iff_of_apply_eq_self hσ₀_mid_a u.property.left v.property.left,
    Equiv.Perm.sameCycle_mul_swap_iff_of_apply_eq_self hσ₀_b u.property.right v.property.right]

private theorem cb_peel_long_tau0_even {α : Type*} [Finite α]
    {σ₀ : Perm α} {a b : α} (hab : a ≠ b) (hσ₀a : σ₀ a = b)
    (hσ₀_even : ∀ x, Even (Function.minimalPeriod σ₀ x))
    {τ₀ : Perm {x : α // x ≠ a ∧ x ≠ b}}
    (hsc_τ₀ : ∀ u v : {x : α // x ≠ a ∧ x ≠ b}, τ₀.SameCycle u v ↔ σ₀.SameCycle u.val v.val)
    (x : {x : α // x ≠ a ∧ x ≠ b}) :
    Even (Function.minimalPeriod τ₀ x) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let α' := {x : α // x ≠ a ∧ x ≠ b}
  rw [← card_sameCycle_eq_minimalPeriod τ₀ x]
  by_cases hxa : σ₀.SameCycle a x.val
  · let e : {y : α' // τ₀.SameCycle x y} ⊕ Bool ≃ {z : α // σ₀.SameCycle a z} :=
      { toFun := fun
          | .inl y => ⟨y.val.val, hxa.trans ((hsc_τ₀ x y.val).mp y.property)⟩
          | .inr false => ⟨a, SameCycle.refl σ₀ a⟩
          | .inr true => ⟨b, ⟨1, by simp [hσ₀a]⟩⟩
        invFun := fun z =>
          if hza : z.val = a then .inr false
          else if hzb : z.val = b then .inr true
          else .inl ⟨⟨z.val, hza, hzb⟩, (hsc_τ₀ _ _).mpr (hxa.symm.trans z.property)⟩
        left_inv := fun s => by
          rcases s with y | c
          · simp [y.val.property.left, y.val.property.right]
          · cases c <;> simp [hab.symm]
        right_inv := fun z => by
          by_cases hza : z.val = a
          · simp only [dite_eq_left hza]; exact Subtype.ext hza.symm
          · by_cases hzb : z.val = b
            · simp only [dite_eq_right hza, dite_eq_left hzb]; exact Subtype.ext hzb.symm
            · simp [hza, hzb] }
    have hcard := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_bool, card_sameCycle_eq_minimalPeriod] at hcard
    have hpa : 0 < Function.minimalPeriod σ₀ a :=
      Function.minimalPeriod_pos_of_mem_periodicPts (σ₀.injective.mem_periodicPts a)
    rcases hσ₀_even a with ⟨m, hm⟩
    exact ⟨m - 1, by rw [card_sameCycle_eq_minimalPeriod]; omega⟩
  · let e : {y : α' // τ₀.SameCycle x y} ≃ {z : α // σ₀.SameCycle x.val z} :=
      { toFun := fun y => ⟨y.val.val, (hsc_τ₀ x y.val).mp y.property⟩
        invFun := fun z =>
          ⟨⟨z.val,
            fun h => hxa (by have hp := z.property.symm; rwa [h] at hp),
            fun h => by
              have hp := z.property.symm; rw [h] at hp
              have hab_sc : σ₀.SameCycle a b := ⟨1, by simp [hσ₀a]⟩
              exact hxa (hab_sc.trans hp)⟩, (hsc_τ₀ _ _).mpr z.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, card_sameCycle_eq_minimalPeriod]
    exact hσ₀_even x.val

private theorem cb_peel_long_step {α : Type} [Finite α]
    {σ₀ σ₁ : Perm α} (hplanar : IsPlanarPair σ₀ σ₁)
    (hσ₁_inv : ∀ x, σ₁ (σ₁ x) = x) (hσ₁_ne : ∀ x, σ₁ x ≠ x)
    (hσ₀_even : ∀ x, Even (Function.minimalPeriod σ₀ x))
    (hsame : ∀ x, σ₀.SameCycle x (σ₁ x))
    {a : α} (hσ₀a : σ₀ a = σ₁ a) (htwo : σ₀ (σ₁ a) ≠ a)
    (ih : ∀ (β : Type) [Finite β], Nat.card β < Nat.card α →
      ∀ {τ₀ τ₁ : Perm β}, IsPlanarPair τ₀ τ₁ → (∀ x, τ₁ (τ₁ x) = x) → (∀ x, τ₁ x ≠ x) →
        (∀ x, Even (Function.minimalPeriod τ₀ x)) →
        ∃ col : β → Bool, (∀ x, col (τ₀ x) = !col x) ∧ (∀ x, col (τ₁ x) = !col x)) :
    ∃ col : α → Bool, (∀ x, col (σ₀ x) = !col x) ∧ (∀ x, col (σ₁ x) = !col x) := by
  classical
  set b := σ₁ a
  have hab : a ≠ b := (hσ₁_ne a).symm
  have hba : b ≠ a := hab.symm
  have hσ₁b : σ₁ b = a := hσ₁_inv a
  have hia_ne_a : σ₀⁻¹ a ≠ a := fun h => hab (by
    have := congrArg σ₀ h; rw [perm_apply_inv, hσ₀a] at this; exact this)
  have hia_ne_b : σ₀⁻¹ a ≠ b := fun h => htwo (by
    have := congrArg σ₀ h; rw [perm_apply_inv] at this; exact this.symm)
  have hsb_ne_b : σ₀ b ≠ b := ne_self_of_even_minimalPeriod hσ₀_even b
  obtain ⟨hσ₀_a, hσ₀_b, hσ₀_ia, hσ₀_other⟩ := cb_peel_long_apply hab hσ₀a htwo hσ₀_even
  let α' := {x : α // x ≠ a ∧ x ≠ b}
  let τ₀ : Perm α' := restrictTwoFixed (cbPeelSigma0 σ₀ a b) hσ₀_a hσ₀_b
  let τ₁ : Perm α' := cbEdgeTau σ₁ a hσ₁_inv
  have hcard' : Nat.card α' + 2 = Nat.card α := card_subtype_ne_two hab
  have hτ₁_oc := cb_edgeTau_orbitCount a hσ₁_inv hσ₁_ne
  obtain ⟨hτ₀_oc, hτ_face_oc, hsc_τ₀⟩ :=
    cb_peel_long_counts hσ₁_inv hσ₁_ne hσ₀_even hσ₀a htwo hσ₀_a hσ₀_b
  have hsame' : ∀ x : α', τ₀.SameCycle x (τ₁ x) := fun x => by
    rw [hsc_τ₀, cb_edgeTau_apply_val]; exact hsame x.val
  have hplanar' : IsPlanarPair τ₀ τ₁ := by
    rw [isPlanarPair_iff] at hplanar ⊢
    rw [card_monodromy_eq_orbitCount_of_sameCycle σ₀ σ₁ hsame] at hplanar
    rw [card_monodromy_eq_orbitCount_of_sameCycle τ₀ τ₁ hsame']
    dsimp only [α', b] at hcard'
    dsimp only [τ₀, τ₁, α', b]; omega
  obtain ⟨col', hcol'0, hcol'1⟩ := ih α' (by omega) hplanar'
    (cb_edgeTau_inv hσ₁_inv) (cb_edgeTau_ne hσ₁_inv hσ₁_ne)
    (cb_peel_long_tau0_even hab hσ₀a hσ₀_even hsc_τ₀)
  let xIa : α' := ⟨σ₀⁻¹ a, hia_ne_a, hia_ne_b⟩
  let xSb : α' := ⟨σ₀ b, htwo, hsb_ne_b⟩
  have hcol_Sb : col' xSb = !col' xIa := by
    have h : τ₀ xIa = xSb := Subtype.ext (by rw [restrictTwoFixed_apply_val]; exact hσ₀_ia)
    rw [← h, hcol'0]
  refine ⟨fun z =>
    if hza : z = a then !col' xIa else if hzb : z = b then col' xIa else col' ⟨z, hza, hzb⟩,
    ?_, ?_⟩
  · intro z; dsimp only
    by_cases hza : z = a
    · subst z; simp only [hσ₀a, ↓reduceDIte, hba, Bool.not_not]
    · by_cases hzb : z = b
      · subst z; simp only [hba, ↓reduceDIte, htwo, hsb_ne_b]; exact hcol_Sb
      · by_cases hzia : z = σ₀⁻¹ a
        · subst z; simp only [perm_apply_inv, ↓reduceDIte, hia_ne_a, hia_ne_b]; rfl
        · have h1 : σ₀ z ≠ a := fun h => hzia (σ₀.injective (by rw [perm_apply_inv]; exact h))
          have h2 : σ₀ z ≠ b := fun h => hza (σ₀.injective (h.trans hσ₀a.symm))
          simp only [hza, hzb, h1, h2, ↓reduceDIte]
          have hτ : τ₀ ⟨z, hza, hzb⟩ = ⟨σ₀ z, h1, h2⟩ :=
            Subtype.ext (by rw [restrictTwoFixed_apply_val]; exact hσ₀_other z hza hzb hzia)
          rw [← hτ, hcol'0]
  · intro z; dsimp only
    by_cases hza : z = a
    · subst z; simp only [show σ₁ a = b from rfl, ↓reduceDIte, hba, Bool.not_not]
    · by_cases hzb : z = b
      · subst z; simp only [hσ₁b, ↓reduceDIte, hba]
      · have h1 : σ₁ z ≠ a := fun h => hzb (by rw [← hσ₁_inv z, h])
        have h2 : σ₁ z ≠ b := fun h => hza (by rw [← hσ₁_inv z, h, hσ₁b])
        simp only [hza, hzb, h1, h2, ↓reduceDIte]
        have hτ : τ₁ ⟨z, hza, hzb⟩ = ⟨σ₁ z, h1, h2⟩ :=
          Subtype.ext (cb_edgeTau_apply_val σ₁ a hσ₁_inv ⟨z, hza, hzb⟩)
        rw [← hτ, hcol'1]

/-- Peeling an innermost loop `{a, b}` (`σ₀ a = σ₁ a = b`) preserves planarity and lifts
checkerboard colourings. -/
private theorem exists_coloring_step_peel {α : Type} [Finite α]
    {σ₀ σ₁ : Perm α}
    (hplanar : IsPlanarPair σ₀ σ₁)
    (hσ₁_inv : ∀ x, σ₁ (σ₁ x) = x) (hσ₁_ne : ∀ x, σ₁ x ≠ x)
    (hσ₀_even : ∀ x, Even (Function.minimalPeriod σ₀ x))
    (hsame : ∀ x, σ₀.SameCycle x (σ₁ x))
    {a : α} (hfix : (σ₁ * σ₀) a = a)
    (ih : ∀ (β : Type) [Finite β], Nat.card β < Nat.card α →
      ∀ {τ₀ τ₁ : Perm β}, IsPlanarPair τ₀ τ₁ → (∀ x, τ₁ (τ₁ x) = x) → (∀ x, τ₁ x ≠ x) →
        (∀ x, Even (Function.minimalPeriod τ₀ x)) →
        ∃ col : β → Bool, (∀ x, col (τ₀ x) = !col x) ∧ (∀ x, col (τ₁ x) = !col x)) :
    ∃ col : α → Bool, (∀ x, col (σ₀ x) = !col x) ∧ (∀ x, col (σ₁ x) = !col x) := by
  classical
  have hσ₀a : σ₀ a = σ₁ a := by
    have := congrArg σ₁ hfix; simpa [Perm.mul_apply, hσ₁_inv] using this
  by_cases htwo : σ₀ (σ₁ a) = a
  · exact cb_peel_two_step hplanar hσ₁_inv hσ₁_ne hσ₀_even hsame hfix hσ₀a htwo ih
  · exact cb_peel_long_step hplanar hσ₁_inv hσ₁_ne hσ₀_even hsame hσ₀a htwo ih

/-- **Checkerboard 2-colourability of planar even-degree ribbon graphs**: every planar ribbon
graph `(σ₀, σ₁)` on a finite dart set `α` whose edge involution `σ₁` is fixed-point-free and
whose vertex cycles `σ₀` all have even length admits a 2-colouring `col : α → Bool` flipping
colour across both `σ₀` and `σ₁`. -/
theorem exists_bipartite_coloring_of_isPlanarPair {α : Type*} [Finite α]
    {σ₀ σ₁ : Perm α}
    (hplanar : IsPlanarPair σ₀ σ₁)
    (hσ₁_inv : ∀ x, σ₁ (σ₁ x) = x) (hσ₁_ne : ∀ x, σ₁ x ≠ x)
    (hσ₀_even : ∀ x, Even (Function.minimalPeriod σ₀ x)) :
    ∃ col : α → Bool, (∀ x, col (σ₀ x) = !col x) ∧ (∀ x, col (σ₁ x) = !col x) := by
  classical
  suffices hFin : ∀ m : ℕ, ∀ {τ₀ τ₁ : Perm (Fin m)},
      IsPlanarPair τ₀ τ₁ → (∀ x, τ₁ (τ₁ x) = x) → (∀ x, τ₁ x ≠ x) →
      (∀ x, Even (Function.minimalPeriod τ₀ x)) →
      ∃ col : Fin m → Bool, (∀ x, col (τ₀ x) = !col x) ∧ (∀ x, col (τ₁ x) = !col x) by
    obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin α
    obtain ⟨col, h0, h1⟩ := hFin k ((isPlanarPair_permCongr e).mpr hplanar)
      (fun x => by simp [Equiv.permCongr_apply, hσ₁_inv])
      (fun x h => hσ₁_ne (e.symm x) (by simpa [Equiv.permCongr_apply] using congrArg e.symm h))
      (fun x => by rw [minimalPeriod_permCongr]; exact hσ₀_even (e.symm x))
    exact ⟨fun x => col (e x),
      fun x => by simpa [Equiv.permCongr_apply] using h0 (e x),
      fun x => by simpa [Equiv.permCongr_apply] using h1 (e x)⟩
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro τ₀ τ₁ hpl hinv hne hev
    by_cases hm : m = 0
    · subst hm
      exact ⟨fun x => Fin.elim0 x, fun x => Fin.elim0 x, fun x => Fin.elim0 x⟩
    · have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
      have ihType : ∀ (β : Type) [Finite β], Nat.card β < Nat.card (Fin m) →
          ∀ {ρ₀ ρ₁ : Perm β}, IsPlanarPair ρ₀ ρ₁ → (∀ x, ρ₁ (ρ₁ x) = x) → (∀ x, ρ₁ x ≠ x) →
          (∀ x, Even (Function.minimalPeriod ρ₀ x)) →
          ∃ col : β → Bool, (∀ x, col (ρ₀ x) = !col x) ∧ (∀ x, col (ρ₁ x) = !col x) := by
        intro β _ hlt ρ₀ ρ₁ hpl' hinv' hne' hev'
        obtain ⟨k, ⟨ek⟩⟩ := Finite.exists_equiv_fin β
        have hk : k < m := by
          have := Nat.card_congr ek; rw [Nat.card_fin] at this hlt; omega
        obtain ⟨col, h0, h1⟩ := ih k hk ((isPlanarPair_permCongr ek).mpr hpl')
          (fun x => by simp [Equiv.permCongr_apply, hinv'])
          (fun x h => hne' (ek.symm x) (by simpa [Equiv.permCongr_apply] using congrArg ek.symm h))
          (fun x => by rw [minimalPeriod_permCongr]; exact hev' (ek.symm x))
        exact ⟨fun x => col (ek x),
          fun x => by simpa [Equiv.permCongr_apply] using h0 (ek x),
          fun x => by simpa [Equiv.permCongr_apply] using h1 (ek x)⟩
      by_cases hdiff : ∃ a : Fin m, ¬ τ₀.SameCycle a (τ₁ a)
      · obtain ⟨a, ha⟩ := hdiff
        exact exists_coloring_step_contract hpl hinv hne hev ha ihType
      · push Not at hdiff
        have hmon := card_monodromy_eq_orbitCount_of_sameCycle τ₀ τ₁ hdiff
        have h2τ₁ := two_mul_orbitCount_of_fpf_inv hinv hne
        have hpos₀ : 0 < orbitCount τ₀ := Equiv.Perm.orbitCount_pos τ₀
        have hlt : Nat.card (Fin m) < 2 * orbitCount (τ₁ * τ₀) := by
          rw [isPlanarPair_iff] at hpl; rw [hmon] at hpl; omega
        obtain ⟨a, ha⟩ := exists_fixed_of_lt_two_mul_orbitCount hlt
        exact exists_coloring_step_peel hpl hinv hne hev hdiff ha ihType

/-- **Existence of a normalized checkerboard colouring** on any planar tangle/wiring diagram. -/
theorem exists_checkerboard_of_isPlanarWiring {k n : ℕ} {wiring : Perm (HalfEdge k n)}
    (hplanar : IsPlanarWiring wiring)
    (hinv : ∀ h, wiring (wiring h) = h) (hne : ∀ h, wiring h ≠ h) :
    ∃ rc : HalfEdge k n → Color,
      (∀ h, rc (wiring h) = (rc h).flip) ∧
      (∀ i s, rc (.inr (i, s + 1)) = (rc (.inr (i, s))).flip) ∧
      (∀ b : Fin (2 * k), rc (.inl b) = if b.val % 2 = 0 then .green else .red) := by
  obtain ⟨col, hcol0, hcol1⟩ := exists_bipartite_coloring_of_isPlanarPair
    ((isPlanarWiring_iff wiring).mp hplanar) hinv hne
    (even_minimalPeriod_diagramRotation k n)
  let flipAll : Bool := if hk : 0 < 2 * k then col (.inl ⟨0, hk⟩) else false
  let col' : HalfEdge k n → Bool := fun h => xor (col h) flipAll
  have hcol'0 : ∀ h, col' (diagramRotation k n h) = !col' h := fun h => by
    dsimp only [col']; rw [hcol0 h]; cases col h <;> cases flipAll <;> rfl
  have hcol'1 : ∀ h, col' (wiring h) = !col' h := fun h => by
    dsimp only [col']; rw [hcol1 h]; cases col h <;> cases flipAll <;> rfl
  have hbd : ∀ b : Fin (2 * k), col' (.inl b) = decide (b.val % 2 = 1) := by
    intro b
    have hk : 0 < 2 * k := Nat.pos_of_ne_zero (fun h0 => by have := b.isLt; omega)
    have hzero : col' (.inl ⟨0, hk⟩) = false := by simp [col', flipAll, hk]
    have hsucc : ∀ (m : ℕ) (hm : m < 2 * k), col' (.inl ⟨m, hm⟩) = decide (m % 2 = 1) := by
      intro m
      induction m with
      | zero => intro hm; simpa using hzero
      | succ m ihm =>
        intro hm
        have hm' : m < 2 * k := by omega
        have hrot : diagramRotation k n (.inl ⟨m + 1, hm⟩) = .inl ⟨m, hm'⟩ := by
          simp only [diagramRotation_inl, Sum.inl.injEq]
          apply (finRotate (2 * k)).injective
          rw [perm_apply_inv]; apply Fin.ext
          simp only [finRotate_apply, Fin.val_add, Fin.val_one']
          have hgt1 : 1 < 2 * k := by omega
          rw [Nat.mod_eq_of_lt hgt1, Nat.mod_eq_of_lt hm]
        have hstep := hcol'0 (.inl ⟨m + 1, hm⟩)
        rw [hrot, ihm hm'] at hstep
        have : col' (.inl ⟨m + 1, hm⟩) = !decide (m % 2 = 1) := by
          cases h : col' (.inl ⟨m + 1, hm⟩) <;> simp_all
        rw [this]
        rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [Nat.add_mod, h]
    exact hsucc b.val b.isLt
  refine ⟨fun h => if col' h then .red else .green, ?_, ?_, ?_⟩
  · intro h; dsimp only; rw [hcol'1 h]; cases col' h <;> simp
  · intro i s
    have hrot : diagramRotation k n (.inr (i, s)) = .inr (i, s + 1) := by
      simp only [diagramRotation_inr, Sum.inr.injEq, Prod.mk.injEq, true_and]
      fin_cases s <;> decide
    have hstep := hcol'0 (.inr (i, s)); rw [hrot] at hstep
    dsimp only; rw [hstep]; cases col' (.inr (i, s)) <;> simp
  · intro b; dsimp only; rw [hbd b]; rcases Nat.mod_two_eq_zero_or_one b.val with h | h <;> simp [h]

/-- Uniqueness of a normalized checkerboard colouring on the connected component of a fixed
half-edge (in particular, unique on any connected planar tangle diagram with `k > 0`). -/
theorem eq_checkerboard_of_mem_monodromyOrbit {k n : ℕ} {wiring : Perm (HalfEdge k n)}
    {rc₁ rc₂ : HalfEdge k n → Color}
    (h1w : ∀ h, rc₁ (wiring h) = (rc₁ h).flip)
    (h2w : ∀ h, rc₂ (wiring h) = (rc₂ h).flip)
    (h1c : ∀ i s, rc₁ (.inr (i, s + 1)) = (rc₁ (.inr (i, s))).flip)
    (h2c : ∀ i s, rc₂ (.inr (i, s + 1)) = (rc₂ (.inr (i, s))).flip)
    (h1b : ∀ b : Fin (2 * k), rc₁ (.inl b) = if b.val % 2 = 0 then .green else .red)
    (h2b : ∀ b : Fin (2 * k), rc₂ (.inl b) = if b.val % 2 = 0 then .green else .red)
    {h₀ h : HalfEdge k n} (h0 : rc₁ h₀ = rc₂ h₀)
    (horb : h ∈ MulAction.orbit (Subgroup.closure {diagramRotation k n, wiring}) h₀) :
    rc₁ h = rc₂ h := by
  have hrot_flip : ∀ (rc : HalfEdge k n → Color),
      (∀ i s, rc (.inr (i, s + 1)) = (rc (.inr (i, s))).flip) →
      (∀ b : Fin (2 * k), rc (.inl b) = if b.val % 2 = 0 then .green else .red) →
      ∀ x, rc (diagramRotation k n x) = (rc x).flip := by
    intro rc hc hb x
    rcases x with b | ⟨i, s⟩
    · rw [diagramRotation_inl, hb, hb]
      have hpos : 0 < 2 * k := Nat.pos_of_ne_zero (fun h0 => by have := b.isLt; omega)
      have hfr := congrArg Fin.val (perm_apply_inv (finRotate (2 * k)) b)
      simp only [finRotate_apply, Fin.val_add, Fin.val_one'] at hfr
      have hgt1 : 1 < 2 * k := by omega
      rw [Nat.mod_eq_of_lt hgt1] at hfr
      set y := ((finRotate (2 * k))⁻¹ b).val
      by_cases hy : y + 1 = 2 * k
      · rw [hy, Nat.mod_self] at hfr
        have hodd : y % 2 = 1 := by omega
        simp [← hfr, hodd]
      · have hlt : y + 1 < 2 * k := by have := ((finRotate (2 * k))⁻¹ b).isLt; omega
        rw [Nat.mod_eq_of_lt hlt] at hfr
        rcases Nat.mod_two_eq_zero_or_one y with hm | hm <;> simp [← hfr, Nat.add_mod, hm]
    · have hrot : diagramRotation k n (.inr (i, s)) = .inr (i, s + 1) := by
        simp only [diagramRotation_inr, Sum.inr.injEq, Prod.mk.injEq, true_and]
        fin_cases s <;> decide
      rw [hrot, hc]
  have h1r := hrot_flip rc₁ h1c h1b
  have h2r := hrot_flip rc₂ h2c h2b
  rcases horb with ⟨⟨g, hg⟩, rfl⟩
  have hiff : ∀ h₀, rc₁ (g h₀) = rc₂ (g h₀) ↔ rc₁ h₀ = rc₂ h₀ := by
    refine Subgroup.closure_induction
      (p := fun g _ => ∀ h₀, rc₁ (g h₀) = rc₂ (g h₀) ↔ rc₁ h₀ = rc₂ h₀) ?_ ?_ ?_ ?_ hg
    · intro s hs x
      rcases hs with h | h
      · rw [h, h1r, h2r]; cases rc₁ x <;> cases rc₂ x <;> simp
      · rw [h, h1w, h2w]; cases rc₁ x <;> cases rc₂ x <;> simp
    · intro x; rfl
    · intro g₁ g₂ _ _ ih₁ ih₂ x; exact (ih₁ (g₂ x)).trans (ih₂ x)
    · intro g _ ih x; simpa [perm_apply_inv] using (ih (g⁻¹ x)).symm
  exact (hiff h₀).mpr h0

end Papers.arxiv_math_0606542
