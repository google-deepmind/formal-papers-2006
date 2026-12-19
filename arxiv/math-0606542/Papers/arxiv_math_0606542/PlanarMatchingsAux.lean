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
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.Splice
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Auxiliary Lemmas for Contracting Inner 2-Cycles in Planar Matchings

This internal helper module supports `Papers.arxiv_math_0606542.PlanarMatchings` by proving
`isPlanarPair_of_innerTwoCycles`: contracting all inner 2-cycles of a planar ribbon graph
`(σ₀, σ₁)` on `Fin (2 * k) ⊕ β` preserves spherical planarity and produces a planar pair
`((finRotate (2 * k))⁻¹, m)` with the induced outer matching `m`.
-/

public section

namespace Papers.arxiv_math_0606542

open Equiv Equiv.Perm TauCeti

/-- Predicate expressing that `m` is the outer matching induced by stepping via `ρ₀ * σ₁` on
`Fin (2 * k) ⊕ β`. -/
def IsOuterMatch {k : ℕ} {β : Type} (ρ₀ σ₁ : Perm (Fin (2 * k) ⊕ β))
    (m : Fin (2 * k) → Fin (2 * k)) : Prop :=
  ∀ b : Fin (2 * k), ∃ t : ℕ, 0 < t ∧
    ((ρ₀ * σ₁) ^ t) (.inl b) = .inl (m b) ∧
    ∀ d : ℕ, 0 < d → d < t → ∃ w : β, ((ρ₀ * σ₁) ^ d) (.inl b) = .inr w

/-- Definitional unfolding of `IsOuterMatch`. -/
theorem isOuterMatch_iff {k : ℕ} {β : Type} (ρ₀ σ₁ : Perm (Fin (2 * k) ⊕ β))
    (m : Fin (2 * k) → Fin (2 * k)) :
    IsOuterMatch ρ₀ σ₁ m ↔
      ∀ b : Fin (2 * k), ∃ t : ℕ, 0 < t ∧
        ((ρ₀ * σ₁) ^ t) (.inl b) = .inl (m b) ∧
        ∀ d : ℕ, 0 < d → d < t → ∃ w : β, ((ρ₀ * σ₁) ^ d) (.inl b) = .inr w :=
  Iff.rfl

/-! ### Base Case and Inner 2-Cycle Removal Helpers -/

private theorem pm_inner_base {k : ℕ} {β : Type} [IsEmpty β]
    {m : Perm (Fin (2 * k))} {σ₀ σ₁ ρ₀ : Perm (Fin (2 * k) ⊕ β)}
    (hplanar : IsPlanarPair σ₀ σ₁)
    (hσ₀_inl : ∀ b : Fin (2 * k), σ₀ (.inl b) = .inl ((finRotate (2 * k))⁻¹ b))
    (hρ₀_inl : ∀ b : Fin (2 * k), ρ₀ (.inl b) = .inl b)
    (houter : IsOuterMatch ρ₀ σ₁ m) :
    IsPlanarPair (finRotate (2 * k))⁻¹ m := by
  let e : Fin (2 * k) ⊕ β ≃ Fin (2 * k) := Equiv.sumEmpty (Fin (2 * k)) β
  have he_σ₀ : e.permCongr σ₀ = (finRotate (2 * k))⁻¹ := by
    ext b; simp [e, Equiv.permCongr_apply, hσ₀_inl]
  have he_σ₁ : e.permCongr σ₁ = m := by
    ext b
    obtain ⟨t, ht_pos, hmt, hmid⟩ := houter b
    have ht1 : t = 1 := by
      by_contra hne1
      obtain ⟨w, _⟩ := hmid 1 (by omega) (by omega)
      exact IsEmpty.false w
    rw [ht1, pow_one, Perm.mul_apply] at hmt
    cases hσ : σ₁ (.inl b) with
    | inl b' =>
      rw [hσ, hρ₀_inl] at hmt
      have hb' : b' = m b := Sum.inl.inj hmt
      simp [e, Equiv.permCongr_apply, hσ, hb']
    | inr w => exact (IsEmpty.false w).elim
  have h := (isPlanarPair_permCongr e).mpr hplanar
  rwa [he_σ₀, he_σ₁] at h

private def pmRemoveEquiv {k : ℕ} {β : Type} (u₀ v₀ : β) :
    {z : Fin (2 * k) ⊕ β // z ≠ .inr u₀ ∧ z ≠ .inr v₀} ≃
      Fin (2 * k) ⊕ {w : β // w ≠ u₀ ∧ w ≠ v₀} where
  toFun
    | ⟨.inl b, _⟩ => .inl b
    | ⟨.inr w, hp⟩ => .inr ⟨w, fun hw => hp.left (by simp [hw]),
        fun hw => hp.right (by simp [hw])⟩
  invFun
    | .inl b => ⟨.inl b, by simp, by simp⟩
    | .inr w => ⟨.inr w.val, fun h => w.property.left (Sum.inr.inj h),
        fun h => w.property.right (Sum.inr.inj h)⟩
  left_inv := fun ⟨s, _⟩ => by cases s <;> rfl
  right_inv := fun s => by cases s <;> rfl

private def pmSwapInrMul {k : ℕ} {β : Type} [DecidableEq β]
    (σ₀ : Perm (Fin (2 * k) ⊕ β)) (u₀ v₀ : β) : Perm (Fin (2 * k) ⊕ β) :=
  Equiv.swap (.inr u₀) (.inr v₀) * σ₀

private theorem pm_sigma0_ext_props {k : ℕ} {β : Type} [Finite β] [DecidableEq β]
    {σ₀ : Perm (Fin (2 * k) ⊕ β)} {u₀ v₀ : β} (hv₀_ne : v₀ ≠ u₀)
    (hσ₀_u : σ₀ (.inr u₀) = .inr v₀) (hσ₀_v : σ₀ (.inr v₀) = .inr u₀) :
    let u : Fin (2 * k) ⊕ β := .inr u₀
    let v : Fin (2 * k) ⊕ β := .inr v₀
    let σ₀_ext : Perm (Fin (2 * k) ⊕ β) := pmSwapInrMul σ₀ u₀ v₀
    ∃ (hu : σ₀_ext u = u) (hv : σ₀_ext v = v),
      (∀ z, z ≠ u → z ≠ v → σ₀_ext z = σ₀ z) ∧
      orbitCount (restrictTwoFixed σ₀_ext hu hv) + 1 = orbitCount σ₀ := by
  intro u v σ₀_ext
  have huv : u ≠ v := fun h => hv₀_ne (Sum.inr.inj h).symm
  have hu : σ₀_ext u = u := by simp [σ₀_ext, pmSwapInrMul, u, hσ₀_u]
  have hv : σ₀_ext v = v := by simp [σ₀_ext, pmSwapInrMul, v, hσ₀_v]
  refine ⟨hu, hv, ?_, ?_⟩
  · intro z hzu hzv
    have h1 : σ₀ z ≠ .inr u₀ := fun h => hzv (σ₀.injective (h.trans hσ₀_v.symm))
    have h2 : σ₀ z ≠ .inr v₀ := fun h => hzu (σ₀.injective (h.trans hσ₀_u.symm))
    simp [σ₀_ext, pmSwapInrMul, Equiv.swap_apply_of_ne_of_ne h1 h2]
  · have h1 : orbitCount σ₀ + 1 = orbitCount σ₀_ext := by
      have hsc : σ₀.SameCycle u v := ⟨1, by simp [u, v, hσ₀_u]⟩
      exact (orbitCount_swap_mul_of_sameCycle huv hsc).symm
    have h2 : orbitCount (restrictTwoFixed σ₀_ext hu hv) + 2 = orbitCount σ₀_ext :=
      orbitCount_restrictTwoFixed huv σ₀_ext hu hv
    omega

private theorem pm_sigma0_conj_props {k : ℕ} {β : Type} [DecidableEq β]
    {σ₀ : Perm (Fin (2 * k) ⊕ β)} {u₀ v₀ : β}
    (hσ₀_inl : ∀ b : Fin (2 * k), σ₀ (.inl b) = .inl ((finRotate (2 * k))⁻¹ b))
    (hσ₀_inr : ∀ w : β, ∃ w' : β, w' ≠ w ∧ σ₀ (.inr w) = .inr w' ∧ σ₀ (.inr w') = .inr w)
    (hσ₀_u : σ₀ (.inr u₀) = .inr v₀) (hσ₀_v : σ₀ (.inr v₀) = .inr u₀)
    {hu : (pmSwapInrMul σ₀ u₀ v₀) (.inr u₀) = .inr u₀}
    {hv : (pmSwapInrMul σ₀ u₀ v₀) (.inr v₀) = .inr v₀}
    (hother : ∀ z, z ≠ .inr u₀ → z ≠ .inr v₀ → (pmSwapInrMul σ₀ u₀ v₀) z = σ₀ z) :
    let eα' := pmRemoveEquiv (k := k) u₀ v₀
    let σ₀' := eα'.permCongr (restrictTwoFixed (pmSwapInrMul σ₀ u₀ v₀) hu hv)
    (∀ b : Fin (2 * k), σ₀' (.inl b) = .inl ((finRotate (2 * k))⁻¹ b)) ∧
    (∀ w : {w : β // w ≠ u₀ ∧ w ≠ v₀}, ∃ w' : {w : β // w ≠ u₀ ∧ w ≠ v₀},
      w' ≠ w ∧ σ₀' (.inr w) = .inr w' ∧ σ₀' (.inr w') = .inr w) := by
  intro eα' σ₀'
  let τ₀ := restrictTwoFixed (pmSwapInrMul σ₀ u₀ v₀) hu hv
  constructor
  · intro b
    have hne_u : (Sum.inl b : Fin (2 * k) ⊕ β) ≠ .inr u₀ := by simp
    have hne_v : (Sum.inl b : Fin (2 * k) ⊕ β) ≠ .inr v₀ := by simp
    have hval : (τ₀ ⟨.inl b, hne_u, hne_v⟩).val = .inl ((finRotate (2 * k))⁻¹ b) := by
      rw [restrictTwoFixed_apply_val, hother _ hne_u hne_v, hσ₀_inl]
    have hτ : τ₀ ⟨.inl b, hne_u, hne_v⟩ =
        ⟨.inl ((finRotate (2 * k))⁻¹ b), by simp, by simp⟩ := Subtype.ext hval
    simp [σ₀', Equiv.permCongr_apply, eα', pmRemoveEquiv, τ₀, hτ]
  · intro w
    obtain ⟨w', hw'_ne, hσw, hσw'⟩ := hσ₀_inr w.val
    have hw'_ne_u : w' ≠ u₀ := fun h => w.property.right (by
      have := hσw'; rw [h, hσ₀_u] at this; exact (Sum.inr.inj this).symm)
    have hw'_ne_v : w' ≠ v₀ := fun h => w.property.left (by
      have := hσw'; rw [h, hσ₀_v] at this; exact (Sum.inr.inj this).symm)
    let w's : {w : β // w ≠ u₀ ∧ w ≠ v₀} := ⟨w', hw'_ne_u, hw'_ne_v⟩
    refine ⟨w's, fun h => hw'_ne (congrArg Subtype.val h), ?_, ?_⟩
    · have h1 : (Sum.inr w.val : Fin (2 * k) ⊕ β) ≠ .inr u₀ :=
        fun h => w.property.left (Sum.inr.inj h)
      have h2 : (Sum.inr w.val : Fin (2 * k) ⊕ β) ≠ .inr v₀ :=
        fun h => w.property.right (Sum.inr.inj h)
      have hval : (τ₀ ⟨.inr w.val, h1, h2⟩).val = .inr w' := by
        rw [restrictTwoFixed_apply_val, hother _ h1 h2, hσw]
      have hτ : τ₀ ⟨.inr w.val, h1, h2⟩ = ⟨.inr w',
          fun h => hw'_ne_u (Sum.inr.inj h), fun h => hw'_ne_v (Sum.inr.inj h)⟩ := Subtype.ext hval
      simp [σ₀', Equiv.permCongr_apply, eα', pmRemoveEquiv, τ₀, hτ, w's]
    · have h1 : (Sum.inr w' : Fin (2 * k) ⊕ β) ≠ .inr u₀ := fun h => hw'_ne_u (Sum.inr.inj h)
      have h2 : (Sum.inr w' : Fin (2 * k) ⊕ β) ≠ .inr v₀ := fun h => hw'_ne_v (Sum.inr.inj h)
      have hval : (τ₀ ⟨.inr w', h1, h2⟩).val = .inr w.val := by
        rw [restrictTwoFixed_apply_val, hother _ h1 h2, hσw']
      have hτ : τ₀ ⟨.inr w', h1, h2⟩ = ⟨.inr w.val,
          fun h => w.property.left (Sum.inr.inj h), fun h => w.property.right (Sum.inr.inj h)⟩ :=
        Subtype.ext hval
      simp [σ₀', Equiv.permCongr_apply, eα', pmRemoveEquiv, τ₀, hτ, w's]

private theorem pm_exists_rho0_prime {k : ℕ} {β : Type} [DecidableEq β]
    {σ₀ ρ₀ : Perm (Fin (2 * k) ⊕ β)} {u₀ v₀ : β}
    (hρ₀_inl : ∀ b : Fin (2 * k), ρ₀ (.inl b) = .inl b)
    (hρ₀_inr : ∀ w : β, ρ₀ (.inr w) = σ₀ (.inr w))
    {hu : (pmSwapInrMul σ₀ u₀ v₀) (.inr u₀) = .inr u₀}
    {hv : (pmSwapInrMul σ₀ u₀ v₀) (.inr v₀) = .inr v₀}
    (hother : ∀ z, z ≠ .inr u₀ → z ≠ .inr v₀ → (pmSwapInrMul σ₀ u₀ v₀) z = σ₀ z)
    (hσ₀'_inr : ∀ w : {w : β // w ≠ u₀ ∧ w ≠ v₀}, ∃ w' : {w : β // w ≠ u₀ ∧ w ≠ v₀},
      w' ≠ w ∧
        ((pmRemoveEquiv (k := k) u₀ v₀).permCongr
          (restrictTwoFixed (pmSwapInrMul σ₀ u₀ v₀) hu hv)) (.inr w) = .inr w' ∧
        ((pmRemoveEquiv (k := k) u₀ v₀).permCongr
          (restrictTwoFixed (pmSwapInrMul σ₀ u₀ v₀) hu hv)) (.inr w') = .inr w) :
    let eα' := pmRemoveEquiv (k := k) u₀ v₀
    let σ₀' := eα'.permCongr (restrictTwoFixed (pmSwapInrMul σ₀ u₀ v₀) hu hv)
    ∃ ρ₀' : Perm (Fin (2 * k) ⊕ {w : β // w ≠ u₀ ∧ w ≠ v₀}),
      (∀ b : Fin (2 * k), ρ₀' (.inl b) = .inl b) ∧
      (∀ w : {w : β // w ≠ u₀ ∧ w ≠ v₀}, ρ₀' (.inr w) = σ₀' (.inr w)) ∧
      (∀ z : {z : Fin (2 * k) ⊕ β // z ≠ .inr u₀ ∧ z ≠ .inr v₀},
        (eα'.symm (ρ₀' (eα' z))).val = ρ₀ z.val) := by
  classical
  intro eα' σ₀'
  let τ₀ := restrictTwoFixed (pmSwapInrMul σ₀ u₀ v₀) hu hv
  let ρ₀' : Perm (Fin (2 * k) ⊕ {w : β // w ≠ u₀ ∧ w ≠ v₀}) :=
    Perm.sumCongr (1 : Perm (Fin (2 * k)))
      { toFun := fun w => (hσ₀'_inr w).choose
        invFun := fun w => (hσ₀'_inr w).choose
        left_inv := fun w => by
          have h1 := (hσ₀'_inr w).choose_spec
          have h2 := (hσ₀'_inr (hσ₀'_inr w).choose).choose_spec
          exact Sum.inr.inj (h2.right.left.symm.trans h1.right.right)
        right_inv := fun w => by
          have h1 := (hσ₀'_inr w).choose_spec
          have h2 := (hσ₀'_inr (hσ₀'_inr w).choose).choose_spec
          exact Sum.inr.inj (h2.right.left.symm.trans h1.right.right) }
  have hρ₀'_inr : ∀ w : {w : β // w ≠ u₀ ∧ w ≠ v₀}, ρ₀' (.inr w) = σ₀' (.inr w) := fun w =>
    (hσ₀'_inr w).choose_spec.right.left.symm
  refine ⟨ρ₀', fun _ => rfl, hρ₀'_inr, fun z => ?_⟩
  cases hz : z.val with
  | inl b =>
    have hz' : z = ⟨.inl b, by simp, by simp⟩ := Subtype.ext hz
    rw [hz', hρ₀_inl]; simp [eα', pmRemoveEquiv, ρ₀']
  | inr w =>
    have h1 : w ≠ u₀ := fun h => z.property.left (by rw [hz, h])
    have h2 : w ≠ v₀ := fun h => z.property.right (by rw [hz, h])
    have hz' : z = ⟨.inr w, fun h => h1 (Sum.inr.inj h), fun h => h2 (Sum.inr.inj h)⟩ :=
      Subtype.ext hz
    rw [hz']
    have hstep : eα' ⟨.inr w, fun h => h1 (Sum.inr.inj h), fun h => h2 (Sum.inr.inj h)⟩ =
        .inr ⟨w, h1, h2⟩ := rfl
    rw [hstep, hρ₀'_inr]
    have hval : (eα'.symm (σ₀' (.inr ⟨w, h1, h2⟩))).val =
        (τ₀ ⟨.inr w, fun h => h1 (Sum.inr.inj h), fun h => h2 (Sum.inr.inj h)⟩).val := by
      rw [show σ₀' (.inr ⟨w, h1, h2⟩) = eα' (τ₀ (eα'.symm (.inr ⟨w, h1, h2⟩))) from rfl,
        Equiv.symm_apply_apply]; rfl
    rw [hval, restrictTwoFixed_apply_val,
      hother _ (fun h => h1 (Sum.inr.inj h)) (fun h => h2 (Sum.inr.inj h)), hρ₀_inr]

/-! ### Case 1: Isolated Loop (`σ₁ u = v`) -/

private theorem pm_loop_monodromy_helpers {α : Type*}
    {σ₀ σ₁ : Perm α} {u v : α} (hσ₀_u : σ₀ u = v) (hσ₀_v : σ₀ v = u)
    (hσ₁_u : σ₁ u = v) (hσ₁_v : σ₁ v = u)
    {τ₀ τ₁ : Perm {z : α // z ≠ u ∧ z ≠ v}}
    (hτ₀_val : ∀ z : {z : α // z ≠ u ∧ z ≠ v}, (τ₀ z).val = σ₀ z.val)
    (hτ₁_val : ∀ z : {z : α // z ≠ u ∧ z ≠ v}, (τ₁ z).val = σ₁ z.val) :
    let G := Subgroup.closure ({σ₀, σ₁} : Set (Perm α))
    let G' := Subgroup.closure ({τ₀, τ₁} : Set (Perm {z : α // z ≠ u ∧ z ≠ v}))
    (∀ g ∈ G, ∀ z : {z : α // z ≠ u ∧ z ≠ v}, g z.val ≠ u ∧ g z.val ≠ v) ∧
    (∀ g' ∈ G', ∀ z : {z : α // z ≠ u ∧ z ≠ v}, (g' z).val ∈ MulAction.orbit G z.val) := by
  intro G G'
  have hG_uv : ∀ g ∈ G, ∀ z, (z = u ∨ z = v) ↔ (g z = u ∨ g z = v) := by
    intro g hg
    refine Subgroup.closure_induction
      (p := fun g _ => ∀ z, (z = u ∨ z = v) ↔ (g z = u ∨ g z = v)) ?_ ?_ ?_ ?_ hg
    · intro s hs z
      rcases hs with h | h
      · rw [h]; constructor
        · rintro (rfl | rfl)
          · exact Or.inr hσ₀_u
          · exact Or.inl hσ₀_v
        · rintro (h' | h')
          · exact Or.inr (σ₀.injective (h'.trans hσ₀_v.symm))
          · exact Or.inl (σ₀.injective (h'.trans hσ₀_u.symm))
      · rw [h]; constructor
        · rintro (rfl | rfl)
          · exact Or.inr hσ₁_u
          · exact Or.inl hσ₁_v
        · rintro (h' | h')
          · exact Or.inr (σ₁.injective (h'.trans hσ₁_v.symm))
          · exact Or.inl (σ₁.injective (h'.trans hσ₁_u.symm))
    · intro z; exact Iff.rfl
    · intro g₁ g₂ _ _ ih₁ ih₂ z; exact (ih₂ z).trans (ih₁ (g₂ z))
    · intro g _ ih z
      have h := ih (g⁻¹ z); rw [perm_apply_inv] at h; exact h.symm
  have hσ₀_mem : σ₀ ∈ G := Subgroup.subset_closure (by simp)
  have hσ₁_mem : σ₁ ∈ G := Subgroup.subset_closure (by simp)
  refine ⟨fun g hg z => ?_, fun g' hg' => ?_⟩
  · have h := (hG_uv g hg z.val).not; push Not at h; exact h.mp z.property
  · refine Subgroup.closure_induction
      (p := fun g' _ => ∀ z : {z : α // z ≠ u ∧ z ≠ v}, (g' z).val ∈ MulAction.orbit G z.val)
      ?_ ?_ ?_ ?_ hg'
    · intro s hs z
      rcases hs with h | h
      · rw [h, hτ₀_val]; exact ⟨⟨σ₀, hσ₀_mem⟩, rfl⟩
      · rw [h, hτ₁_val]; exact ⟨⟨σ₁, hσ₁_mem⟩, rfl⟩
    · intro z; exact MulAction.mem_orbit_self z.val
    · intro g₁ g₂ _ _ ih₁ ih₂ z; exact MulAction.orbit_eq_iff.mpr (ih₂ z) ▸ ih₁ (g₂ z)
    · intro g _ ih z
      have h := ih (g⁻¹ z); rw [perm_apply_inv] at h; exact MulAction.mem_orbit_symm.mp h

private theorem pm_loop_monodromy_eq {α : Type*} [Finite α]
    {σ₀ σ₁ : Perm α} {u v : α} (hσ₀_u : σ₀ u = v) (hσ₀_v : σ₀ v = u)
    (hσ₁_u : σ₁ u = v) (hσ₁_v : σ₁ v = u)
    {τ₀ τ₁ : Perm {z : α // z ≠ u ∧ z ≠ v}}
    (hτ₀_val : ∀ z : {z : α // z ≠ u ∧ z ≠ v}, (τ₀ z).val = σ₀ z.val)
    (hτ₁_val : ∀ z : {z : α // z ≠ u ∧ z ≠ v}, (τ₁ z).val = σ₁ z.val) :
    Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure {τ₀, τ₁}) {z : α // z ≠ u ∧ z ≠ v}) +
      1 = Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure {σ₀, σ₁}) α) := by
  classical
  let α' := {z : α // z ≠ u ∧ z ≠ v}
  let G := Subgroup.closure ({σ₀, σ₁} : Set (Perm α))
  let G' := Subgroup.closure ({τ₀, τ₁} : Set (Perm α'))
  obtain ⟨hG_mem, hfwd⟩ := pm_loop_monodromy_helpers hσ₀_u hσ₀_v hσ₁_u hσ₁_v hτ₀_val hτ₁_val
  have hσ₀_mem : σ₀ ∈ G := Subgroup.subset_closure (by simp)
  have hτ₀_mem : τ₀ ∈ G' := Subgroup.subset_closure (by simp)
  have hτ₁_mem : τ₁ ∈ G' := Subgroup.subset_closure (by simp)
  have hbwd : ∀ (g : Perm α) (hg : g ∈ G) (z : α'),
      (⟨g z.val, hG_mem g hg z⟩ : α') ∈ MulAction.orbit G' z := by
    intro g hg
    refine Subgroup.closure_induction
      (p := fun g hg => ∀ z : α', (⟨g z.val, hG_mem g hg z⟩ : α') ∈ MulAction.orbit G' z)
      ?_ ?_ ?_ ?_ hg
    · intro s hs z
      rcases hs with h | h
      · subst s
        exact ⟨⟨τ₀, hτ₀_mem⟩, Subtype.ext (by
          -- unfold permutation action on α'
          change (τ₀ z).val = σ₀ z.val; exact hτ₀_val z)⟩
      · subst s
        exact ⟨⟨τ₁, hτ₁_mem⟩, Subtype.ext (by
          -- unfold permutation action on α'
          change (τ₁ z).val = σ₁ z.val; exact hτ₁_val z)⟩
    · intro z; exact MulAction.mem_orbit_self z
    · intro g₁ g₂ hg₁ hg₂ ih₁ ih₂ z
      exact MulAction.orbit_eq_iff.mpr (ih₂ z) ▸ ih₁ ⟨g₂ z.val, hG_mem g₂ hg₂ z⟩
    · intro g hg ih z
      have h := ih ⟨g⁻¹ z.val, hG_mem g⁻¹ (inv_mem hg) z⟩
      have heq : (⟨g (g⁻¹ z.val), hG_mem g hg ⟨g⁻¹ z.val, hG_mem g⁻¹ (inv_mem hg) z⟩⟩ : α') = z :=
        Subtype.ext (perm_apply_inv g z.val)
      rw [heq] at h; exact MulAction.mem_orbit_symm.mp h
  let invF : α → MulAction.orbitRel.Quotient G' α' ⊕ Unit := fun z =>
    if hz : z ≠ u ∧ z ≠ v then .inl (Quotient.mk _ ⟨z, hz⟩) else .inr ()
  let toF : MulAction.orbitRel.Quotient G' α' ⊕ Unit → MulAction.orbitRel.Quotient G α
    | .inl q => Quotient.liftOn q (fun z => Quotient.mk _ z.val)
        (fun x y ⟨⟨g', hg'⟩, h⟩ => by
          apply Quotient.sound
          have h' : (g' y).val = x.val := congrArg Subtype.val h
          rw [← h']; exact hfwd g' hg' y)
    | .inr () => Quotient.mk _ u
  let eQ : MulAction.orbitRel.Quotient G' α' ⊕ Unit ≃ MulAction.orbitRel.Quotient G α :=
    { toFun := toF
      invFun := Quotient.lift invF (fun x y ⟨⟨g, hg⟩, h⟩ => by
        have h' : g y = x := h
        by_cases hy : y ≠ u ∧ y ≠ v
        · have hx : x ≠ u ∧ x ≠ v := by rw [← h']; exact hG_mem g hg ⟨y, hy⟩
          simp only [invF, dite_eq_left hx, dite_eq_left hy]
          congr 1; apply Quotient.sound
          have hmem := hbwd g hg ⟨y, hy⟩
          have hsub : (⟨g y, hG_mem g hg ⟨y, hy⟩⟩ : α') = ⟨x, hx⟩ := Subtype.ext h'
          rwa [hsub] at hmem
        · have hx : ¬ (x ≠ u ∧ x ≠ v) := by
            intro hx'
            have hinv := hG_mem g⁻¹ (inv_mem hg) ⟨x, hx'⟩
            -- unfold subtype value for g⁻¹ x
            change g⁻¹ x ≠ u ∧ g⁻¹ x ≠ v at hinv
            rw [← h', perm_inv_apply] at hinv; exact hy hinv
          simp only [invF, dite_eq_right hx, dite_eq_right hy])
      left_inv := fun s => by
        rcases s with q | ⟨⟩
        · induction q using Quotient.inductionOn with | _ z => simp [toF, invF, z.property]
        · simp [toF, invF]
      right_inv := fun q => by
        induction q using Quotient.inductionOn with
        | _ z =>
          -- unfold Quotient.lift on representative z
          change toF (invF z) = Quotient.mk _ z
          by_cases hz : z ≠ u ∧ z ≠ v
          · simp [toF, invF, hz]
          · simp only [invF, hz, ↓reduceDIte, toF]
            apply Quotient.sound
            have huv_or : z = u ∨ z = v := by
              by_contra hnot; push Not at hnot; exact hz hnot
            rcases huv_or with rfl | rfl
            · exact MulAction.mem_orbit_self _
            · exact ⟨⟨σ₀, hσ₀_mem⟩, hσ₀_v⟩ }
  have : Finite (MulAction.orbitRel.Quotient G' α') := Quotient.finite _
  have hc := Nat.card_congr eQ
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Unit), Fintype.card_unit] at hc
  exact hc

private theorem pm_loop_step {k : ℕ} {β : Type} [Finite β] [DecidableEq β]
    {m : Perm (Fin (2 * k))} {σ₀ σ₁ ρ₀ : Perm (Fin (2 * k) ⊕ β)} {u₀ v₀ : β}
    (hplanar : IsPlanarPair σ₀ σ₁)
    (hσ₁_inv : ∀ x, σ₁ (σ₁ x) = x) (hσ₁_ne : ∀ x, σ₁ x ≠ x)
    (hv₀_ne : v₀ ≠ u₀) (hσ₀_u : σ₀ (.inr u₀) = .inr v₀) (hσ₀_v : σ₀ (.inr v₀) = .inr u₀)
    (hloop : σ₁ (.inr u₀) = .inr v₀)
    {hu : (pmSwapInrMul σ₀ u₀ v₀) (.inr u₀) = .inr u₀}
    {hv : (pmSwapInrMul σ₀ u₀ v₀) (.inr v₀) = .inr v₀}
    (hσ₀_other : ∀ z, z ≠ .inr u₀ → z ≠ .inr v₀ → (pmSwapInrMul σ₀ u₀ v₀) z = σ₀ z)
    (hτ₀_oc : orbitCount (restrictTwoFixed (pmSwapInrMul σ₀ u₀ v₀) hu hv) + 1 =
      orbitCount σ₀)
    {ρ₀' : Perm (Fin (2 * k) ⊕ {w : β // w ≠ u₀ ∧ w ≠ v₀})}
    (hρ₀'_embed : ∀ z : {z : Fin (2 * k) ⊕ β // z ≠ .inr u₀ ∧ z ≠ .inr v₀},
      ((pmRemoveEquiv (k := k) u₀ v₀).symm (ρ₀' (pmRemoveEquiv (k := k) u₀ v₀ z))).val = ρ₀ z.val)
    (houter : IsOuterMatch ρ₀ σ₁ m) :
    let eα' := pmRemoveEquiv (k := k) u₀ v₀
    let σ₀' := eα'.permCongr (restrictTwoFixed (pmSwapInrMul σ₀ u₀ v₀) hu hv)
    ∃ σ₁' : Perm (Fin (2 * k) ⊕ {w : β // w ≠ u₀ ∧ w ≠ v₀}),
      IsPlanarPair σ₀' σ₁' ∧ (∀ x, σ₁' (σ₁' x) = x) ∧ (∀ x, σ₁' x ≠ x) ∧
      IsOuterMatch ρ₀' σ₁' m := by
  intro eα' σ₀'
  let u : Fin (2 * k) ⊕ β := .inr u₀
  let v : Fin (2 * k) ⊕ β := .inr v₀
  have huv : u ≠ v := fun h => hv₀_ne (Sum.inr.inj h).symm
  have hσ₁_v : σ₁ v = u := by dsimp only [u, v]; rw [← hloop, hσ₁_inv]
  let α' := {z : Fin (2 * k) ⊕ β // z ≠ u ∧ z ≠ v}
  let σ₀_ext : Perm (Fin (2 * k) ⊕ β) := pmSwapInrMul σ₀ u₀ v₀
  let σ₁_ext : Perm (Fin (2 * k) ⊕ β) := σ₁ * Equiv.swap u v
  have hσ₁_ext_u : σ₁_ext u = u := by simp [σ₁_ext, hσ₁_v]
  have hσ₁_ext_v : σ₁_ext v = v := by simp [σ₁_ext, u, v, hloop]
  have hσ₁_ext_other : ∀ z, z ≠ u → z ≠ v → σ₁_ext z = σ₁ z := fun z hzu hzv => by
    simp [σ₁_ext, Equiv.swap_apply_of_ne_of_ne hzu hzv]
  let τ₀ : Perm α' := restrictTwoFixed σ₀_ext hu hv
  let τ₁ : Perm α' := restrictTwoFixed σ₁_ext hσ₁_ext_u hσ₁_ext_v
  have hτ₀_val : ∀ z : α', (τ₀ z).val = σ₀ z.val := fun z => by
    rw [restrictTwoFixed_apply_val, hσ₀_other z.val z.property.left z.property.right]
  have hτ₁_val : ∀ z : α', (τ₁ z).val = σ₁ z.val := fun z => by
    rw [restrictTwoFixed_apply_val, hσ₁_ext_other z.val z.property.left z.property.right]
  have hτ₁_oc : orbitCount τ₁ + 1 = orbitCount σ₁ := by
    have h1 : orbitCount σ₁_ext = orbitCount σ₁ + 1 := orbitCount_mul_swap_twoCycle huv hloop hσ₁_v
    have h2 : orbitCount τ₁ + 2 = orbitCount σ₁_ext :=
      orbitCount_restrictTwoFixed huv σ₁_ext hσ₁_ext_u hσ₁_ext_v
    omega
  have hface_eq : σ₁ * σ₀ = σ₁_ext * σ₀_ext := by
    ext z
    by_cases hzu : z = u
    · subst z; simp only [Perm.mul_apply, u, v, hσ₀_u, hσ₁_v, σ₀_ext, hu, σ₁_ext]
      exact (hσ₁_ext_u).symm
    · by_cases hzv : z = v
      · subst z; simp only [Perm.mul_apply, u, v, hσ₀_v, hloop, σ₀_ext, hv, σ₁_ext]
        exact (hσ₁_ext_v).symm
      · have h1 : σ₀ z ≠ u := fun h => hzv (σ₀.injective (h.trans hσ₀_v.symm))
        have h2 : σ₀ z ≠ v := fun h => hzu (σ₀.injective (h.trans hσ₀_u.symm))
        simp only [Perm.mul_apply, σ₀_ext, hσ₀_other z hzu hzv, hσ₁_ext_other (σ₀ z) h1 h2]
  have hτ_face_oc : orbitCount (τ₁ * τ₀) + 2 = orbitCount (σ₁ * σ₀) := by
    have hfu : (σ₁_ext * σ₀_ext) u = u := by simp only [Perm.mul_apply, σ₀_ext, u, hu, hσ₁_ext_u]
    have hfv : (σ₁_ext * σ₀_ext) v = v := by simp only [Perm.mul_apply, σ₀_ext, v, hv, hσ₁_ext_v]
    rw [hface_eq, restrictTwoFixed_mul σ₁_ext σ₀_ext hσ₁_ext_u hσ₁_ext_v hu hv]
    exact orbitCount_restrictTwoFixed huv (σ₁_ext * σ₀_ext) hfu hfv
  have hmon_eq := pm_loop_monodromy_eq hσ₀_u hσ₀_v hloop hσ₁_v hτ₀_val hτ₁_val
  have hcard_α' : Nat.card α' + 2 = Nat.card (Fin (2 * k) ⊕ β) := card_subtype_ne_two huv
  have hplanar' : IsPlanarPair τ₀ τ₁ := by
    rw [isPlanarPair_iff] at hplanar ⊢; dsimp only [τ₀, τ₁, α', u, v, σ₀_ext] at *; omega
  let σ₁' := eα'.permCongr τ₁
  refine ⟨σ₁', (isPlanarPair_permCongr eα').mpr hplanar', ?_, ?_, ?_⟩
  · intro x
    simp only [σ₁', Equiv.permCongr_apply, Equiv.symm_apply_apply]
    have hτ₁_inv : ∀ z : α', τ₁ (τ₁ z) = z := fun z =>
      Subtype.ext (by rw [hτ₁_val, hτ₁_val, hσ₁_inv])
    rw [hτ₁_inv, Equiv.apply_symm_apply]
  · intro x h
    have h1 : τ₁ (eα'.symm x) = eα'.symm x :=
      eα'.injective (by simpa [σ₁', Equiv.permCongr_apply] using h)
    exact hσ₁_ne _ ((hτ₁_val _).symm.trans (congrArg Subtype.val h1))
  · intro b
    obtain ⟨t, ht_pos, hmt, hmid⟩ := houter b
    have hstep : ∀ d : ℕ, (eα'.symm (((ρ₀' * σ₁') ^ d) (.inl b))).val =
        ((ρ₀ * σ₁) ^ d) (.inl b) := by
      intro d
      induction d with
      | zero => simp [eα', pmRemoveEquiv]
      | succ d ihd =>
        rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply]
        have h1 := hρ₀'_embed (eα'.symm (σ₁' (((ρ₀' * σ₁') ^ d) (.inl b))))
        rw [Equiv.apply_symm_apply] at h1
        rw [h1]
        have h2 : eα'.symm (σ₁' (((ρ₀' * σ₁') ^ d) (.inl b))) =
            τ₁ (eα'.symm (((ρ₀' * σ₁') ^ d) (.inl b))) := by simp [σ₁', Equiv.permCongr_apply]
        rw [h2, hτ₁_val, ihd]
    refine ⟨t, ht_pos, ?_, ?_⟩
    · have h1 := hstep t; rw [hmt] at h1
      exact eα'.symm.injective (Subtype.ext (by simpa [eα', pmRemoveEquiv] using h1))
    · intro d hd_pos hd_lt
      obtain ⟨w, hw⟩ := hmid d hd_pos hd_lt
      have h1 := hstep d; rw [hw] at h1
      cases hcur : ((ρ₀' * σ₁') ^ d) (.inl b) with
      | inl b' => rw [hcur] at h1; simp [eα', pmRemoveEquiv] at h1
      | inr w' => exact ⟨w', rfl⟩

/-! ### Case 2: Non-Loop Edge Splice (`σ₁ u ≠ v`) -/

private def pmSpliceSigma1 {α : Type*} [DecidableEq α] (σ₁ : Perm α) (u v : α) : Perm α :=
  Equiv.swap (σ₁ u) (σ₁ v) * Equiv.swap u (σ₁ u) * Equiv.swap v (σ₁ v) * σ₁

private theorem pm_splice_sigma1_props {α : Type*} [Finite α] [DecidableEq α]
    {σ₁ : Perm α} {u v : α} (huv : u ≠ v)
    (hσ₁_inv : ∀ z, σ₁ (σ₁ z) = z) (hσ₁_ne : ∀ z, σ₁ z ≠ z) (hloop : σ₁ u ≠ v) :
    let x := σ₁ u
    let y := σ₁ v
    let σ₁_ext := pmSpliceSigma1 σ₁ u v
    ∃ (hu : σ₁_ext u = u) (hv : σ₁_ext v = v),
      σ₁_ext x = y ∧ σ₁_ext y = x ∧
      (∀ z, z ≠ u → z ≠ v → z ≠ x → z ≠ y → σ₁_ext z = σ₁ z) ∧
      (∀ z : {z : α // z ≠ u ∧ z ≠ v},
        restrictTwoFixed σ₁_ext hu hv (restrictTwoFixed σ₁_ext hu hv z) = z) ∧
      (∀ z : {z : α // z ≠ u ∧ z ≠ v}, restrictTwoFixed σ₁_ext hu hv z ≠ z) ∧
      orbitCount (restrictTwoFixed σ₁_ext hu hv) + 1 = orbitCount σ₁ := by
  intro x y σ₁_ext
  have hxu : x ≠ u := hσ₁_ne u
  have hxv : x ≠ v := hloop
  have hyu : y ≠ u := fun h => hloop (by rw [← hσ₁_inv v]; exact congrArg σ₁ h.symm)
  have hyv : y ≠ v := hσ₁_ne v
  have hxy : x ≠ y := fun h => huv (σ₁.injective h)
  have hσ₁_x : σ₁ x = u := hσ₁_inv u
  have hσ₁_y : σ₁ y = v := hσ₁_inv v
  have hu : σ₁_ext u = u := by
    simp only [σ₁_ext, pmSpliceSigma1, Perm.mul_apply, ← show x = σ₁ u from rfl,
      ← show y = σ₁ v from rfl, Equiv.swap_apply_of_ne_of_ne hxv hxy, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hxu.symm hyu.symm]
  have hv : σ₁_ext v = v := by
    simp only [σ₁_ext, pmSpliceSigma1, Perm.mul_apply, ← show x = σ₁ u from rfl,
      ← show y = σ₁ v from rfl, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne huv.symm hxv.symm,
      Equiv.swap_apply_of_ne_of_ne hxv.symm hyv.symm]
  have hx : σ₁_ext x = y := by
    simp only [σ₁_ext, pmSpliceSigma1, Perm.mul_apply, hσ₁_x, ← show x = σ₁ u from rfl,
      ← show y = σ₁ v from rfl, Equiv.swap_apply_of_ne_of_ne huv hyu.symm, Equiv.swap_apply_left]
  have hy : σ₁_ext y = x := by
    simp only [σ₁_ext, pmSpliceSigma1, Perm.mul_apply, hσ₁_y, ← show x = σ₁ u from rfl,
      ← show y = σ₁ v from rfl, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hyu hxy.symm, Equiv.swap_apply_right]
  have hother : ∀ z, z ≠ u → z ≠ v → z ≠ x → z ≠ y → σ₁_ext z = σ₁ z := by
    intro z hzu hzv hzx hzy
    have h1 : σ₁ z ≠ u := fun h => hzx (by rw [← hσ₁_inv z, h])
    have h2 : σ₁ z ≠ v := fun h => hzy (by rw [← hσ₁_inv z, h])
    have h3 : σ₁ z ≠ x := fun h => hzu (by rw [← hσ₁_inv z, h, hσ₁_x])
    have h4 : σ₁ z ≠ y := fun h => hzv (by rw [← hσ₁_inv z, h, hσ₁_y])
    simp only [σ₁_ext, pmSpliceSigma1, Perm.mul_apply, ← show x = σ₁ u from rfl,
      ← show y = σ₁ v from rfl, Equiv.swap_apply_of_ne_of_ne h2 h4,
      Equiv.swap_apply_of_ne_of_ne h1 h3, Equiv.swap_apply_of_ne_of_ne h3 h4]
  have hτ₁_inv : ∀ z : {z : α // z ≠ u ∧ z ≠ v},
      restrictTwoFixed σ₁_ext hu hv (restrictTwoFixed σ₁_ext hu hv z) = z := fun z => by
    apply Subtype.ext
    rw [restrictTwoFixed_apply_val, restrictTwoFixed_apply_val]
    by_cases hzx : z.val = x
    · rw [hzx, hx, hy]
    · by_cases hzy : z.val = y
      · rw [hzy, hy, hx]
      · have h1 : σ₁ z.val ≠ u := fun h => hzx (by rw [← hσ₁_inv z.val, h])
        have h2 : σ₁ z.val ≠ v := fun h => hzy (by rw [← hσ₁_inv z.val, h])
        have h3 : σ₁ z.val ≠ x := fun h => z.property.left (by rw [← hσ₁_inv z.val, h, hσ₁_x])
        have h4 : σ₁ z.val ≠ y := fun h => z.property.right (by rw [← hσ₁_inv z.val, h, hσ₁_y])
        rw [hother z.val z.property.left z.property.right hzx hzy,
          hother _ h1 h2 h3 h4, hσ₁_inv]
  have hτ₁_ne : ∀ z : {z : α // z ≠ u ∧ z ≠ v}, restrictTwoFixed σ₁_ext hu hv z ≠ z := fun z h => by
    have hv' := congrArg Subtype.val h
    rw [restrictTwoFixed_apply_val] at hv'
    by_cases hzx : z.val = x
    · rw [hzx, hx] at hv'; exact hxy hv'.symm
    · by_cases hzy : z.val = y
      · rw [hzy, hy] at hv'; exact hxy hv'
      · rw [hother z.val z.property.left z.property.right hzx hzy] at hv'
        exact hσ₁_ne z.val hv'
  have hτ₁_oc : orbitCount (restrictTwoFixed σ₁_ext hu hv) + 1 = orbitCount σ₁ := by
    have h1 := two_mul_orbitCount_of_fpf_inv hσ₁_inv hσ₁_ne
    have h2 := two_mul_orbitCount_of_fpf_inv hτ₁_inv hτ₁_ne
    have hcard := card_subtype_ne_two huv
    omega
  exact ⟨hu, hv, hx, hy, hother, hτ₁_inv, hτ₁_ne, hτ₁_oc⟩

private theorem pm_splice_face_oc {α : Type*} [Finite α] [DecidableEq α]
    {σ₀ σ₁ : Perm α} {u v : α} (huv : u ≠ v)
    (hσ₀_u : σ₀ u = v) (hσ₀_v : σ₀ v = u)
    (hσ₁_inv : ∀ z, σ₁ (σ₁ z) = z) (hσ₁_ne : ∀ z, σ₁ z ≠ z) (hloop : σ₁ u ≠ v)
    {h0u : (Equiv.swap u v * σ₀) u = u} {h0v : (Equiv.swap u v * σ₀) v = v}
    (h0_other : ∀ z, z ≠ u → z ≠ v → (Equiv.swap u v * σ₀) z = σ₀ z)
    {h1u : pmSpliceSigma1 σ₁ u v u = u} {h1v : pmSpliceSigma1 σ₁ u v v = v}
    (h1x : pmSpliceSigma1 σ₁ u v (σ₁ u) = σ₁ v) (h1y : pmSpliceSigma1 σ₁ u v (σ₁ v) = σ₁ u)
    (h1_other : ∀ z, z ≠ u → z ≠ v → z ≠ σ₁ u → z ≠ σ₁ v → pmSpliceSigma1 σ₁ u v z = σ₁ z) :
    orbitCount (restrictTwoFixed (pmSpliceSigma1 σ₁ u v) h1u h1v *
      restrictTwoFixed (Equiv.swap u v * σ₀) h0u h0v) = orbitCount (σ₁ * σ₀) := by
  let x := σ₁ u
  let y := σ₁ v
  have hxu : x ≠ u := hσ₁_ne u
  have hxv : x ≠ v := hloop
  have hyu : y ≠ u := fun h => hloop (by rw [← hσ₁_inv v]; exact congrArg σ₁ h.symm)
  have hyv : y ≠ v := hσ₁_ne v
  have hxy : x ≠ y := fun h => huv (σ₁.injective h)
  have hσ₁_x : σ₁ x = u := hσ₁_inv u
  have hσ₁_y : σ₁ y = v := hσ₁_inv v
  let σ₀_ext := Equiv.swap u v * σ₀
  let σ₁_ext := pmSpliceSigma1 σ₁ u v
  let px := σ₀⁻¹ x
  let py := σ₀⁻¹ y
  have hpx_ne_u : px ≠ u := fun h => hxv (by
    have := congrArg σ₀ h; rw [perm_apply_inv] at this; exact this.trans hσ₀_u)
  have hpx_ne_v : px ≠ v := fun h => hxu (by
    have := congrArg σ₀ h; rw [perm_apply_inv] at this; exact this.trans hσ₀_v)
  have hpy_ne_u : py ≠ u := fun h => hyv (by
    have := congrArg σ₀ h; rw [perm_apply_inv] at this; exact this.trans hσ₀_u)
  have hpy_ne_v : py ≠ v := fun h => hyu (by
    have := congrArg σ₀ h; rw [perm_apply_inv] at this; exact this.trans hσ₀_v)
  have hpx_ne_py : px ≠ py := fun h => hxy (σ₀⁻¹.injective h)
  have hface_eq : σ₁ * σ₀ = (σ₁_ext * σ₀_ext) * Equiv.swap px u * Equiv.swap py v := by
    ext z
    by_cases hzu : z = u
    · subst z
      simp only [Perm.mul_apply, hσ₀_u, Equiv.swap_apply_of_ne_of_ne hpy_ne_u.symm huv,
        Equiv.swap_apply_right, σ₀_ext, h0_other px hpx_ne_u hpx_ne_v,
        show σ₀ px = x from perm_apply_inv σ₀ x, σ₁_ext, x, h1x]
    · by_cases hzv : z = v
      · subst z
        simp only [Perm.mul_apply, hσ₀_v, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne hpx_ne_py.symm hpy_ne_u,
          σ₀_ext, h0_other py hpy_ne_u hpy_ne_v,
          show σ₀ py = y from perm_apply_inv σ₀ y, σ₁_ext, y, h1y]
      · by_cases hzpx : z = px
        · subst z
          simp only [Perm.mul_apply, show σ₀ px = x from perm_apply_inv σ₀ x, hσ₁_x,
            Equiv.swap_apply_of_ne_of_ne hpx_ne_py hpx_ne_v, Equiv.swap_apply_left,
            σ₀_ext, h0u, σ₁_ext, h1u]
        · by_cases hzpy : z = py
          · subst z
            simp only [Perm.mul_apply, show σ₀ py = y from perm_apply_inv σ₀ y, hσ₁_y,
              Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hpx_ne_v.symm huv.symm,
              σ₀_ext, h0v, σ₁_ext, h1v]
          · have h1 : σ₀ z ≠ u := fun h => hzv (σ₀.injective (h.trans hσ₀_v.symm))
            have h2 : σ₀ z ≠ v := fun h => hzu (σ₀.injective (h.trans hσ₀_u.symm))
            have h3 : σ₀ z ≠ x := fun h => hzpx (σ₀.injective (by rw [perm_apply_inv]; exact h))
            have h4 : σ₀ z ≠ y := fun h => hzpy (σ₀.injective (by rw [perm_apply_inv]; exact h))
            simp only [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzpy hzv,
              Equiv.swap_apply_of_ne_of_ne hzpx hzu, σ₀_ext, h0_other z hzu hzv,
              σ₁_ext, h1_other (σ₀ z) h1 h2 h3 h4]
  have hfu : (σ₁_ext * σ₀_ext) u = u := by simp only [Perm.mul_apply, σ₀_ext, h0u, σ₁_ext, h1u]
  have hfv : (σ₁_ext * σ₀_ext) v = v := by simp only [Perm.mul_apply, σ₀_ext, h0v, σ₁_ext, h1v]
  have hmid_v : ((σ₁_ext * σ₀_ext) * Equiv.swap px u) v = v := by
    simp only [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hpx_ne_v.symm huv.symm, hfv]
  have h1 := orbitCount_mul_swap_add_one hfu hpx_ne_u
  have h2 : orbitCount (σ₁ * σ₀) + 1 = orbitCount ((σ₁_ext * σ₀_ext) * Equiv.swap px u) := by
    rw [hface_eq]; exact orbitCount_mul_swap_add_one hmid_v hpy_ne_v
  rw [restrictTwoFixed_mul σ₁_ext σ₀_ext h1u h1v h0u h0v]
  have h3 := orbitCount_restrictTwoFixed huv (σ₁_ext * σ₀_ext) hfu hfv
  omega

private theorem pm_splice_monodromy_bwd {α : Type*} [DecidableEq α]
    {σ₀ σ₁ : Perm α} {u v : α} (huv : u ≠ v)
    (hσ₀_u : σ₀ u = v) (hσ₀_v : σ₀ v = u)
    (hσ₁_inv : ∀ z, σ₁ (σ₁ z) = z) (hσ₁_ne : ∀ z, σ₁ z ≠ z) (hloop : σ₁ u ≠ v)
    {τ₀ τ₁ : Perm {z : α // z ≠ u ∧ z ≠ v}}
    (hτ₀_val : ∀ z : {z : α // z ≠ u ∧ z ≠ v}, (τ₀ z).val = σ₀ z.val)
    (hτ₁_x : ∀ z : {z : α // z ≠ u ∧ z ≠ v}, z.val = σ₁ u → (τ₁ z).val = σ₁ v)
    (hτ₁_other : ∀ z : {z : α // z ≠ u ∧ z ≠ v}, z.val ≠ σ₁ u → z.val ≠ σ₁ v →
      (τ₁ z).val = σ₁ z.val)
    (x' y' : {z : α // z ≠ u ∧ z ≠ v}) (hx' : x'.val = σ₁ u) (hy' : y'.val = σ₁ v) :
    let π : α → {z : α // z ≠ u ∧ z ≠ v} := fun z =>
      if hzu : z = u then x' else if hzv : z = v then y' else ⟨z, hzu, hzv⟩
    ∀ g ∈ Subgroup.closure ({σ₀, σ₁} : Set (Perm α)), ∀ z : α,
      π (g z) ∈ MulAction.orbit (Subgroup.closure ({τ₀, τ₁} : Set (Perm {z : α // z ≠ u ∧ z ≠ v})))
        (π z) := by
  intro π
  let x := σ₁ u
  let y := σ₁ v
  have hxu : x ≠ u := hσ₁_ne u
  have hxv : x ≠ v := hloop
  have hyu : y ≠ u := fun h => hloop (by rw [← hσ₁_inv v]; exact congrArg σ₁ h.symm)
  have hyv : y ≠ v := hσ₁_ne v
  have hσ₁_x : σ₁ x = u := hσ₁_inv u
  have hσ₁_y : σ₁ y = v := hσ₁_inv v
  let G' := Subgroup.closure ({τ₀, τ₁} : Set (Perm {z : α // z ≠ u ∧ z ≠ v}))
  have hτ₀_mem : τ₀ ∈ G' := Subgroup.subset_closure (by simp)
  have hτ₁_mem : τ₁ ∈ G' := Subgroup.subset_closure (by simp)
  have hx'y' : y' ∈ MulAction.orbit G' x' :=
    ⟨⟨τ₁, hτ₁_mem⟩, Subtype.ext (by
      -- unfold permutation action on subtype
      change (τ₁ x').val = y'.val; rw [hτ₁_x x' hx', hy'])⟩
  intro g hg
  refine Subgroup.closure_induction
    (p := fun g _ => ∀ z, π (g z) ∈ MulAction.orbit G' (π z)) ?_ ?_ ?_ ?_ hg
  · intro s hs z
    rcases hs with h | h
    · rw [h]
      by_cases hzu : z = u
      · subst z; simp only [π, ↓reduceDIte, hσ₀_u, huv.symm]; exact hx'y'
      · by_cases hzv : z = v
        · subst z; simp only [π, huv.symm, ↓reduceDIte, hσ₀_v]
          exact MulAction.mem_orbit_symm.mp hx'y'
        · have h1 : σ₀ z ≠ u := fun h => hzv (σ₀.injective (h.trans hσ₀_v.symm))
          have h2 : σ₀ z ≠ v := fun h => hzu (σ₀.injective (h.trans hσ₀_u.symm))
          simp only [π, hzu, hzv, h1, h2, ↓reduceDIte]
          exact ⟨⟨τ₀, hτ₀_mem⟩, Subtype.ext (by
            -- unfold permutation action on subtype
            change (τ₀ ⟨z, hzu, hzv⟩).val = σ₀ z; exact hτ₀_val ⟨z, hzu, hzv⟩)⟩
    · rw [h]
      by_cases hzu : z = u
      · subst z; simp only [π, ↓reduceDIte, show σ₁ u = x from rfl, hxu, hxv]
        have hsub : (⟨x, hxu, hxv⟩ : {z : α // z ≠ u ∧ z ≠ v}) = x' := Subtype.ext hx'.symm
        rw [hsub]; exact MulAction.mem_orbit_self x'
      · by_cases hzv : z = v
        · subst z; simp only [π, huv.symm, ↓reduceDIte, show σ₁ v = y from rfl, hyu, hyv]
          have hsub : (⟨y, hyu, hyv⟩ : {z : α // z ≠ u ∧ z ≠ v}) = y' := Subtype.ext hy'.symm
          rw [hsub]; exact MulAction.mem_orbit_self y'
        · by_cases hzx : z = x
          · subst z; simp only [π, hxu, hxv, hσ₁_x, ↓reduceDIte]
            have hsub : (⟨x, hxu, hxv⟩ : {z : α // z ≠ u ∧ z ≠ v}) = x' := Subtype.ext hx'.symm
            rw [hsub]; exact MulAction.mem_orbit_self x'
          · by_cases hzy : z = y
            · subst z; simp only [π, hyu, hyv, hσ₁_y, huv.symm, ↓reduceDIte]
              have hsub : (⟨y, hyu, hyv⟩ : {z : α // z ≠ u ∧ z ≠ v}) = y' := Subtype.ext hy'.symm
              rw [hsub]; exact MulAction.mem_orbit_self y'
            · have h1 : σ₁ z ≠ u := fun h => hzx (by rw [← hσ₁_inv z, h])
              have h2 : σ₁ z ≠ v := fun h => hzy (by rw [← hσ₁_inv z, h])
              simp only [π, hzu, hzv, h1, h2, ↓reduceDIte]
              exact ⟨⟨τ₁, hτ₁_mem⟩, Subtype.ext (by
                -- unfold permutation action on subtype
                change (τ₁ ⟨z, hzu, hzv⟩).val = σ₁ z
                exact hτ₁_other ⟨z, hzu, hzv⟩ hzx hzy)⟩
  · intro z; exact MulAction.mem_orbit_self (π z)
  · intro g₁ g₂ _ _ ih₁ ih₂ z; exact MulAction.orbit_eq_iff.mpr (ih₂ z) ▸ ih₁ (g₂ z)
  · intro g _ ih z
    have h := ih (g⁻¹ z); rw [perm_apply_inv] at h; exact MulAction.mem_orbit_symm.mp h

private theorem pm_splice_monodromy_eq {α : Type*}
    {σ₀ σ₁ : Perm α} {u v : α} (huv : u ≠ v)
    (hσ₀_u : σ₀ u = v) (hσ₀_v : σ₀ v = u)
    (hσ₁_inv : ∀ z, σ₁ (σ₁ z) = z) (hσ₁_ne : ∀ z, σ₁ z ≠ z) (hloop : σ₁ u ≠ v)
    {τ₀ τ₁ : Perm {z : α // z ≠ u ∧ z ≠ v}}
    (hτ₀_val : ∀ z : {z : α // z ≠ u ∧ z ≠ v}, (τ₀ z).val = σ₀ z.val)
    (hτ₁_x : ∀ z : {z : α // z ≠ u ∧ z ≠ v}, z.val = σ₁ u → (τ₁ z).val = σ₁ v)
    (hτ₁_y : ∀ z : {z : α // z ≠ u ∧ z ≠ v}, z.val = σ₁ v → (τ₁ z).val = σ₁ u)
    (hτ₁_other : ∀ z : {z : α // z ≠ u ∧ z ≠ v}, z.val ≠ σ₁ u → z.val ≠ σ₁ v →
      (τ₁ z).val = σ₁ z.val) :
    Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure {τ₀, τ₁}) {z : α // z ≠ u ∧ z ≠ v}) =
      Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure {σ₀, σ₁}) α) := by
  classical
  let x := σ₁ u
  let y := σ₁ v
  have hxu : x ≠ u := hσ₁_ne u
  have hxv : x ≠ v := hloop
  have hyu : y ≠ u := fun h => hloop (by rw [← hσ₁_inv v]; exact congrArg σ₁ h.symm)
  have hyv : y ≠ v := hσ₁_ne v
  let α' := {z : α // z ≠ u ∧ z ≠ v}
  let G := Subgroup.closure ({σ₀, σ₁} : Set (Perm α))
  let G' := Subgroup.closure ({τ₀, τ₁} : Set (Perm α'))
  have hσ₀_mem : σ₀ ∈ G := Subgroup.subset_closure (by simp)
  have hσ₁_mem : σ₁ ∈ G := Subgroup.subset_closure (by simp)
  have hfwd : ∀ g' ∈ G', ∀ z : α', (g' z).val ∈ MulAction.orbit G z.val := by
    intro g' hg'
    refine Subgroup.closure_induction
      (p := fun g' _ => ∀ z : α', (g' z).val ∈ MulAction.orbit G z.val) ?_ ?_ ?_ ?_ hg'
    · intro s hs z
      rcases hs with h | h
      · rw [h, hτ₀_val]; exact ⟨⟨σ₀, hσ₀_mem⟩, rfl⟩
      · rw [h]
        by_cases hzx : z.val = x
        · rw [hτ₁_x z hzx]
          exact ⟨⟨σ₁ * σ₀ * σ₁, mul_mem (mul_mem hσ₁_mem hσ₀_mem) hσ₁_mem⟩, by
            -- unfold permutation group action on α
            change σ₁ (σ₀ (σ₁ z.val)) = y; rw [hzx, hσ₁_inv u, hσ₀_u]⟩
        · by_cases hzy : z.val = y
          · rw [hτ₁_y z hzy]
            exact ⟨⟨σ₁ * σ₀ * σ₁, mul_mem (mul_mem hσ₁_mem hσ₀_mem) hσ₁_mem⟩, by
              -- unfold permutation group action on α
              change σ₁ (σ₀ (σ₁ z.val)) = x; rw [hzy, hσ₁_inv v, hσ₀_v]⟩
          · rw [hτ₁_other z hzx hzy]; exact ⟨⟨σ₁, hσ₁_mem⟩, rfl⟩
    · intro z; exact MulAction.mem_orbit_self z.val
    · intro g₁ g₂ _ _ ih₁ ih₂ z; exact MulAction.orbit_eq_iff.mpr (ih₂ z) ▸ ih₁ (g₂ z)
    · intro g _ ih z
      have h := ih (g⁻¹ z); rw [perm_apply_inv] at h; exact MulAction.mem_orbit_symm.mp h
  let x' : α' := ⟨x, hxu, hxv⟩
  let y' : α' := ⟨y, hyu, hyv⟩
  let π : α → α' := fun z => if hzu : z = u then x' else if hzv : z = v then y' else ⟨z, hzu, hzv⟩
  have hπ_G := pm_splice_monodromy_bwd huv hσ₀_u hσ₀_v hσ₁_inv hσ₁_ne hloop
    hτ₀_val hτ₁_x hτ₁_other x' y' rfl rfl
  refine Nat.card_congr
    { toFun := Quotient.map Subtype.val (fun a b ⟨⟨g', hg'⟩, h⟩ => by
        have h' : (g' b).val = a.val := congrArg Subtype.val h
        rw [← h']; exact hfwd g' hg' b)
      invFun := Quotient.map π (fun a b ⟨⟨g, hg⟩, h⟩ => by
        have h' : g b = a := h
        rw [← h']; exact hπ_G g hg b)
      left_inv := fun q => by
        induction q using Quotient.inductionOn with
        | _ z => exact congrArg (Quotient.mk _) (by simp [π, z.property.left, z.property.right])
      right_inv := fun q => by
        induction q using Quotient.inductionOn with
        | _ z =>
          apply Quotient.sound
          -- unfold orbit relation membership to MulAction.orbit
          change (π z).val ∈ MulAction.orbit G z
          by_cases hzu : z = u
          · subst z; simp only [π, ↓reduceDIte]; exact ⟨⟨σ₁, hσ₁_mem⟩, rfl⟩
          · by_cases hzv : z = v
            · subst z; simp only [π, huv.symm, ↓reduceDIte]; exact ⟨⟨σ₁, hσ₁_mem⟩, rfl⟩
            · simp only [π, hzu, hzv, ↓reduceDIte]; exact MulAction.mem_orbit_self z }

private theorem pm_splice_outerMatch {k : ℕ} {β : Type}
    {m : Perm (Fin (2 * k))} {σ₀ σ₁ ρ₀ : Perm (Fin (2 * k) ⊕ β)} {u₀ v₀ : β}
    (hσ₀_u : σ₀ (.inr u₀) = .inr v₀) (hσ₀_v : σ₀ (.inr v₀) = .inr u₀)
    (hσ₁_inv : ∀ x, σ₁ (σ₁ x) = x)
    (hρ₀_inr : ∀ w : β, ρ₀ (.inr w) = σ₀ (.inr w))
    {ρ₀' σ₁' : Perm (Fin (2 * k) ⊕ {w : β // w ≠ u₀ ∧ w ≠ v₀})}
    (hρ₀'_embed : ∀ z : {z : Fin (2 * k) ⊕ β // z ≠ .inr u₀ ∧ z ≠ .inr v₀},
      ((pmRemoveEquiv (k := k) u₀ v₀).symm (ρ₀' (pmRemoveEquiv (k := k) u₀ v₀ z))).val = ρ₀ z.val)
    {τ₁ : Perm {z : Fin (2 * k) ⊕ β // z ≠ .inr u₀ ∧ z ≠ .inr v₀}}
    (hσ₁'_eq : σ₁' = (pmRemoveEquiv (k := k) u₀ v₀).permCongr τ₁)
    (hτ₁_x : ∀ z : {z : Fin (2 * k) ⊕ β // z ≠ .inr u₀ ∧ z ≠ .inr v₀},
      z.val = σ₁ (.inr u₀) → (τ₁ z).val = σ₁ (.inr v₀))
    (hτ₁_y : ∀ z : {z : Fin (2 * k) ⊕ β // z ≠ .inr u₀ ∧ z ≠ .inr v₀},
      z.val = σ₁ (.inr v₀) → (τ₁ z).val = σ₁ (.inr u₀))
    (hτ₁_other : ∀ z : {z : Fin (2 * k) ⊕ β // z ≠ .inr u₀ ∧ z ≠ .inr v₀},
      z.val ≠ σ₁ (.inr u₀) → z.val ≠ σ₁ (.inr v₀) → (τ₁ z).val = σ₁ z.val)
    (houter : IsOuterMatch ρ₀ σ₁ m) :
    IsOuterMatch ρ₀' σ₁' m := by
  classical
  let eα' := pmRemoveEquiv (k := k) u₀ v₀
  let u : Fin (2 * k) ⊕ β := .inr u₀
  let v : Fin (2 * k) ⊕ β := .inr v₀
  have hstep_sim : ∀ z : Fin (2 * k) ⊕ {w : β // w ≠ u₀ ∧ w ≠ v₀},
      ((eα'.symm ((ρ₀' * σ₁') z)).val = (ρ₀ * σ₁) (eα'.symm z).val) ∨
      (((ρ₀ * σ₁) (eα'.symm z).val = v ∨ (ρ₀ * σ₁) (eα'.symm z).val = u) ∧
        (eα'.symm ((ρ₀' * σ₁') z)).val = ((ρ₀ * σ₁) ^ 2) (eα'.symm z).val) := by
    intro z
    have h1 : (eα'.symm ((ρ₀' * σ₁') z)).val = ρ₀ (τ₁ (eα'.symm z)).val := by
      rw [Perm.mul_apply]
      have := hρ₀'_embed (eα'.symm (σ₁' z))
      rw [Equiv.apply_symm_apply] at this; rw [this]
      congr 1; simp [hσ₁'_eq, Equiv.permCongr_apply, eα']
    rw [h1]
    by_cases hzx : (eα'.symm z).val = σ₁ u
    · right; rw [hτ₁_x _ hzx, hzx]
      refine ⟨Or.inl (by rw [Perm.mul_apply, hσ₁_inv, hρ₀_inr]; exact hσ₀_u), ?_⟩
      rw [pow_two, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply, hσ₁_inv, hρ₀_inr, hσ₀_u]
    · by_cases hzy : (eα'.symm z).val = σ₁ v
      · right; rw [hτ₁_y _ hzy, hzy]
        refine ⟨Or.inr (by rw [Perm.mul_apply, hσ₁_inv, hρ₀_inr]; exact hσ₀_v), ?_⟩
        rw [pow_two, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply, hσ₁_inv, hρ₀_inr, hσ₀_v]
      · left; rw [hτ₁_other _ hzx hzy]; rfl
  intro b
  obtain ⟨t, ht_pos, hmt, hmid⟩ := houter b
  have hwalk : ∀ s d : ℕ, d ≤ t →
      (eα'.symm (((ρ₀' * σ₁') ^ s) (.inl b))).val = ((ρ₀ * σ₁) ^ d) (.inl b) →
      (∀ j, 0 < j → j < s → ∃ q, 0 < q ∧ q < d ∧
        (eα'.symm (((ρ₀' * σ₁') ^ j) (.inl b))).val = ((ρ₀ * σ₁) ^ q) (.inl b)) →
      (s = 0 ↔ d = 0) →
      ∃ s' : ℕ, 0 < s' ∧
        (eα'.symm (((ρ₀' * σ₁') ^ s') (.inl b))).val = ((ρ₀ * σ₁) ^ t) (.inl b) ∧
        ∀ j, 0 < j → j < s' → ∃ q, 0 < q ∧ q < t ∧
          (eα'.symm (((ρ₀' * σ₁') ^ j) (.inl b))).val = ((ρ₀ * σ₁) ^ q) (.inl b) := by
    intro s d hd_le
    induction hrem : t - d using Nat.strong_induction_on generalizing s d with
    | ind r ihr =>
      intro hval hprev hzero
      rcases eq_or_lt_of_le hd_le with rfl | hd_lt
      · exact ⟨s, by by_contra hs0; have := hzero.mp (by omega); omega, hval, hprev⟩
      · have hprev_step : ∀ d', d < d' → ∀ j, 0 < j → j < s + 1 → ∃ q, 0 < q ∧ q < d' ∧
            (eα'.symm (((ρ₀' * σ₁') ^ j) (.inl b))).val = ((ρ₀ * σ₁) ^ q) (.inl b) := by
          intro d' hd' j hj1 hj2
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj2 with hlt | rfl
          · obtain ⟨q, hq1, hq2, hq_eq⟩ := hprev j hj1 hlt
            exact ⟨q, hq1, by omega, hq_eq⟩
          · exact ⟨d, by by_contra hd0; have := hzero.mpr (by omega); omega, hd', hval⟩
        rcases hstep_sim (((ρ₀' * σ₁') ^ s) (.inl b)) with h1 | ⟨h1a, h1b⟩
        · refine ihr (t - (d + 1)) (by omega) (s + 1) (d + 1) (by omega) rfl ?_
            (hprev_step (d + 1) (by omega)) (by simp)
          rw [pow_succ', Perm.mul_apply, h1, hval, ← Perm.mul_apply, ← pow_succ']
        · have hd1_lt : d + 1 < t := by
            by_contra hge
            have heq : ((ρ₀ * σ₁) ^ t) (.inl b) =
                (ρ₀ * σ₁) (eα'.symm (((ρ₀' * σ₁') ^ s) (.inl b))).val := by
              rw [show t = d + 1 by omega, pow_succ', Perm.mul_apply, hval]
            rw [hmt] at heq
            rcases h1a with hv | hu
            · rw [hv] at heq; exact absurd heq (by simp [v])
            · rw [hu] at heq; exact absurd heq (by simp [u])
          refine ihr (t - (d + 2)) (by omega) (s + 1) (d + 2) (by omega) rfl ?_
            (hprev_step (d + 2) (by omega)) (by simp)
          rw [pow_succ', Perm.mul_apply, h1b, hval, ← Perm.mul_apply, ← pow_add, add_comm]
  obtain ⟨s', hs'_pos, hs'_val, hs'_prev⟩ := hwalk 0 0 (Nat.zero_le t)
    (by simp [eα', pmRemoveEquiv]) (fun _ h1 h2 => by omega) Iff.rfl
  refine ⟨s', hs'_pos, ?_, ?_⟩
  · rw [hmt] at hs'_val
    exact eα'.symm.injective (Subtype.ext (by simpa [eα', pmRemoveEquiv] using hs'_val))
  · intro j hj1 hj2
    obtain ⟨q, hq1, hq2, hq_eq⟩ := hs'_prev j hj1 hj2
    obtain ⟨w, hw⟩ := hmid q hq1 hq2
    rw [hw] at hq_eq
    cases hcur : ((ρ₀' * σ₁') ^ j) (.inl b) with
    | inl b' => rw [hcur] at hq_eq; simp [eα', pmRemoveEquiv] at hq_eq
    | inr w' => exact ⟨w', rfl⟩

private theorem pm_splice_step {k : ℕ} {β : Type} [Finite β] [DecidableEq β]
    {m : Perm (Fin (2 * k))} {σ₀ σ₁ ρ₀ : Perm (Fin (2 * k) ⊕ β)} {u₀ v₀ : β}
    (hplanar : IsPlanarPair σ₀ σ₁)
    (hσ₁_inv : ∀ x, σ₁ (σ₁ x) = x) (hσ₁_ne : ∀ x, σ₁ x ≠ x)
    (hv₀_ne : v₀ ≠ u₀) (hσ₀_u : σ₀ (.inr u₀) = .inr v₀) (hσ₀_v : σ₀ (.inr v₀) = .inr u₀)
    (hρ₀_inr : ∀ w : β, ρ₀ (.inr w) = σ₀ (.inr w))
    (hloop : σ₁ (.inr u₀) ≠ .inr v₀)
    {hu : (pmSwapInrMul σ₀ u₀ v₀) (.inr u₀) = .inr u₀}
    {hv : (pmSwapInrMul σ₀ u₀ v₀) (.inr v₀) = .inr v₀}
    (hσ₀_other : ∀ z, z ≠ .inr u₀ → z ≠ .inr v₀ → (pmSwapInrMul σ₀ u₀ v₀) z = σ₀ z)
    (hτ₀_oc : orbitCount (restrictTwoFixed (pmSwapInrMul σ₀ u₀ v₀) hu hv) + 1 =
      orbitCount σ₀)
    {ρ₀' : Perm (Fin (2 * k) ⊕ {w : β // w ≠ u₀ ∧ w ≠ v₀})}
    (hρ₀'_embed : ∀ z : {z : Fin (2 * k) ⊕ β // z ≠ .inr u₀ ∧ z ≠ .inr v₀},
      ((pmRemoveEquiv (k := k) u₀ v₀).symm (ρ₀' (pmRemoveEquiv (k := k) u₀ v₀ z))).val = ρ₀ z.val)
    (houter : IsOuterMatch ρ₀ σ₁ m) :
    let eα' := pmRemoveEquiv (k := k) u₀ v₀
    let σ₀' := eα'.permCongr (restrictTwoFixed (pmSwapInrMul σ₀ u₀ v₀) hu hv)
    ∃ σ₁' : Perm (Fin (2 * k) ⊕ {w : β // w ≠ u₀ ∧ w ≠ v₀}),
      IsPlanarPair σ₀' σ₁' ∧ (∀ x, σ₁' (σ₁' x) = x) ∧ (∀ x, σ₁' x ≠ x) ∧
      IsOuterMatch ρ₀' σ₁' m := by
  intro eα' σ₀'
  let u : Fin (2 * k) ⊕ β := .inr u₀
  let v : Fin (2 * k) ⊕ β := .inr v₀
  have huv : u ≠ v := fun h => hv₀_ne (Sum.inr.inj h).symm
  let α' := {z : Fin (2 * k) ⊕ β // z ≠ u ∧ z ≠ v}
  obtain ⟨h1u, h1v, h1x, h1y, h1_other, hτ₁_inv, hτ₁_ne, hτ₁_oc⟩ :=
    pm_splice_sigma1_props huv hσ₁_inv hσ₁_ne hloop
  let τ₀ : Perm α' := restrictTwoFixed (pmSwapInrMul σ₀ u₀ v₀) hu hv
  let τ₁ : Perm α' := restrictTwoFixed (pmSpliceSigma1 σ₁ u v) h1u h1v
  have hτ₀_val : ∀ z : α', (τ₀ z).val = σ₀ z.val := fun z => by
    rw [restrictTwoFixed_apply_val, hσ₀_other z.val z.property.left z.property.right]
  have hτ₁_x : ∀ z : α', z.val = σ₁ u → (τ₁ z).val = σ₁ v := fun z hzx => by
    rw [restrictTwoFixed_apply_val, hzx]; exact h1x
  have hτ₁_y : ∀ z : α', z.val = σ₁ v → (τ₁ z).val = σ₁ u := fun z hzy => by
    rw [restrictTwoFixed_apply_val, hzy]; exact h1y
  have hτ₁_other : ∀ z : α', z.val ≠ σ₁ u → z.val ≠ σ₁ v → (τ₁ z).val = σ₁ z.val :=
    fun z hzx hzy => by
      rw [restrictTwoFixed_apply_val]
      exact h1_other z.val z.property.left z.property.right hzx hzy
  have hτ_face_oc := pm_splice_face_oc huv hσ₀_u hσ₀_v hσ₁_inv hσ₁_ne hloop
    (h0u := hu) (h0v := hv) hσ₀_other (h1u := h1u) (h1v := h1v) h1x h1y h1_other
  have hmon_eq := pm_splice_monodromy_eq huv hσ₀_u hσ₀_v hσ₁_inv hσ₁_ne hloop
    hτ₀_val hτ₁_x hτ₁_y hτ₁_other
  have hcard_α' : Nat.card α' + 2 = Nat.card (Fin (2 * k) ⊕ β) := card_subtype_ne_two huv
  have hplanar' : IsPlanarPair τ₀ τ₁ := by
    rw [isPlanarPair_iff] at hplanar ⊢; dsimp only [τ₀, τ₁, α', u, v, pmSwapInrMul] at *; omega
  let σ₁' := eα'.permCongr τ₁
  refine ⟨σ₁', (isPlanarPair_permCongr eα').mpr hplanar',
    fun z => by simp [σ₁', Equiv.permCongr_apply, τ₁, hτ₁_inv],
    fun z h => hτ₁_ne (eα'.symm z) (eα'.injective (by
      have h' : eα' (τ₁ (eα'.symm z)) = z := by simpa [σ₁', Equiv.permCongr_apply] using h
      simpa [τ₁] using h'.trans (eα'.apply_symm_apply z).symm)),
    pm_splice_outerMatch hσ₀_u hσ₀_v hσ₁_inv hρ₀_inr hρ₀'_embed rfl hτ₁_x hτ₁_y hτ₁_other houter⟩

/-- Contracting all inner 2-cycles of a planar ribbon graph `(σ₀, σ₁)` on `Fin (2 * k) ⊕ β`
yields a planar pair `((finRotate (2 * k))⁻¹, m)` with the induced outer matching `m`. -/
theorem isPlanarPair_of_innerTwoCycles {k : ℕ} {m : Perm (Fin (2 * k))} :
    ∀ (N : ℕ) {β : Type} [Finite β], Nat.card β = N →
      ∀ {σ₀ σ₁ ρ₀ : Perm (Fin (2 * k) ⊕ β)},
        IsPlanarPair σ₀ σ₁ →
        (∀ x, σ₁ (σ₁ x) = x) → (∀ x, σ₁ x ≠ x) →
        (∀ b : Fin (2 * k), σ₀ (.inl b) = .inl ((finRotate (2 * k))⁻¹ b)) →
        (∀ u : β, ∃ v : β, v ≠ u ∧ σ₀ (.inr u) = .inr v ∧ σ₀ (.inr v) = .inr u) →
        (∀ b : Fin (2 * k), ρ₀ (.inl b) = .inl b) →
        (∀ u : β, ρ₀ (.inr u) = σ₀ (.inr u)) →
        IsOuterMatch ρ₀ σ₁ m →
        IsPlanarPair (finRotate (2 * k))⁻¹ m := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro β _ hN σ₀ σ₁ ρ₀ hplanar hσ₁_inv hσ₁_ne hσ₀_inl hσ₀_inr hρ₀_inl hρ₀_inr houter
    classical
    rcases isEmpty_or_nonempty β with hE | ⟨⟨u₀⟩⟩
    · exact pm_inner_base hplanar hσ₀_inl hρ₀_inl houter
    · obtain ⟨v₀, hv₀_ne, hσ₀_u₀, hσ₀_v₀⟩ := hσ₀_inr u₀
      let β' := {w : β // w ≠ u₀ ∧ w ≠ v₀}
      have hcard_β' : Nat.card β' + 2 = N := by
        rw [← hN]; exact card_subtype_ne_two hv₀_ne.symm
      obtain ⟨hu, hv, hσ₀_other, hτ₀_oc⟩ := pm_sigma0_ext_props hv₀_ne hσ₀_u₀ hσ₀_v₀
      obtain ⟨hσ₀'_inl, hσ₀'_inr⟩ :=
        pm_sigma0_conj_props hσ₀_inl hσ₀_inr hσ₀_u₀ hσ₀_v₀ hσ₀_other
      obtain ⟨ρ₀', hρ₀'_inl, hρ₀'_inr, hρ₀'_embed⟩ :=
        pm_exists_rho0_prime hρ₀_inl hρ₀_inr hσ₀_other hσ₀'_inr
      by_cases hloop : σ₁ (.inr u₀) = .inr v₀
      · obtain ⟨σ₁', hpl', hinv', hne', hout'⟩ := pm_loop_step hplanar hσ₁_inv hσ₁_ne hv₀_ne
          hσ₀_u₀ hσ₀_v₀ hloop hσ₀_other hτ₀_oc hρ₀'_embed houter
        exact ih (Nat.card β') (by omega) rfl hpl' hinv' hne' hσ₀'_inl hσ₀'_inr
          hρ₀'_inl hρ₀'_inr hout'
      · obtain ⟨σ₁', hpl', hinv', hne', hout'⟩ := pm_splice_step hplanar hσ₁_inv hσ₁_ne hv₀_ne
          hσ₀_u₀ hσ₀_v₀ hρ₀_inr hloop hσ₀_other hτ₀_oc hρ₀'_embed houter
        exact ih (Nat.card β') (by omega) rfl hpl' hinv' hne' hσ₀'_inl hσ₀'_inr
          hρ₀'_inl hρ₀'_inr hout'

end Papers.arxiv_math_0606542
