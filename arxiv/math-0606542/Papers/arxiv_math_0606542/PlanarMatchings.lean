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

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Papers.arxiv_math_0606542.PlanarMatchingsAux
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.GroupTheory.Perm.Splice
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Non-Crossing Matchings and Planar Horizontal Gluing

This module proves the two combinatorial bridges between planar ribbon graphs and non-crossing
boundary matchings:

1. `boundaryParity_of_isNonCrossing`: every fixed-point-free non-crossing involution on
   `Fin (2 * k)` pairs even indices with odd indices.
2. `isNonCrossing_of_isPlanarPair`: if a fixed-point-free involution `m` on `Fin (2 * k)` forms a
   planar pair with `(finRotate (2 * k))⁻¹`, then `m` is non-crossing.
3. `isNonCrossing_outerMatch_of_isPlanarWiring`: gluing non-crossing local smoothings into a
   planar diagram `wiring : Perm (HalfEdge k n)` yields a non-crossing outer boundary matching.
-/

public section

namespace Papers.arxiv_math_0606542

open Equiv Equiv.Perm TauCeti

/-! ### Parity and 4-Point Classification of Non-Crossing Matchings -/

/-- Every fixed-point-free non-crossing involution on `Fin (2 * k)` connects opposite boundary
parities. -/
theorem boundaryParity_of_isNonCrossing {k : ℕ} {m : Perm (Fin (2 * k))}
    (hm_inv : ∀ b, m (m b) = b) (hm_ne : ∀ b, m b ≠ b) (hm_nc : IsNonCrossing m) :
    ∀ b : Fin (2 * k), boundaryParity (m b) = !boundaryParity b := by
  rw [isNonCrossing_iff] at hm_nc
  have hlt : ∀ a c : Fin (2 * k), a < c → m a = c → boundaryParity c = !boundaryParity a := by
    intro a c hac hma
    have hmc : m c = a := by rw [← hma, hm_inv]
    let S : Finset (Fin (2 * k)) := Finset.univ.filter (fun x => a < x ∧ x < c)
    have hmS : ∀ x ∈ S, m x ∈ S := by
      intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rcases lt_trichotomy (m x) a with h1 | h1 | h1
      · exact absurd ⟨hm_inv x, hma⟩ (hm_nc (m x) a x c h1 hx.left hx.right)
      · exact absurd (by rw [← hm_inv x, h1, hma] : x = c) (ne_of_lt hx.right)
      · rcases lt_trichotomy (m x) c with h2 | h2 | h2
        · exact ⟨h1, h2⟩
        · exact absurd (by rw [← hm_inv x, h2, hmc] : x = a) (ne_of_gt hx.left)
        · exact absurd ⟨hma, rfl⟩ (hm_nc a x c (m x) hx.left hx.right h2)
    let L : Finset (Fin (2 * k)) := S.filter (fun x => x < m x)
    let R : Finset (Fin (2 * k)) := S.filter (fun x => m x < x)
    have hdisj : Disjoint L R := by
      rw [Finset.disjoint_left]
      intro x hxL hxR
      simp only [L, R, Finset.mem_filter] at hxL hxR
      exact lt_asymm hxL.right hxR.right
    have hunion : L ∪ R = S := by
      ext x
      simp only [L, R, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        rcases lt_or_gt_of_ne (hm_ne x).symm with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
    have hcard_eq : L.card = R.card := by
      refine Finset.card_bij (fun x _ => m x) ?_ ?_ ?_
      · intro x hx
        simp only [L, R, Finset.mem_filter] at hx ⊢
        exact ⟨hmS x hx.left, by rw [hm_inv]; exact hx.right⟩
      · intro x _ y _ hxy
        rw [← hm_inv x, hxy, hm_inv y]
      · intro y hy
        simp only [R, Finset.mem_filter] at hy
        exact ⟨m y, by
          simp only [L, Finset.mem_filter]
          exact ⟨hmS y hy.left, by rw [hm_inv]; exact hy.right⟩, hm_inv y⟩
    have hScard_even : Even S.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj, ← hcard_eq]
      exact ⟨L.card, rfl⟩
    have hScard_val : S.card = c.val - a.val - 1 := by
      let e : Fin (c.val - a.val - 1) ≃ {x : Fin (2 * k) // x ∈ S} :=
        { toFun := fun i => ⟨⟨a.val + 1 + i.val, by omega⟩, by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
            omega⟩
          invFun := fun x => ⟨x.val.val - a.val - 1, by
            have hx := x.property
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hx
            omega⟩
          left_inv := fun i => by ext; dsimp only; omega
          right_inv := fun x => by
            ext; dsimp only
            have hx := x.property
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hx
            omega }
      have hc := Fintype.card_congr e
      rw [Fintype.card_fin, Fintype.card_coe] at hc
      exact hc.symm
    rcases hScard_even with ⟨t, ht⟩
    have hfin : a.val < c.val := hac
    have hmod : c.val % 2 ≠ a.val % 2 := by omega
    simp only [boundaryParity]
    rcases Nat.mod_two_eq_zero_or_one a.val with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one c.val with hc | hc <;> simp [ha, hc] at hmod ⊢
  intro b
  rcases lt_or_gt_of_ne (hm_ne b).symm with h | h
  · exact hlt b (m b) h rfl
  · have h' := hlt (m b) b h (hm_inv b)
    rw [h', Bool.not_not]

/-- A fixed-point-free non-crossing involution on `Fin 4` is either `(0 1)(2 3)` or
`(0 3)(1 2)`. -/
theorem eq_slot01_or_slot03 {m : Perm (Fin 4)}
    (hinv : ∀ s, m (m s) = s) (hne : ∀ s, m s ≠ s) (hnc : IsNonCrossing (k := 2) m) :
    (m 0 = 1 ∧ m 1 = 0 ∧ m 2 = 3 ∧ m 3 = 2) ∨
      (m 0 = 3 ∧ m 3 = 0 ∧ m 1 = 2 ∧ m 2 = 1) := by
  rw [isNonCrossing_iff] at hnc
  have hfin4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  have hm0 : m 0 = 1 ∨ m 0 = 2 ∨ m 0 = 3 := by
    rcases hfin4 (m 0) with h | h | h | h
    · exact absurd h (hne 0)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  rcases hm0 with h0 | h0 | h0
  · left
    have h1 : m 1 = 0 := by rw [← h0, hinv]
    have h2 : m 2 = 3 := by
      rcases hfin4 (m 2) with h | h | h | h
      · have := congrArg m h; rw [hinv, h0] at this; exact absurd this (by decide)
      · have := congrArg m h; rw [hinv, h1] at this; exact absurd this (by decide)
      · exact absurd h (hne 2)
      · exact h
    have h3 : m 3 = 2 := by rw [← h2, hinv]
    exact ⟨h0, h1, h2, h3⟩
  · exfalso
    have h2 : m 2 = 0 := by rw [← h0, hinv]
    have h1 : m 1 = 3 := by
      rcases hfin4 (m 1) with h | h | h | h
      · have := congrArg m h; rw [hinv, h0] at this; exact absurd this (by decide)
      · exact absurd h (hne 1)
      · have := congrArg m h; rw [hinv, h2] at this; exact absurd this (by decide)
      · exact h
    exact hnc 0 1 2 3 (by decide) (by decide) (by decide) ⟨h0, h1⟩
  · right
    have h3 : m 3 = 0 := by rw [← h0, hinv]
    have h1 : m 1 = 2 := by
      rcases hfin4 (m 1) with h | h | h | h
      · have := congrArg m h; rw [hinv, h0] at this; exact absurd this (by decide)
      · exact absurd h (hne 1)
      · exact h
      · have := congrArg m h; rw [hinv, h3] at this; exact absurd this (by decide)
    have h2 : m 2 = 1 := by rw [← h1, hinv]
    exact ⟨h0, h3, h1, h2⟩

/-! ### Planar Matchings on a Single Boundary Circle Are Non-Crossing -/

private theorem finRotate_inv_sameCycle_all {n : ℕ} (hn : 0 < n) (x y : Fin n) :
    ((finRotate n)⁻¹).SameCycle x y := by
  have h1 : (finRotate n).SameCycle x y := by
    have h0x : (finRotate n).SameCycle ⟨0, hn⟩ x := by
      refine ⟨(x.val : ℤ), ?_⟩
      rw [zpow_natCast, Perm.coe_pow, finRotate_iterate_apply hn]
      ext
      simp [Nat.mod_eq_of_lt x.isLt]
    have h0y : (finRotate n).SameCycle ⟨0, hn⟩ y := by
      refine ⟨(y.val : ℤ), ?_⟩
      rw [zpow_natCast, Perm.coe_pow, finRotate_iterate_apply hn]
      ext
      simp [Nat.mod_eq_of_lt y.isLt]
    exact h0x.symm.trans h0y
  rcases h1 with ⟨m, hm⟩
  exact ⟨-m, by rw [inv_zpow, zpow_neg, inv_inv]; exact hm⟩

private theorem orbitCount_finRotate_inv {n : ℕ} (hn : 0 < n) :
    orbitCount (finRotate n)⁻¹ = 1 := by
  rw [orbitCount_inv, orbitCount_finRotate, ite_eq_right (by omega)]

private theorem finRotate_inv_apply_val {n : ℕ} (hn : 0 < n) (a : Fin n) :
    ((finRotate n)⁻¹ a).val = if a.val = 0 then n - 1 else a.val - 1 := by
  have h : finRotate n ((finRotate n)⁻¹ a) = a := perm_apply_inv (finRotate n) a
  have hval : (finRotate n ((finRotate n)⁻¹ a)).val = a.val := congrArg Fin.val h
  have hstep : (finRotate n ((finRotate n)⁻¹ a)).val =
      (((finRotate n)⁻¹ a).val + 1) % n := by
    have := finRotate_iterate_apply hn 1 ((finRotate n)⁻¹ a)
    simpa only [Function.iterate_one] using congrArg Fin.val this
  rw [hstep] at hval
  have hlt := ((finRotate n)⁻¹ a).isLt
  by_cases hlast : ((finRotate n)⁻¹ a).val + 1 = n
  · rw [hlast, Nat.mod_self] at hval
    have ha0 : a.val = 0 := hval.symm
    simp only [ha0, ↓reduceIte]
    omega
  · have hmod : (((finRotate n)⁻¹ a).val + 1) % n = ((finRotate n)⁻¹ a).val + 1 :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmod] at hval
    have ha0 : a.val ≠ 0 := by omega
    simp only [ha0, ↓reduceIte]
    omega

private theorem finRotate_apply_val {n : ℕ} (hn : 0 < n) (a : Fin n) :
    (finRotate n a).val = if a.val + 1 = n then 0 else a.val + 1 := by
  have := finRotate_iterate_apply hn 1 a
  have hv : (finRotate n a).val = (a.val + 1) % n := by
    simpa only [Function.iterate_one] using congrArg Fin.val this
  rw [hv]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private def pmPeelRotSigma0 {n : ℕ} (σ₀ : Perm (Fin n)) (a b : Fin n) : Perm (Fin n) :=
  Equiv.swap b (σ₀ b) * Equiv.swap a b * σ₀

private theorem pm_peel_rot_apply {n : ℕ} {σ₀ : Perm (Fin n)} {a b : Fin n}
    (hab : a ≠ b) (hσ₀a : σ₀ a = b) (htwo : σ₀ b ≠ a) (hsb_ne_b : σ₀ b ≠ b) :
    pmPeelRotSigma0 σ₀ a b a = a ∧
    pmPeelRotSigma0 σ₀ a b b = b ∧
    pmPeelRotSigma0 σ₀ a b (σ₀⁻¹ a) = σ₀ b ∧
    (∀ x, x ≠ a → x ≠ b → x ≠ σ₀⁻¹ a → pmPeelRotSigma0 σ₀ a b x = σ₀ x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [pmPeelRotSigma0, Perm.mul_apply, hσ₀a, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hab htwo.symm]
  · simp only [pmPeelRotSigma0, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne htwo hsb_ne_b,
      Equiv.swap_apply_right]
  · simp only [pmPeelRotSigma0, Perm.mul_apply, perm_apply_inv, Equiv.swap_apply_left]
  · intro x hxa hxb hxia
    have h1 : σ₀ x ≠ a := fun h => hxia (σ₀.injective (by rw [perm_apply_inv]; exact h))
    have h2 : σ₀ x ≠ b := fun h => hxa (σ₀.injective (h.trans hσ₀a.symm))
    have h3 : σ₀ x ≠ σ₀ b := fun h => hxb (σ₀.injective h)
    simp only [pmPeelRotSigma0, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2,
      Equiv.swap_apply_of_ne_of_ne h2 h3]

private theorem pm_peel_rot_isPlanarPair {n : ℕ} {σ₀ m : Perm (Fin n)} {a b : Fin n}
    (hplanar : IsPlanarPair σ₀ m) (hsame : ∀ x, σ₀.SameCycle x (m x))
    (hab : a ≠ b) (hma : m a = b) (hmb : m b = a)
    (hσ₀a : σ₀ a = b) (htwo : σ₀ b ≠ a) (hsb_ne_b : σ₀ b ≠ b)
    (hσ₀_a : pmPeelRotSigma0 σ₀ a b a = a) (hσ₀_b : pmPeelRotSigma0 σ₀ a b b = b)
    (hσ₁_a : (m * Equiv.swap a b) a = a) (hσ₁_b : (m * Equiv.swap a b) b = b) :
    IsPlanarPair (restrictTwoFixed (pmPeelRotSigma0 σ₀ a b) hσ₀_a hσ₀_b)
      (restrictTwoFixed (m * Equiv.swap a b) hσ₁_a hσ₁_b) := by
  have hia_ne_a : σ₀⁻¹ a ≠ a := fun h => hab (by
    have := congrArg σ₀ h; rw [perm_apply_inv, hσ₀a] at this; exact this)
  have hia_ne_b : σ₀⁻¹ a ≠ b := fun h => htwo (by
    have := congrArg σ₀ h; rw [perm_apply_inv] at this; exact this.symm)
  obtain ⟨_, _, hσ₀_ia, hσ₀_other⟩ := pm_peel_rot_apply hab hσ₀a htwo hsb_ne_b
  let σ₀_ext := pmPeelRotSigma0 σ₀ a b
  let σ₁_ext := m * Equiv.swap a b
  have hσ₁_other : ∀ x, x ≠ a → x ≠ b → σ₁_ext x = m x := fun x hxa hxb => by
    simp [σ₁_ext, Equiv.swap_apply_of_ne_of_ne hxa hxb]
  let τ₀ := restrictTwoFixed σ₀_ext hσ₀_a hσ₀_b
  let τ₁ := restrictTwoFixed σ₁_ext hσ₁_a hσ₁_b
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
  have hτ₀_oc : orbitCount τ₀ = orbitCount σ₀ := by
    have h1 := orbitCount_mul_swap_add_one hσ₀_b hia_ne_b
    have h2 : orbitCount σ₀ + 1 = orbitCount (σ₀_ext * Equiv.swap (σ₀⁻¹ a) b) := by
      conv_lhs => rw [hσ₀_from_ext]
      exact orbitCount_mul_swap_add_one hσ₀_mid_a hia_ne_a
    have h3 : orbitCount τ₀ + 2 = orbitCount σ₀_ext :=
      orbitCount_restrictTwoFixed hab σ₀_ext hσ₀_a hσ₀_b
    dsimp only [σ₀_ext] at h1 h2 h3; omega
  have hτ₁_oc : orbitCount τ₁ + 1 = orbitCount m := by
    have h1 : orbitCount σ₁_ext = orbitCount m + 1 := orbitCount_mul_swap_twoCycle hab hma hmb
    have h2 : orbitCount τ₁ + 2 = orbitCount σ₁_ext :=
      orbitCount_restrictTwoFixed hab σ₁_ext hσ₁_a hσ₁_b
    omega
  have hface_eq : m * σ₀ = (σ₁_ext * σ₀_ext) * Equiv.swap (σ₀⁻¹ a) b := by
    ext z
    by_cases hza : z = a
    · subst z
      simp only [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hia_ne_a.symm hab,
        σ₀_ext, hσ₀_a, σ₁_ext, hσ₁_a, hσ₀a, hmb]
    · by_cases hzb : z = b
      · subst z
        simp only [Perm.mul_apply, Equiv.swap_apply_right, σ₀_ext, hσ₀_ia,
          hσ₁_other (σ₀ b) htwo hsb_ne_b]
      · by_cases hzia : z = σ₀⁻¹ a
        · subst z
          simp only [Perm.mul_apply, perm_apply_inv, Equiv.swap_apply_left,
            σ₀_ext, hσ₀_b, σ₁_ext, hσ₁_b, hma]
        · have h1 : σ₀ z ≠ a := fun h => hzia (σ₀.injective (by rw [perm_apply_inv]; exact h))
          have h2 : σ₀ z ≠ b := fun h => hza (σ₀.injective (h.trans hσ₀a.symm))
          simp only [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzia hzb,
            σ₀_ext, hσ₀_other z hza hzb hzia, hσ₁_other (σ₀ z) h1 h2]
  have hτ_face_oc : orbitCount (τ₁ * τ₀) + 1 = orbitCount (m * σ₀) := by
    have hfa : (σ₁_ext * σ₀_ext) a = a := by
      simp only [Perm.mul_apply, σ₀_ext, hσ₀_a, σ₁_ext, hσ₁_a]
    have hfb : (σ₁_ext * σ₀_ext) b = b := by
      simp only [Perm.mul_apply, σ₀_ext, hσ₀_b, σ₁_ext, hσ₁_b]
    have h1 : orbitCount (m * σ₀) + 1 = orbitCount (σ₁_ext * σ₀_ext) := by
      rw [hface_eq]; exact orbitCount_mul_swap_add_one hfb hia_ne_b
    rw [show τ₁ * τ₀ = restrictTwoFixed (σ₁_ext * σ₀_ext) hfa hfb from
      restrictTwoFixed_mul σ₁_ext σ₀_ext hσ₁_a hσ₁_b hσ₀_a hσ₀_b]
    have h2 := orbitCount_restrictTwoFixed hab (σ₁_ext * σ₀_ext) hfa hfb
    omega
  have hsame' : ∀ x : {x : Fin n // x ≠ a ∧ x ≠ b}, τ₀.SameCycle x (τ₁ x) := fun x => by
    have hsc_τ₀ : ∀ u v : {x : Fin n // x ≠ a ∧ x ≠ b},
        τ₀.SameCycle u v ↔ σ₀.SameCycle u.val v.val := fun u v => by
      rw [restrictTwoFixed_sameCycle_iff]
      conv_rhs => rw [hσ₀_from_ext]
      rw [Equiv.Perm.sameCycle_mul_swap_iff_of_apply_eq_self hσ₀_mid_a
          u.property.left v.property.left,
        Equiv.Perm.sameCycle_mul_swap_iff_of_apply_eq_self hσ₀_b
          u.property.right v.property.right]
    rw [hsc_τ₀, restrictTwoFixed_apply_val, hσ₁_other x.val x.property.left x.property.right]
    exact hsame x.val
  have hcard' : Nat.card {x : Fin n // x ≠ a ∧ x ≠ b} + 2 = Nat.card (Fin n) :=
    card_subtype_ne_two hab
  rw [isPlanarPair_iff] at hplanar ⊢
  rw [card_monodromy_eq_orbitCount_of_sameCycle σ₀ m hsame] at hplanar
  rw [card_monodromy_eq_orbitCount_of_sameCycle τ₀ τ₁ hsame']
  dsimp only [τ₀, τ₁, σ₀_ext, σ₁_ext] at hτ₀_oc hτ₁_oc hτ_face_oc ⊢
  omega

private def pmRemovePairEquiv {k : ℕ} {a b : Fin (2 * (k + 1))}
    (hb_val : b.val = if a.val = 0 then 2 * (k + 1) - 1 else a.val - 1) :
    Fin (2 * k) ≃ {x : Fin (2 * (k + 1)) // x ≠ a ∧ x ≠ b} :=
  if ha0 : a.val = 0 then
    { toFun := fun i => ⟨⟨i.val + 1, by have := i.isLt; omega⟩,
        fun h => by have : i.val + 1 = a.val := congrArg Fin.val h; omega,
        fun h => by
          have : i.val + 1 = b.val := congrArg Fin.val h
          have hi := i.isLt
          have hb' : b.val = 2 * (k + 1) - 1 := by simpa only [ha0, ↓reduceIte] using hb_val
          omega⟩
      invFun := fun x => ⟨x.val.val - 1, by
        have h1 : x.val.val ≠ a.val := fun h => x.property.left (Fin.ext h)
        have h2 : x.val.val ≠ b.val := fun h => x.property.right (Fin.ext h)
        have hb' : b.val = 2 * (k + 1) - 1 := by simpa only [ha0, ↓reduceIte] using hb_val
        have hlt : x.val.val < 2 * (k + 1) := x.val.isLt
        omega⟩
      left_inv := fun i => by ext; dsimp only; omega
      right_inv := fun x => by
        ext; dsimp only
        have h1 : x.val.val ≠ a.val := fun h => x.property.left (Fin.ext h)
        omega }
  else
    { toFun := fun i =>
        ⟨⟨if i.val < b.val then i.val else i.val + 2, by have := i.isLt; split_ifs <;> omega⟩,
          fun h => by
            have hv : (if i.val < b.val then i.val else i.val + 2) = a.val := congrArg Fin.val h
            have hb' : b.val = a.val - 1 := by simpa only [ha0, ↓reduceIte] using hb_val
            split_ifs at hv <;> omega,
          fun h => by
            have hv : (if i.val < b.val then i.val else i.val + 2) = b.val := congrArg Fin.val h
            have hb' : b.val = a.val - 1 := by simpa only [ha0, ↓reduceIte] using hb_val
            split_ifs at hv <;> omega⟩
      invFun := fun x =>
        ⟨if x.val.val < b.val then x.val.val else x.val.val - 2, by
          have h1 : x.val.val ≠ a.val := fun h => x.property.left (Fin.ext h)
          have h2 : x.val.val ≠ b.val := fun h => x.property.right (Fin.ext h)
          have hb' : b.val = a.val - 1 := by simpa only [ha0, ↓reduceIte] using hb_val
          have hlt : x.val.val < 2 * (k + 1) := x.val.isLt
          split_ifs <;> omega⟩
      left_inv := fun i => by ext; dsimp only; split_ifs <;> omega
      right_inv := fun x => by
        ext; dsimp only
        have h1 : x.val.val ≠ a.val := fun h => x.property.left (Fin.ext h)
        have h2 : x.val.val ≠ b.val := fun h => x.property.right (Fin.ext h)
        have hb' : b.val = a.val - 1 := by simpa only [ha0, ↓reduceIte] using hb_val
        split_ifs <;> omega }

private theorem pm_removePairEquiv_mono {k : ℕ} {a b : Fin (2 * (k + 1))}
    (hb_val : b.val = if a.val = 0 then 2 * (k + 1) - 1 else a.val - 1)
    {i j : Fin (2 * k)} (hij : i < j) :
    (pmRemovePairEquiv hb_val i).val < (pmRemovePairEquiv hb_val j).val := by
  have hij' : i.val < j.val := hij
  dsimp only [pmRemovePairEquiv]
  split_ifs with ha0
  · simp only [Equiv.coe_fn_mk, Fin.lt_def]; omega
  · simp only [Equiv.coe_fn_mk, Fin.lt_def]; split_ifs <;> omega

private theorem pm_removePairEquiv_conj {k : ℕ} (hk_pos : 0 < k)
    {a b : Fin (2 * (k + 1))} (hab : a ≠ b)
    (hσ₀a : (finRotate (2 * (k + 1)))⁻¹ a = b)
    (htwo : (finRotate (2 * (k + 1)))⁻¹ b ≠ a)
    (hsb_ne_b : (finRotate (2 * (k + 1)))⁻¹ b ≠ b)
    (hb_val : b.val = if a.val = 0 then 2 * (k + 1) - 1 else a.val - 1)
    {hσ₀_a : pmPeelRotSigma0 (finRotate (2 * (k + 1)))⁻¹ a b a = a}
    {hσ₀_b : pmPeelRotSigma0 (finRotate (2 * (k + 1)))⁻¹ a b b = b} :
    (pmRemovePairEquiv hb_val).symm.permCongr
      (restrictTwoFixed (pmPeelRotSigma0 (finRotate (2 * (k + 1)))⁻¹ a b) hσ₀_a hσ₀_b) =
      (finRotate (2 * k))⁻¹ := by
  let n := 2 * (k + 1)
  have hn : 0 < n := by omega
  let σ₀ : Perm (Fin n) := (finRotate n)⁻¹
  let e := pmRemovePairEquiv hb_val
  let τ₀ := restrictTwoFixed (pmPeelRotSigma0 σ₀ a b) hσ₀_a hσ₀_b
  obtain ⟨_, _, hσ₀_ia, hσ₀_other⟩ := pm_peel_rot_apply hab hσ₀a htwo hsb_ne_b
  ext i
  have htarget : ((e.symm.permCongr τ₀) i).val = (e.symm (τ₀ (e i))).val := by
    simp [Equiv.permCongr_apply]
  rw [htarget, finRotate_inv_apply_val (by omega : 0 < 2 * k)]
  have hia_val : (σ₀⁻¹ a).val = if a.val + 1 = n then 0 else a.val + 1 := by
    -- unfold σ₀⁻¹ = ((finRotate n)⁻¹)⁻¹ to finRotate n
    change (finRotate n a).val = _; exact finRotate_apply_val hn a
  have hsb_val : (σ₀ b).val = if b.val = 0 then n - 1 else b.val - 1 :=
    finRotate_inv_apply_val hn b
  have hτval : (τ₀ (e i)).val.val =
      if (e i).val.val = (σ₀⁻¹ a).val then (σ₀ b).val else (σ₀ (e i).val).val := by
    rw [restrictTwoFixed_apply_val]
    by_cases h : (e i).val = σ₀⁻¹ a
    · have hv : (e i).val.val = (σ₀⁻¹ a).val := congrArg Fin.val h
      simp only [hv, ↓reduceIte]; rw [h, hσ₀_ia]
    · have hv : (e i).val.val ≠ (σ₀⁻¹ a).val := fun h' => h (Fin.ext h')
      simp only [hv, ↓reduceIte]
      rw [hσ₀_other (e i).val (e i).property.left (e i).property.right h]
  have hσval : (σ₀ (e i).val).val =
      if (e i).val.val = 0 then n - 1 else (e i).val.val - 1 :=
    finRotate_inv_apply_val hn (e i).val
  have hi_lt : i.val < 2 * k := i.isLt
  have ha_lt : a.val < n := a.isLt
  by_cases ha0 : a.val = 0
  · have hb' : b.val = n - 1 := by simpa only [ha0, ↓reduceIte] using hb_val
    have hia' : (σ₀⁻¹ a).val = 1 := by rw [hia_val, ite_eq_right (by omega)]; omega
    have hsb' : (σ₀ b).val = n - 2 := by rw [hsb_val, ite_eq_right (by omega)]; omega
    have he_val : (e i).val.val = i.val + 1 := by simp [e, pmRemovePairEquiv, ha0]
    have he_symm_val : (e.symm (τ₀ (e i))).val = (τ₀ (e i)).val.val - 1 := by
      simp [e, pmRemovePairEquiv, ha0]
    rw [he_symm_val, hτval, hσval, he_val, hia', hsb']
    by_cases hi0 : i.val = 0
    · simp only [hi0, zero_add, ↓reduceIte]; omega
    · simp only [hi0, show i.val + 1 ≠ 1 by omega, show i.val + 1 ≠ 0 by omega, ↓reduceIte]; omega
  · have hb' : b.val = a.val - 1 := by simpa only [ha0, ↓reduceIte] using hb_val
    have he_val : (e i).val.val = if i.val < b.val then i.val else i.val + 2 := by
      simp only [e, pmRemovePairEquiv, ha0, ↓reduceDIte, Equiv.coe_fn_mk]
    have he_symm_val : (e.symm (τ₀ (e i))).val =
        if (τ₀ (e i)).val.val < b.val then (τ₀ (e i)).val.val else (τ₀ (e i)).val.val - 2 := by
      simp only [e, pmRemovePairEquiv, ha0, ↓reduceDIte, Equiv.coe_fn_symm_mk]
    rw [he_symm_val, hτval, hσval, he_val]
    by_cases hi_lt_b : i.val < b.val
    · rw [ite_eq_left hi_lt_b]
      by_cases hi0 : i.val = 0
      · rw [ite_eq_left hi0, ite_eq_left hi0]
        by_cases ha_top : a.val + 1 = n
        · have hia' : (σ₀⁻¹ a).val = 0 := by rw [hia_val, ite_eq_left ha_top]
          have hsb' : (σ₀ b).val = n - 3 := by rw [hsb_val, ite_eq_right (by omega)]; omega
          rw [hia', hsb', ite_eq_left hi0, ite_eq_left (by omega : n - 3 < b.val)]; omega
        · have hia' : (σ₀⁻¹ a).val = a.val + 1 := by rw [hia_val, ite_eq_right ha_top]
          rw [hia', ite_eq_right (by omega : i.val ≠ a.val + 1),
            ite_eq_right (by omega : ¬ n - 1 < b.val)]; omega
      · have hia_ne : i.val ≠ (σ₀⁻¹ a).val := by rw [hia_val]; split_ifs <;> omega
        rw [ite_eq_right hi0, ite_eq_right hi0, ite_eq_right hia_ne,
          ite_eq_left (by omega : i.val - 1 < b.val)]
    · rw [ite_eq_right hi_lt_b]
      by_cases hi_eq_b : i.val = b.val
      · have hia' : (σ₀⁻¹ a).val = a.val + 1 := by rw [hia_val, ite_eq_right (by omega)]
        rw [hia', ite_eq_left (by omega : i.val + 2 = a.val + 1)]
        by_cases hb0 : b.val = 0
        · have hsb' : (σ₀ b).val = n - 1 := by rw [hsb_val, ite_eq_left hb0]
          rw [hsb', ite_eq_left (by omega : i.val = 0),
            ite_eq_right (by omega : ¬ n - 1 < b.val)]; omega
        · have hsb' : (σ₀ b).val = b.val - 1 := by rw [hsb_val, ite_eq_right hb0]
          rw [hsb', ite_eq_right (by omega : i.val ≠ 0),
            ite_eq_left (by omega : b.val - 1 < b.val)]; omega
      · have hia_ne : i.val + 2 ≠ (σ₀⁻¹ a).val := by rw [hia_val]; split_ifs <;> omega
        rw [ite_eq_right (by omega : i.val ≠ 0), ite_eq_right hia_ne,
          ite_eq_right (by omega : i.val + 2 ≠ 0),
          ite_eq_right (by omega : ¬ i.val + 2 - 1 < b.val)]; omega

private theorem pm_nonCrossing_of_peel {k : ℕ} {m : Perm (Fin (2 * (k + 1)))}
    {a b : Fin (2 * (k + 1))} (hm_inv : ∀ x, m (m x) = x) (hma : m a = b) (hmb : m b = a)
    (hb_val : b.val = if a.val = 0 then 2 * (k + 1) - 1 else a.val - 1)
    {hσ₁_a : (m * Equiv.swap a b) a = a} {hσ₁_b : (m * Equiv.swap a b) b = b}
    (hnc' : IsNonCrossing ((pmRemovePairEquiv hb_val).symm.permCongr
      (restrictTwoFixed (m * Equiv.swap a b) hσ₁_a hσ₁_b))) :
    IsNonCrossing m := by
  let n := 2 * (k + 1)
  let e := pmRemovePairEquiv hb_val
  let τ₁ := restrictTwoFixed (m * Equiv.swap a b) hσ₁_a hσ₁_b
  let m' := e.symm.permCongr τ₁
  rw [isNonCrossing_iff] at hnc' ⊢
  intro x₁ x₂ x₃ x₄ h12 h23 h34 ⟨hm13, hm24⟩
  have h12' : x₁.val < x₂.val := h12
  have h23' : x₂.val < x₃.val := h23
  have h34' : x₃.val < x₄.val := h34
  have hx₄_lt : x₄.val < n := x₄.isLt
  have ha_lt : a.val < n := a.isLt
  have hne_pair : ∀ (u w : Fin n), m u = w →
      ((u.val + 1 < w.val ∧ w.val + 1 < n) ∨ (0 < u.val ∧ u.val + 1 < w.val)) →
      (u ≠ a ∧ u ≠ b) ∧ (w ≠ a ∧ w ≠ b) := by
    intro u w hmu hgap
    have hmw : m w = u := by rw [← hmu, hm_inv]
    have h1 : ¬ (u = a ∧ w = b) := by rintro ⟨rfl, rfl⟩; split_ifs at hb_val <;> omega
    have h2 : ¬ (u = b ∧ w = a) := by rintro ⟨rfl, rfl⟩; split_ifs at hb_val <;> omega
    exact ⟨⟨fun hu => h1 ⟨hu, by rw [← hmu, hu, hma]⟩,
        fun hu => h2 ⟨hu, by rw [← hmu, hu, hmb]⟩⟩,
      ⟨fun hw => h2 ⟨by rw [← hmw, hw, hma], hw⟩,
        fun hw => h1 ⟨by rw [← hmw, hw, hmb], hw⟩⟩⟩
  obtain ⟨hx₁, hx₃⟩ := hne_pair x₁ x₃ hm13 (Or.inl ⟨by omega, by omega⟩)
  obtain ⟨hx₂, hx₄⟩ := hne_pair x₂ x₄ hm24 (Or.inr ⟨by omega, by omega⟩)
  have hlt_y : ∀ (u v : {x : Fin n // x ≠ a ∧ x ≠ b}), u.val < v.val → e.symm u < e.symm v := by
    intro u v huv
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · exact lt_irrefl u.val ((e.symm.injective heq.symm) ▸ huv)
    · have h := pm_removePairEquiv_mono hb_val hgt
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
      exact lt_asymm huv h
  have hm'_eq : ∀ (u v : {x : Fin n // x ≠ a ∧ x ≠ b}),
      m u.val = v.val → m' (e.symm u) = e.symm v := by
    intro u v huv
    simp only [m', Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    congr 1; apply Subtype.ext
    rw [restrictTwoFixed_apply_val, Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne u.property.left u.property.right, huv]
  exact hnc' (e.symm ⟨x₁, hx₁⟩) (e.symm ⟨x₂, hx₂⟩) (e.symm ⟨x₃, hx₃⟩) (e.symm ⟨x₄, hx₄⟩)
    (hlt_y _ _ h12) (hlt_y _ _ h23) (hlt_y _ _ h34) ⟨hm'_eq _ _ hm13, hm'_eq _ _ hm24⟩

/-- If a fixed-point-free involution `m` on `Fin (2 * k)` forms a planar pair with the outer
boundary rotation `(finRotate (2 * k))⁻¹`, then `m` is non-crossing. -/
theorem isNonCrossing_of_isPlanarPair :
    ∀ {k : ℕ} {m : Perm (Fin (2 * k))},
      IsPlanarPair (finRotate (2 * k))⁻¹ m →
      (∀ b, m (m b) = b) → (∀ b, m b ≠ b) →
      IsNonCrossing m
  | 0, _, _, _, _ => by
    rw [isNonCrossing_iff]
    exact fun a _ _ _ _ _ _ => Fin.elim0 a
  | k + 1, m, hplanar, hm_inv, hm_ne => by
    let n := 2 * (k + 1)
    let σ₀ : Perm (Fin n) := (finRotate n)⁻¹
    have hn : 0 < n := by omega
    have hsame : ∀ x : Fin n, σ₀.SameCycle x (m x) := fun x =>
      finRotate_inv_sameCycle_all hn x (m x)
    have hmon : Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure {σ₀, m}) (Fin n)) = 1 := by
      rw [card_monodromy_eq_orbitCount_of_sameCycle σ₀ m hsame]
      exact orbitCount_finRotate_inv hn
    have hoc_σ₀ : orbitCount σ₀ = 1 := orbitCount_finRotate_inv hn
    have hoc_m : 2 * orbitCount m = n := by
      have h := two_mul_orbitCount_of_fpf_inv hm_inv hm_ne
      rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at h
    have hface_lt : Nat.card (Fin n) < 2 * orbitCount (m * σ₀) := by
      rw [isPlanarPair_iff] at hplanar
      -- rewrite hplanar using local abbreviations σ₀ and n
      change orbitCount σ₀ + orbitCount m + orbitCount (m * σ₀) =
        Nat.card (Fin n) +
          2 * Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure {σ₀, m}) (Fin n))
        at hplanar
      rw [hmon, hoc_σ₀, Nat.card_eq_fintype_card, Fintype.card_fin] at hplanar
      rw [Nat.card_eq_fintype_card, Fintype.card_fin]
      omega
    obtain ⟨a, hfix⟩ := exists_fixed_of_lt_two_mul_orbitCount hface_lt
    let b : Fin n := m a
    have hab : a ≠ b := (hm_ne a).symm
    have hσ₀a : σ₀ a = b :=
      calc σ₀ a = m (m (σ₀ a)) := (hm_inv (σ₀ a)).symm
        _ = m a := congrArg m hfix
    have hmb : m b = a := hm_inv a
    have hb_val : b.val = if a.val = 0 then n - 1 else a.val - 1 := by
      have := finRotate_inv_apply_val hn a
      rwa [show ((finRotate n)⁻¹ a) = b from hσ₀a] at this
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [isNonCrossing_iff]
      intro x₁ x₂ x₃ x₄ h12 h23 h34 _
      have h1 : x₁.val < x₂.val := h12
      have h2 : x₂.val < x₃.val := h23
      have h3 : x₃.val < x₄.val := h34
      have h4 : x₄.val < n := x₄.isLt
      omega
    · have ha_lt : a.val < n := a.isLt
      have hb_lt : b.val < n := b.isLt
      have htwo : σ₀ b ≠ a := by
        intro heq
        have h1 : (σ₀ b).val = if b.val = 0 then n - 1 else b.val - 1 :=
          finRotate_inv_apply_val hn b
        have h2 : (σ₀ b).val = a.val := congrArg Fin.val heq
        split_ifs at hb_val h1 <;> omega
      have hsb_ne_b : σ₀ b ≠ b := by
        intro heq
        have h1 : (σ₀ b).val = if b.val = 0 then n - 1 else b.val - 1 :=
          finRotate_inv_apply_val hn b
        have h2 : (σ₀ b).val = b.val := congrArg Fin.val heq
        split_ifs at h1 <;> omega
      obtain ⟨hσ₀_a, hσ₀_b, _, _⟩ := pm_peel_rot_apply hab hσ₀a htwo hsb_ne_b
      have hσ₁_a : (m * Equiv.swap a b) a = a := by simp [hmb]
      have hσ₁_b : (m * Equiv.swap a b) b = b := by simp [b]
      have hplanar' := pm_peel_rot_isPlanarPair hplanar hsame hab rfl hmb hσ₀a htwo hsb_ne_b
        hσ₀_a hσ₀_b hσ₁_a hσ₁_b
      let e := pmRemovePairEquiv hb_val
      let τ₁ := restrictTwoFixed (m * Equiv.swap a b) hσ₁_a hσ₁_b
      let m' : Perm (Fin (2 * k)) := e.symm.permCongr τ₁
      have hplanar_m' : IsPlanarPair (finRotate (2 * k))⁻¹ m' := by
        rw [← pm_removePairEquiv_conj hk_pos hab hσ₀a htwo hsb_ne_b hb_val (hσ₀_a := hσ₀_a)
          (hσ₀_b := hσ₀_b)]
        exact (isPlanarPair_permCongr e.symm).mpr hplanar'
      have hm'_inv : ∀ i, m' (m' i) = i := fun i => by
        simp only [m', Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
        have hτ₁_inv : ∀ x : {x : Fin n // x ≠ a ∧ x ≠ b}, τ₁ (τ₁ x) = x := fun x => by
          apply Subtype.ext
          rw [restrictTwoFixed_apply_val, restrictTwoFixed_apply_val, Perm.mul_apply,
            Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne x.property.left x.property.right]
          have h1 : m x.val ≠ a := fun h => x.property.right (by rw [← hm_inv x.val, h])
          have h2 : m x.val ≠ b := fun h => x.property.left (by rw [← hm_inv x.val, h, hmb])
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2, hm_inv]
        rw [hτ₁_inv, Equiv.symm_apply_apply]
      have hm'_ne : ∀ i, m' i ≠ i := fun i h => by
        have h1 : τ₁ (e i) = e i := by
          have := congrArg e h; simpa [m', Equiv.permCongr_apply] using this
        have h2 := congrArg Subtype.val h1
        rw [restrictTwoFixed_apply_val, Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne (e i).property.left (e i).property.right] at h2
        exact hm_ne (e i).val h2
      exact pm_nonCrossing_of_peel hm_inv rfl hmb hb_val
        (isNonCrossing_of_isPlanarPair hplanar_m' hm'_inv hm'_ne)

/-! ### Outer Matchings of Planar Diagrams Are Non-Crossing -/

private theorem pm_smooth_crossings_planar {k n : ℕ}
    {wiring : Perm (HalfEdge k n)} (hplanar_pair : IsPlanarPair (diagramRotation k n) wiring)
    {inner : Fin n → Perm (Fin 4)}
    (hinner_inv : ∀ i s, inner i (inner i s) = s)
    (hinner_ne : ∀ i s, inner i s ≠ s)
    (hinner_nc : ∀ i, IsNonCrossing (k := 2) (inner i)) :
    ∀ (r : ℕ), r ≤ n →
      ∃ σ : Perm (HalfEdge k n),
        IsPlanarPair σ wiring ∧
        (∀ b : Fin (2 * k), σ (.inl b) = .inl ((finRotate (2 * k))⁻¹ b)) ∧
        (∀ (i : Fin n) (s : Fin 4), i.val < r → σ (.inr (i, s)) = .inr (i, inner i s)) ∧
        (∀ (i : Fin n) (s : Fin 4), r ≤ i.val → σ (.inr (i, s)) = .inr (i, finRotate 4 s)) := by
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨diagramRotation k n, hplanar_pair, fun b => diagramRotation_inl k n b,
      fun i _ hi => by omega, fun i s _ => diagramRotation_inr k n i s⟩
  | succ r ihr =>
    intro hr
    obtain ⟨σ, hσ_pl, hσ_inl, hσ_lt, hσ_ge⟩ := ihr (by omega)
    let i₀ : Fin n := ⟨r, by omega⟩
    have hi₀_val : i₀.val = r := rfl
    let a : HalfEdge k n := if inner i₀ 0 = 1 then .inr (i₀, 0) else .inr (i₀, 1)
    let b : HalfEdge k n := if inner i₀ 0 = 1 then .inr (i₀, 2) else .inr (i₀, 3)
    have hsc : σ.SameCycle a b := by
      dsimp only [a, b]
      split_ifs
      · refine ⟨2, ?_⟩
        rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, Perm.coe_pow]
        simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
        rw [hσ_ge i₀ 0 (le_refl r), hσ_ge i₀ (finRotate 4 0) (le_refl r)]; rfl
      · refine ⟨2, ?_⟩
        rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, Perm.coe_pow]
        simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
        rw [hσ_ge i₀ 1 (le_refl r), hσ_ge i₀ (finRotate 4 1) (le_refl r)]; rfl
    have hσ'_pl : IsPlanarPair (Equiv.swap a b * σ) wiring := by
      rw [isPlanarPair_iff] at hσ_pl ⊢
      exact orbitCount_swap_mul_add_orbitCount_add_orbitCount_mul_swap_mul_eq hsc hσ_pl
    have hab_ne_inl : ∀ b' : Fin (2 * k), .inl b' ≠ a ∧ .inl b' ≠ b := fun b' => by
      dsimp only [a, b]; split_ifs <;> simp
    have hab_ne_other : ∀ (i : Fin n) (s : Fin 4), i ≠ i₀ → .inr (i, s) ≠ a ∧ .inr (i, s) ≠ b :=
      fun i s hi => by dsimp only [a, b]; split_ifs <;> simp [hi]
    have hfin4 : ∀ t : Fin 4, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by decide
    refine ⟨Equiv.swap a b * σ, hσ'_pl, ?_, ?_, ?_⟩
    · intro b'
      rw [Perm.mul_apply, hσ_inl]
      have h := hab_ne_inl ((finRotate (2 * k))⁻¹ b')
      exact Equiv.swap_apply_of_ne_of_ne h.left h.right
    · intro i s hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · have hne : i ≠ i₀ := fun h => by have := congrArg Fin.val h; omega
        rw [Perm.mul_apply, hσ_lt i s hlt]
        have h := hab_ne_other i (inner i s) hne
        exact Equiv.swap_apply_of_ne_of_ne h.left h.right
      · have hi0 : i = i₀ := Fin.ext heq; subst hi0
        rw [Perm.mul_apply, hσ_ge i₀ s (le_refl r)]
        rcases eq_slot01_or_slot03 (hinner_inv i₀) (hinner_ne i₀) (hinner_nc i₀) with
          ⟨h0, h1, h2, h3⟩ | ⟨h0, h3, h1, h2⟩
        · dsimp only [a, b]; rw [ite_eq_left h0, ite_eq_left h0]
          rcases hfin4 s with rfl | rfl | rfl | rfl
          · rw [h0]; exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
          · rw [h1]; exact Equiv.swap_apply_right _ _
          · rw [h2]; exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
          · rw [h3]; exact Equiv.swap_apply_left _ _
        · have hne01 : inner i₀ 0 ≠ 1 := by rw [h0]; decide
          dsimp only [a, b]; rw [ite_eq_right hne01, ite_eq_right hne01]
          rcases hfin4 s with rfl | rfl | rfl | rfl
          · rw [h0]; exact Equiv.swap_apply_left _ _
          · rw [h1]; exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
          · rw [h2]; exact Equiv.swap_apply_right _ _
          · rw [h3]; exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
    · intro i s hi
      have hne : i ≠ i₀ := fun h => by have := congrArg Fin.val h; omega
      rw [Perm.mul_apply, hσ_ge i s (by omega)]
      have h := hab_ne_other i (finRotate 4 s) hne
      exact Equiv.swap_apply_of_ne_of_ne h.left h.right

/-- Gluing fixed-point-free non-crossing local smoothings `S i` into a planar wiring
`wiring : Perm (HalfEdge k n)` yields a non-crossing outer matching `m`. -/
theorem isNonCrossing_outerMatch_of_isPlanarWiring {k n : ℕ}
    {wiring : Perm (HalfEdge k n)}
    (hplanar : IsPlanarWiring wiring)
    (hw_inv : ∀ h, wiring (wiring h) = h)
    (hw_ne : ∀ h, wiring h ≠ h)
    {inner : Fin n → Perm (Fin 4)}
    (hinner_inv : ∀ i s, inner i (inner i s) = s)
    (hinner_ne : ∀ i s, inner i s ≠ s)
    (hinner_nc : ∀ i, IsNonCrossing (k := 2) (inner i))
    {m : Perm (Fin (2 * k))}
    (hm_inv : ∀ b, m (m b) = b)
    (hm_ne : ∀ b, m b ≠ b)
    (houter : ∀ b : Fin (2 * k), ∃ t : ℕ, 0 < t ∧
      ((Perm.sumCongr (1 : Perm (Fin (2 * k)))
          { toFun := fun p => (p.fst, inner p.fst p.snd)
            invFun := fun p => (p.fst, inner p.fst p.snd)
            left_inv := fun ⟨i, s⟩ => Prod.ext rfl (hinner_inv i s)
            right_inv := fun ⟨i, s⟩ => Prod.ext rfl (hinner_inv i s) } * wiring) ^ t) (.inl b) =
        .inl (m b) ∧
      ∀ d : ℕ, 0 < d → d < t →
        ∃ p : Fin n × Fin 4,
          ((Perm.sumCongr (1 : Perm (Fin (2 * k)))
              { toFun := fun p => (p.fst, inner p.fst p.snd)
                invFun := fun p => (p.fst, inner p.fst p.snd)
                left_inv := fun ⟨i, s⟩ => Prod.ext rfl (hinner_inv i s)
                right_inv := fun ⟨i, s⟩ => Prod.ext rfl (hinner_inv i s) } * wiring) ^ d) (.inl b) =
            .inr p) :
    IsNonCrossing m := by
  let innerPerm : Perm (Fin n × Fin 4) :=
    { toFun := fun p => (p.fst, inner p.fst p.snd)
      invFun := fun p => (p.fst, inner p.fst p.snd)
      left_inv := fun ⟨i, s⟩ => Prod.ext rfl (hinner_inv i s)
      right_inv := fun ⟨i, s⟩ => Prod.ext rfl (hinner_inv i s) }
  let ρ₀ : Perm (HalfEdge k n) := Perm.sumCongr (1 : Perm (Fin (2 * k))) innerPerm
  obtain ⟨σ₀, hσ₀_pl, hσ₀_inl, hσ₀_lt, -⟩ :=
    pm_smooth_crossings_planar ((isPlanarWiring_iff wiring).mp hplanar)
      hinner_inv hinner_ne hinner_nc n le_rfl
  have hσ₀_inr : ∀ p : Fin n × Fin 4, ∃ q : Fin n × Fin 4,
      q ≠ p ∧ σ₀ (.inr p) = .inr q ∧ σ₀ (.inr q) = .inr p := by
    rintro ⟨i, s⟩
    refine ⟨(i, inner i s), fun h => hinner_ne i s (congrArg Prod.snd h),
      hσ₀_lt i s i.isLt, ?_⟩
    rw [hσ₀_lt i (inner i s) i.isLt, hinner_inv]
  have hρ₀_inl : ∀ b : Fin (2 * k), ρ₀ (.inl b) = .inl b := fun _ => rfl
  have hρ₀_inr : ∀ p : Fin n × Fin 4, ρ₀ (.inr p) = σ₀ (.inr p) := fun ⟨i, s⟩ =>
    (hσ₀_lt i s i.isLt).symm
  have hplanar_m : IsPlanarPair (finRotate (2 * k))⁻¹ m :=
    isPlanarPair_of_innerTwoCycles (Nat.card (Fin n × Fin 4)) rfl
      hσ₀_pl hw_inv hw_ne hσ₀_inl hσ₀_inr hρ₀_inl hρ₀_inr
      ((isOuterMatch_iff ρ₀ wiring m).mpr houter)
  exact isNonCrossing_of_isPlanarPair hplanar_m hm_inv hm_ne

end Papers.arxiv_math_0606542
