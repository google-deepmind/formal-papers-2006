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

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Papers.arxiv_math_0606542.ElementaryAlgebra
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic
public import TauCeti.KnotTheory.PDCode.Planar

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Ribbon-Graph Planarity and Shared Permutation Helpers

This module formalizes combinatorial genus-0 (spherical) planarity for ribbon graphs and planar
tangle/wiring diagrams, building on `TauCeti`'s Euler-characteristic machinery
(`TauCeti.GroupTheory.Perm.SwapFactors` and `TauCeti.KnotTheory.PDCode.Planar`):

- `HalfEdge k n` and `boundaryParity`: half-edges of a `2k`-boundary, `n`-crossing diagram.
- `IsNonCrossing`: cyclic non-crossing condition on matchings of `Fin (2 * k)`.
- `IsPlanarPair σ₀ σ₁`: spherical Euler bound
  `orbitCount σ₀ + orbitCount σ₁ + orbitCount (σ₁ * σ₀) = |α| + 2 * c`.
- `diagramRotation k n` and `IsPlanarWiring wiring`: spherical planarity of a `2k`-boundary,
  `n`-crossing tangle or wiring diagram (equivalent to `TauCeti.PDCode.IsPlanar` when `k = 0`).
- Shared permutation helpers (`restrictTwoFixed`, `orbitCount_restrictTwoFixed`,
  `orbitCount_mul_swap_twoCycle`, `card_monodromy_eq_orbitCount_of_sameCycle`,
  `two_mul_orbitCount_of_fpf_inv`, `exists_fixed_of_lt_two_mul_orbitCount`).
-/

public section

namespace Papers.arxiv_math_0606542

open Equiv Equiv.Perm TauCeti

/-- Parity (`false` for even, `true` for odd) of a boundary point `b : Fin (2 * k)`. -/
@[expose] def boundaryParity {k : ℕ} (b : Fin (2 * k)) : Bool :=
  decide (b.val % 2 = 1)

/-- Half-edges of a tangle or planar wiring diagram with `2 * k` outer boundary points and `n`
4-valent crossings: `inl b` is outer boundary point `b`, and `inr (i, s)` is slot `s`
(counterclockwise) at crossing `i`. -/
abbrev HalfEdge (k n : ℕ) : Type :=
  Fin (2 * k) ⊕ (Fin n × Fin 4)

/-- Cyclic non-crossing condition for a matching `m` on `Fin (2 * k)`: no four boundary points
`a < b < c < d` are matched crosswise `m a = c` and `m b = d`. -/
def IsNonCrossing {k : ℕ} (m : Perm (Fin (2 * k))) : Prop :=
  ∀ a b c d : Fin (2 * k), a < b → b < c → c < d → ¬ (m a = c ∧ m b = d)

theorem isNonCrossing_iff {k : ℕ} (m : Perm (Fin (2 * k))) :
    IsNonCrossing m ↔
      ∀ a b c d : Fin (2 * k), a < b → b < c → c < d → ¬ (m a = c ∧ m b = d) :=
  Iff.rfl

/-! ### General Ribbon-Graph Planarity and Shared Permutation Helpers -/

theorem perm_apply_inv {α : Type*} (σ : Perm α) (x : α) : σ (σ⁻¹ x) = x := by
  rw [← Perm.mul_apply, mul_inv_cancel]; rfl

theorem perm_inv_apply {α : Type*} (σ : Perm α) (x : α) : σ⁻¹ (σ x) = x := by
  rw [← Perm.mul_apply, inv_mul_cancel]; rfl

/-- A ribbon graph `(σ₀, σ₁)` on a finite dart set `α` is **planar** (every connected component
embeds in a sphere) when it attains Euler's bound
`orbitCount σ₀ + orbitCount σ₁ + orbitCount (σ₁ * σ₀) = |α| + 2 * c`, where `c` is the number of
monodromy orbits of `⟨σ₀, σ₁⟩`. -/
def IsPlanarPair {α : Type*} (σ₀ σ₁ : Perm α) : Prop :=
  orbitCount σ₀ + orbitCount σ₁ + orbitCount (σ₁ * σ₀) =
    Nat.card α + 2 * Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure {σ₀, σ₁}) α)

theorem isPlanarPair_iff {α : Type*} (σ₀ σ₁ : Perm α) :
    IsPlanarPair σ₀ σ₁ ↔
      orbitCount σ₀ + orbitCount σ₁ + orbitCount (σ₁ * σ₀) =
        Nat.card α + 2 * Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure {σ₀, σ₁}) α) :=
  Iff.rfl

/-- Transporting a permutation along an equivalence `e : α ≃ β` preserves `orbitCount`. -/
theorem orbitCount_permCongr {α β : Type*} (e : α ≃ β) (σ : Perm α) :
    orbitCount (e.permCongr σ) = orbitCount σ := by
  have hzpow : ∀ (k : ℤ) (x : α), ((e.permCongr σ) ^ k) (e x) = e ((σ ^ k) x) := by
    intro k x
    have h := congrFun (congrArg DFunLike.coe (map_zpow (Equiv.permCongrHom e) σ k)) (e x)
    -- unfold Equiv.permCongrHom coercion to Equiv.permCongr
    change (e.permCongr (σ ^ k)) (e x) = ((e.permCongr σ) ^ k) (e x) at h
    rw [← h, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  have hsc : ∀ x y : α, (e.permCongr σ).SameCycle (e x) (e y) ↔ σ.SameCycle x y := by
    intro x y
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, e.injective ((hzpow k x).symm.trans hk)⟩
    · rintro ⟨k, rfl⟩; exact ⟨k, hzpow k x⟩
  rw [orbitCount_def, orbitCount_def]
  refine Nat.card_congr
    { toFun := Quotient.map e.symm (fun x y h =>
        (hsc (e.symm x) (e.symm y)).mp (by rw [e.apply_symm_apply, e.apply_symm_apply]; exact h))
      invFun := Quotient.map e (fun x y h => (hsc x y).mpr h)
      left_inv := fun q => by
        induction q using Quotient.inductionOn with
        | _ x => exact congrArg (Quotient.mk _) (e.apply_symm_apply x)
      right_inv := fun q => by
        induction q using Quotient.inductionOn with
        | _ x => exact congrArg (Quotient.mk _) (e.symm_apply_apply x) }

/-- Conjugating both permutations by an equivalence `e : α ≃ β` preserves `IsPlanarPair`. -/
theorem isPlanarPair_permCongr {α β : Type*} (e : α ≃ β) {σ₀ σ₁ : Perm α} :
    IsPlanarPair (e.permCongr σ₀) (e.permCongr σ₁) ↔ IsPlanarPair σ₀ σ₁ := by
  have hcard : Nat.card β = Nat.card α := Nat.card_congr e.symm
  have h0 : orbitCount (e.permCongr σ₀) = orbitCount σ₀ := orbitCount_permCongr e σ₀
  have h1 : orbitCount (e.permCongr σ₁) = orbitCount σ₁ := orbitCount_permCongr e σ₁
  have h01 : orbitCount (e.permCongr σ₁ * e.permCongr σ₀) = orbitCount (σ₁ * σ₀) := by
    rw [← Equiv.permCongr_mul]
    exact orbitCount_permCongr e (σ₁ * σ₀)
  have hmon :
      Nat.card (MulAction.orbitRel.Quotient
          (Subgroup.closure {e.permCongr σ₀, e.permCongr σ₁}) β) =
        Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure {σ₀, σ₁}) α) := by
    let φ : Perm α ≃* Perm β := Equiv.permCongrHom e
    have hmap : Subgroup.map φ.toMonoidHom (Subgroup.closure {σ₀, σ₁}) =
        Subgroup.closure {e.permCongr σ₀, e.permCongr σ₁} := by
      rw [MonoidHom.map_closure]
      congr 1; ext g; simp [φ]
    refine Nat.card_congr
      { toFun := Quotient.map e.symm (by
          intro x y hxy
          rcases hxy with ⟨⟨g, hg⟩, rfl⟩
          rw [← hmap] at hg
          rcases hg with ⟨g', hg', rfl⟩
          refine ⟨⟨g', hg'⟩, ?_⟩
          -- unfold permutation action on α
          change g' (e.symm y) = e.symm ((φ g') y)
          simp [φ, Equiv.permCongr_apply])
        invFun := Quotient.map e (by
          intro x y hxy
          rcases hxy with ⟨⟨g', hg'⟩, rfl⟩
          refine ⟨⟨e.permCongr g', hmap ▸ ⟨g', hg', rfl⟩⟩, ?_⟩
          -- unfold permutation action on β
          change (e.permCongr g') (e y) = e (g' y)
          simp [Equiv.permCongr_apply])
        left_inv := fun q => by
          induction q using Quotient.inductionOn with
          | _ x => exact congrArg (Quotient.mk _) (e.apply_symm_apply x)
        right_inv := fun q => by
          induction q using Quotient.inductionOn with
          | _ x => exact congrArg (Quotient.mk _) (e.symm_apply_apply x) }
  unfold IsPlanarPair
  rw [h0, h1, h01, hcard, hmon]

/-- Every fixed-point-free involution on a finite type `α` has `2 * orbitCount σ = Nat.card α`. -/
theorem two_mul_orbitCount_of_fpf_inv {α : Type*} [Finite α] {σ : Perm α}
    (hinv : ∀ x, σ (σ x) = x) (hne : ∀ x, σ x ≠ x) :
    2 * orbitCount σ = Nat.card α := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hsq : σ ^ (2 : ℤ) = 1 := by
    ext z; change σ (σ z) = z; exact hinv z
  have hsame : ∀ x y : α, σ.SameCycle x y ↔ y = x ∨ y = σ x := by
    intro x y
    constructor
    · rintro ⟨k, rfl⟩
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · left
        have hz : σ ^ (m + m) = 1 := by
          rw [show m + m = 2 * m by omega, zpow_mul, hsq, one_zpow]
        simp [hz]
      · right
        have hz : σ ^ (2 * m + 1) = σ := by
          rw [zpow_add, zpow_mul, hsq, one_zpow, one_mul, zpow_one]
        simp [hz]
    · rintro (rfl | rfl)
      · exact SameCycle.refl σ y
      · exact ⟨1, by simp⟩
  have hfib : ∀ q : Quotient (SameCycle.setoid σ),
      (Finset.univ.filter (fun z : α => Quotient.mk (SameCycle.setoid σ) z = q)).card = 2 := by
    intro q
    induction q using Quotient.inductionOn with
    | _ x =>
      have hset : Finset.univ.filter (fun y : α => Quotient.mk (SameCycle.setoid σ) y =
          Quotient.mk (SameCycle.setoid σ) x) = {x, σ x} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rw [Quotient.eq]
        exact ⟨fun h => (hsame x y).mp h.symm, fun h => ((hsame x y).mpr h).symm⟩
      rw [hset, Finset.card_pair (hne x).symm]
  rw [orbitCount_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hsum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset α))
    (t := (Finset.univ : Finset (Quotient (SameCycle.setoid σ))))
    (f := Quotient.mk (SameCycle.setoid σ)) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ] at hsum
  rw [hsum]
  simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- Pigeonhole lemma: if `2 * orbitCount φ > Nat.card α`, then `φ` has a fixed point. -/
theorem exists_fixed_of_lt_two_mul_orbitCount {α : Type*} [Finite α] {φ : Perm α}
    (hlt : Nat.card α < 2 * orbitCount φ) : ∃ a : α, φ a = a := by
  classical
  have : Fintype α := Fintype.ofFinite α
  by_contra hno
  push Not at hno
  have hge : ∀ q : Quotient (SameCycle.setoid φ),
      2 ≤ (Finset.univ.filter (fun z : α => Quotient.mk (SameCycle.setoid φ) z = q)).card := by
    intro q
    induction q using Quotient.inductionOn with
    | _ x =>
      have hsub : ({x, φ x} : Finset α) ⊆
          Finset.univ.filter (fun y => Quotient.mk (SameCycle.setoid φ) y =
            Quotient.mk (SameCycle.setoid φ) x) := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hy with rfl | rfl
        · rfl
        · exact Quotient.sound (SameCycle.symm ⟨1, by simp⟩)
      calc 2 = ({x, φ x} : Finset α).card := (Finset.card_pair (hno x).symm).symm
        _ ≤ _ := Finset.card_le_card hsub
  have hsum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset α))
    (t := (Finset.univ : Finset (Quotient (SameCycle.setoid φ))))
    (f := Quotient.mk (SameCycle.setoid φ)) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ] at hsum
  have hle : 2 * orbitCount φ ≤ Nat.card α := by
    rw [orbitCount_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hsum]
    calc 2 * Fintype.card (Quotient (SameCycle.setoid φ))
        = ∑ _q : Quotient (SameCycle.setoid φ), 2 := by
          simp [Finset.sum_const, mul_comm]
      _ ≤ ∑ q : Quotient (SameCycle.setoid φ),
            (Finset.univ.filter (fun z : α => Quotient.mk (SameCycle.setoid φ) z = q)).card :=
          Finset.sum_le_sum fun q _ => hge q
  omega

/-- Restrict a permutation `σ : Perm α` that fixes `a` and `b` to `{x : α // x ≠ a ∧ x ≠ b}`. -/
def restrictTwoFixed {α : Type*} {a b : α} (σ : Perm α)
    (ha : σ a = a) (hb : σ b = b) : Perm {x : α // x ≠ a ∧ x ≠ b} where
  toFun x := ⟨σ x.val, fun h => x.property.left (σ.injective (h.trans ha.symm)),
    fun h => x.property.right (σ.injective (h.trans hb.symm))⟩
  invFun x := ⟨σ⁻¹ x.val, fun h => x.property.left (by
      have := congrArg σ h; rw [perm_apply_inv, ha] at this; exact this),
    fun h => x.property.right (by
      have := congrArg σ h; rw [perm_apply_inv, hb] at this; exact this)⟩
  left_inv x := Subtype.ext (perm_inv_apply σ x.val)
  right_inv x := Subtype.ext (perm_apply_inv σ x.val)

@[simp]
theorem restrictTwoFixed_apply_val {α : Type*} {a b : α} (σ : Perm α)
    (ha : σ a = a) (hb : σ b = b) (x : {x : α // x ≠ a ∧ x ≠ b}) :
    (restrictTwoFixed σ ha hb x).val = σ x.val := by rfl

@[simp]
theorem restrictTwoFixed_mul {α : Type*} {a b : α} (σ τ : Perm α)
    (hσa : σ a = a) (hσb : σ b = b) (hτa : τ a = a) (hτb : τ b = b) :
    restrictTwoFixed σ hσa hσb * restrictTwoFixed τ hτa hτb =
      restrictTwoFixed (σ * τ) (by simp [hτa, hσa]) (by simp [hτb, hσb]) := by
  ext x; rfl

theorem restrictTwoFixed_zpow_val {α : Type*} {a b : α} (σ : Perm α)
    (ha : σ a = a) (hb : σ b = b) (m : ℤ) (x : {x : α // x ≠ a ∧ x ≠ b}) :
    ((restrictTwoFixed σ ha hb ^ m) x).val = (σ ^ m) x.val := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply,
      zpow_add, zpow_one, Perm.mul_apply]
    exact congrArg σ ih
  | pred m ih =>
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply,
      zpow_add, zpow_neg_one, Perm.mul_apply]
    exact congrArg (σ⁻¹ : Perm α) ih

theorem restrictTwoFixed_sameCycle_iff {α : Type*} {a b : α} (σ : Perm α)
    (ha : σ a = a) (hb : σ b = b) (x y : {x : α // x ≠ a ∧ x ≠ b}) :
    (restrictTwoFixed σ ha hb).SameCycle x y ↔ σ.SameCycle x.val y.val := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, (restrictTwoFixed_zpow_val σ ha hb k x).symm⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, Subtype.ext ((restrictTwoFixed_zpow_val σ ha hb k x).trans hk)⟩

theorem orbitCount_restrictTwoFixed {α : Type*} [Finite α] {a b : α} (hab : a ≠ b)
    (σ : Perm α) (ha : σ a = a) (hb : σ b = b) :
    orbitCount (restrictTwoFixed σ ha hb) + 2 = orbitCount σ := by
  classical
  let σ' := restrictTwoFixed σ ha hb
  have hsc := restrictTwoFixed_sameCycle_iff σ ha hb
  have hfixed_sc : ∀ p : α, σ p = p → ∀ z : α, σ.SameCycle p z → z = p := by
    intro p hp z ⟨k, hk⟩
    have hadd : ∀ (k : ℤ), σ ^ (k + 1) = σ * σ ^ k := fun k => by
      rw [add_comm, zpow_add, zpow_one]
    have hsub : ∀ (k : ℤ), σ ^ (k - 1) = σ⁻¹ * σ ^ k := fun k => by
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one]
    have hpk : ∀ k : ℤ, (σ ^ k) p = p := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [hadd (k : ℤ), Perm.mul_apply, ih, hp]
      | pred k ih =>
        rw [hsub (-(k : ℤ)), Perm.mul_apply, ih]
        exact σ.injective (by rw [perm_apply_inv, hp])
    exact hk.symm.trans (hpk k)
  let e : Quotient (SameCycle.setoid σ') ⊕ Bool ≃ Quotient (SameCycle.setoid σ) :=
    { toFun := fun
        | .inl q => Quotient.liftOn q (fun x => Quotient.mk _ x.val)
            (fun _ _ h => Quotient.sound ((hsc _ _).mp h))
        | .inr false => Quotient.mk _ a
        | .inr true => Quotient.mk _ b
      invFun := Quotient.lift (fun z =>
          if hza : z = a then .inr false
          else if hzb : z = b then .inr true
          else .inl (Quotient.mk _ ⟨z, hza, hzb⟩))
        (by
          intro x y hxy
          by_cases hxa : x = a
          · subst x; have hy := hfixed_sc a ha y hxy; subst y; simp
          · by_cases hxb : x = b
            · subst x; have hy := hfixed_sc b hb y hxy; subst y; simp [hab.symm]
            · have hya : y ≠ a := fun h => hxa (hfixed_sc a ha x (h ▸ hxy.symm))
              have hyb : y ≠ b := fun h => hxb (hfixed_sc b hb x (h ▸ hxy.symm))
              simp only [dite_eq_right hxa, dite_eq_right hxb, dite_eq_right hya, dite_eq_right hyb]
              exact congrArg Sum.inl (Quotient.sound ((hsc _ _).mpr hxy)))
      left_inv := fun s => by
        rcases s with q | c
        · induction q using Quotient.inductionOn with
          | _ x =>
            -- unfold Quotient.liftOn and Quotient.lift on representative x
            change (if hza : x.val = a then _ else if hzb : x.val = b then _ else _) = _
            rw [dite_eq_right x.property.left, dite_eq_right x.property.right]
        · cases c <;> simp [hab.symm]
      right_inv := fun q => by
        induction q using Quotient.inductionOn with
        | _ z =>
          by_cases hza : z = a
          · subst z; simp
          · by_cases hzb : z = b
            · subst z; simp [hab.symm]
            · simp [hza, hzb] }
  rw [orbitCount_def, orbitCount_def, ← Nat.card_congr e, Nat.card_sum,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]

theorem card_subtype_ne_two {α : Type*} [Finite α] {a b : α} (hab : a ≠ b) :
    Nat.card {x : α // x ≠ a ∧ x ≠ b} + 2 = Nat.card α := by
  classical
  let e : {x : α // x ≠ a ∧ x ≠ b} ⊕ Bool ≃ α :=
    { toFun := fun
        | .inl x => x.val
        | .inr false => a
        | .inr true => b
      invFun := fun z =>
        if hza : z = a then .inr false
        else if hzb : z = b then .inr true
        else .inl ⟨z, hza, hzb⟩
      left_inv := fun s => by
        rcases s with x | c
        · simp [x.property.left, x.property.right]
        · cases c <;> simp [hab.symm]
      right_inv := fun z => by
        by_cases hza : z = a
        · subst z; simp
        · by_cases hzb : z = b
          · subst z; simp [hab.symm]
          · simp [hza, hzb] }
  rw [← Nat.card_congr e, Nat.card_sum, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool]

/-- Removing a 2-cycle `{a, b}` (`a ≠ b`, `σ a = b`, `σ b = a`) via `σ * swap a b` increases
`orbitCount` by 1. -/
theorem orbitCount_mul_swap_twoCycle {α : Type*} [Finite α] [DecidableEq α]
    {σ : Perm α} {a b : α} (hab : a ≠ b) (ha : σ a = b) (hb : σ b = a) :
    orbitCount (σ * Equiv.swap a b) = orbitCount σ + 1 := by
  have h1 : σ.SameCycle a b := ⟨1, by simp [ha]⟩
  have h2 := orbitCount_swap_mul_of_sameCycle hab h1
  have hcomm : σ * Equiv.swap a b = Equiv.swap a b * σ := by
    ext z
    by_cases hza : z = a
    · subst z; simp [ha, hb]
    · by_cases hzb : z = b
      · subst z; simp [ha, hb]
      · have h1 : σ z ≠ a := fun h => hzb (σ.injective (h.trans hb.symm))
        have h2 : σ z ≠ b := fun h => hza (σ.injective (h.trans ha.symm))
        simp [Equiv.swap_apply_of_ne_of_ne hza hzb, Equiv.swap_apply_of_ne_of_ne h1 h2]
  rw [hcomm]; exact h2

/-- When every `ρ₁`-edge stays inside a `ρ₀`-cycle, the monodromy orbits of `⟨ρ₀, ρ₁⟩` coincide
with the cycles of `ρ₀`. -/
theorem card_monodromy_eq_orbitCount_of_sameCycle {β : Type*} (ρ₀ ρ₁ : Perm β)
    (hsc : ∀ x, ρ₀.SameCycle x (ρ₁ x)) :
    Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure {ρ₀, ρ₁}) β) = orbitCount ρ₀ := by
  rw [orbitCount_def]
  let K := Subgroup.closure ({ρ₀, ρ₁} : Set (Perm β))
  have hiff : ∀ x y : β, (MulAction.orbitRel K β).r x y ↔ ρ₀.SameCycle x y := by
    intro x y
    constructor
    · rintro ⟨⟨g, hg⟩, rfl⟩
      refine Subgroup.closure_induction
        (p := fun g _ => ∀ z, ρ₀.SameCycle (g z) z) ?_ ?_ ?_ ?_ hg y
      · intro s hs z
        rcases hs with h | h
        · rw [h]; exact SameCycle.symm ⟨1, by simp⟩
        · rw [h]; exact (hsc z).symm
      · intro z; exact SameCycle.refl ρ₀ z
      · intro g₁ g₂ _ _ ih₁ ih₂ z; exact (ih₁ (g₂ z)).trans (ih₂ z)
      · intro g _ ih z
        have h := ih (g⁻¹ z)
        rw [perm_apply_inv] at h
        exact h.symm
    · rintro ⟨k, rfl⟩
      exact ⟨⟨ρ₀ ^ (-k), zpow_mem (Subgroup.subset_closure (by simp)) (-k)⟩, by
        -- unfold permutation group action on β
        change (ρ₀ ^ (-k)) ((ρ₀ ^ k) x) = x
        rw [← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl⟩
  refine Nat.card_congr
    { toFun := Quotient.map id (fun _ _ h => (hiff _ _).mp h)
      invFun := Quotient.map id (fun _ _ h => (hiff _ _).mpr h)
      left_inv := fun q => by induction q using Quotient.inductionOn with | _ x => rfl
      right_inv := fun q => by induction q using Quotient.inductionOn with | _ x => rfl }

/-- Any `y` in the `σ`-cycle of `x` on a finite type is reached in `< minimalPeriod σ x` steps. -/
theorem exists_lt_minimalPeriod_iterate_eq {α : Type*} [Finite α]
    {σ : Perm α} {x y : α} (h : σ.SameCycle x y) :
    ∃ m : ℕ, m < Function.minimalPeriod σ x ∧ (σ^[m]) x = y := by
  rcases h with ⟨k, rfl⟩
  have hper : x ∈ Function.periodicPts σ := σ.injective.mem_periodicPts x
  have hpos : 0 < Function.minimalPeriod σ x := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hposZ : (0 : ℤ) < (Function.minimalPeriod σ x : ℤ) := Int.natCast_pos.mpr hpos
  set p : ℕ := Function.minimalPeriod σ x
  let r : ℕ := (k % (p : ℤ)).toNat
  have hr_lt : r < p := by
    have hlt := Int.emod_lt_of_pos k hposZ
    have hnn := Int.emod_nonneg k (ne_of_gt hposZ)
    have hcast : (r : ℤ) = k % (p : ℤ) := Int.toNat_of_nonneg hnn
    omega
  refine ⟨r, hr_lt, ?_⟩
  have hdiv : (σ ^ (p : ℤ)) x = x := by
    rw [zpow_natCast, Perm.coe_pow]
    exact Function.iterate_minimalPeriod
  have hq : ∀ q : ℤ, (σ ^ ((p : ℤ) * q)) x = x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [mul_add, mul_one, zpow_add, Perm.mul_apply, hdiv, ih]
    | pred q ih =>
      rw [mul_sub, mul_one, sub_eq_add_neg, zpow_add, Perm.mul_apply]
      have hinv : (σ ^ (-(p : ℤ))) x = x := by
        rw [zpow_neg]
        exact (σ ^ (p : ℤ)).injective (by rw [perm_apply_inv, hdiv])
      rw [hinv, ih]
  have hmod : (r : ℤ) = k % (p : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg k (ne_of_gt hposZ))
  have heq : k = (p : ℤ) * (k / (p : ℤ)) + (r : ℤ) := by
    rw [hmod]
    exact (Int.mul_ediv_add_emod k (p : ℤ)).symm
  conv_rhs => rw [heq, zpow_add, Perm.mul_apply]
  have hcomm : (σ ^ ((p : ℤ) * (k / (p : ℤ)))) ((σ ^ (r : ℤ)) x) = (σ ^ (r : ℤ)) x := by
    rw [← Perm.mul_apply, ← zpow_add, add_comm, zpow_add, Perm.mul_apply, hq]
  rw [hcomm, zpow_natCast, Perm.coe_pow]

theorem card_sameCycle_eq_minimalPeriod {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) (x : α) :
    Fintype.card {y : α // σ.SameCycle x y} = Function.minimalPeriod σ x := by
  classical
  let e : Fin (Function.minimalPeriod σ x) ≃ {y : α // σ.SameCycle x y} :=
    { toFun := fun i => ⟨(σ^[i.val]) x, ⟨(i.val : ℤ), by rw [zpow_natCast, Perm.coe_pow]⟩⟩
      invFun := fun y =>
        ⟨Nat.find (exists_lt_minimalPeriod_iterate_eq y.property),
          (Nat.find_spec (exists_lt_minimalPeriod_iterate_eq y.property)).left⟩
      left_inv := fun i => by
        apply Fin.ext
        have hspec := Nat.find_spec (exists_lt_minimalPeriod_iterate_eq
          (show σ.SameCycle x ((σ^[i.val]) x) from
            ⟨(i.val : ℤ), by rw [zpow_natCast, Perm.coe_pow]⟩))
        exact Function.iterate_injOn_Iio_minimalPeriod
          (Set.mem_Iio.mpr hspec.left) (Set.mem_Iio.mpr i.isLt) hspec.right
      right_inv := fun y =>
        Subtype.ext (Nat.find_spec (exists_lt_minimalPeriod_iterate_eq y.property)).right }
  exact (Fintype.card_congr e).symm.trans (Fintype.card_fin _)

theorem minimalPeriod_permCongr {α β : Type*} [Finite α] (e : α ≃ β) (σ : Perm α) (x : β) :
    Function.minimalPeriod (e.permCongr σ) x = Function.minimalPeriod σ (e.symm x) := by
  have hiter : ∀ k : ℕ, ((e.permCongr σ)^[k]) x = e ((σ^[k]) (e.symm x)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        Equiv.permCongr_apply, Equiv.symm_apply_apply]
  have hiff : ∀ k : ℕ, Function.IsPeriodicPt (e.permCongr σ) k x ↔
      Function.IsPeriodicPt σ k (e.symm x) := fun k => by
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, hiter]
    exact ⟨fun h => by simpa using congrArg e.symm h, fun h => by rw [h, e.apply_symm_apply]⟩
  have : Finite β := Finite.of_equiv α e
  have hpos1 : 0 < Function.minimalPeriod (e.permCongr σ) x :=
    Function.minimalPeriod_pos_of_mem_periodicPts
      ((e.permCongr σ).injective.mem_periodicPts x)
  have hpos2 : 0 < Function.minimalPeriod σ (e.symm x) :=
    Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts (e.symm x))
  apply Nat.le_antisymm
  · exact Nat.le_of_dvd hpos2
      (((hiff _).mpr (Function.isPeriodicPt_minimalPeriod σ (e.symm x))).minimalPeriod_dvd)
  · exact Nat.le_of_dvd hpos1
      (((hiff _).mp (Function.isPeriodicPt_minimalPeriod (e.permCongr σ) x)).minimalPeriod_dvd)

/-! ### Diagram Rotation, `IsPlanarWiring`, and `TauCeti.PDCode.IsPlanar` Bridge -/

/-- Vertex rotation permutation of a `2 * k`-boundary, `n`-crossing diagram:
rotates the outer boundary by `(finRotate (2 * k))⁻¹` and each crossing counterclockwise by
`finRotate 4`. -/
def diagramRotation (k n : ℕ) : Perm (HalfEdge k n) :=
  Perm.sumCongr (finRotate (2 * k))⁻¹
    (Equiv.prodCongr (Equiv.refl (Fin n)) (finRotate 4))

@[simp]
theorem diagramRotation_inl (k n : ℕ) (b : Fin (2 * k)) :
    diagramRotation k n (.inl b) = .inl ((finRotate (2 * k))⁻¹ b) := by rfl

@[simp]
theorem diagramRotation_inr (k n : ℕ) (i : Fin n) (s : Fin 4) :
    diagramRotation k n (.inr (i, s)) = .inr (i, finRotate 4 s) := by rfl

/-- Spherical (genus-0) planarity of a fixed-point-free wiring involution `wiring` on
`HalfEdge k n`. For `k = 0`, this agrees with `TauCeti.PDCode.IsPlanar`. -/
def IsPlanarWiring {k n : ℕ} (wiring : Perm (HalfEdge k n)) : Prop :=
  IsPlanarPair (diagramRotation k n) wiring

theorem isPlanarWiring_iff {k n : ℕ} (wiring : Perm (HalfEdge k n)) :
    IsPlanarWiring wiring ↔ IsPlanarPair (diagramRotation k n) wiring :=
  Iff.rfl

/-- Helper formula for iterating `finRotate m`. -/
theorem finRotate_iterate_apply {m : ℕ} (hm : 0 < m) (t : ℕ) (x : Fin m) :
    ((finRotate m)^[t]) x = ⟨(x.val + t) % m, Nat.mod_lt _ hm⟩ := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt x.isLt]
  | succ t iht =>
    rw [Function.iterate_succ_apply', iht]
    apply Fin.ext
    simp only [finRotate_apply, Fin.val_add, Fin.val_one']
    rw [Nat.mod_add_mod]
    have h1 : 1 % m = if m = 1 then 0 else 1 := by
      by_cases hm1 : m = 1
      · subst hm1; simp
      · rw [ite_eq_right hm1, Nat.mod_eq_of_lt (by omega)]
    by_cases hm1 : m = 1
    · subst hm1; simp
    · rw [h1, ite_eq_right hm1, Nat.add_assoc]

/-- Every cycle of `diagramRotation k n` has even length (`2 * k` on the outer boundary,
`4` at each crossing). -/
theorem even_minimalPeriod_diagramRotation (k n : ℕ) (h : HalfEdge k n) :
    Even (Function.minimalPeriod (diagramRotation k n) h) := by
  rcases h with b | ⟨i, s⟩
  · have hpos : 0 < 2 * k := Nat.pos_of_ne_zero (fun h0 => by have := b.isLt; omega)
    let rotInv : Perm (Fin (2 * k)) := (finRotate (2 * k))⁻¹
    have hiter : ∀ m : ℕ, ((diagramRotation k n)^[m]) (.inl b) =
        .inl ((rotInv^[m]) b) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; rfl
    have hfull : (rotInv^[2 * k]) b = b := by
      have hfr : (finRotate (2 * k)) ^ (2 * k) = 1 := by
        ext z
        rw [Perm.coe_pow, finRotate_iterate_apply hpos]
        simp [Nat.mod_eq_of_lt z.isLt]
      rw [← Perm.coe_pow]; simp [rotInv, inv_pow, hfr]
    have hper : Function.minimalPeriod (diagramRotation k n) (.inl b) = 2 * k := by
      have hpt : Function.IsPeriodicPt (diagramRotation k n) (2 * k) (.inl b) := by
        simp [Function.IsPeriodicPt, Function.IsFixedPt, hiter, hfull]
      have hle : Function.minimalPeriod (diagramRotation k n) (.inl b) ≤ 2 * k :=
        Nat.le_of_dvd hpos hpt.minimalPeriod_dvd
      have hmin_pos : 0 < Function.minimalPeriod (diagramRotation k n) (.inl b) :=
        Function.minimalPeriod_pos_of_mem_periodicPts ⟨2 * k, hpos, hpt⟩
      by_contra hne
      have hlt : Function.minimalPeriod (diagramRotation k n) (.inl b) < 2 * k := by omega
      have hper' : Function.IsPeriodicPt (diagramRotation k n)
          (Function.minimalPeriod (diagramRotation k n) (.inl b)) (.inl b) :=
        Function.isPeriodicPt_minimalPeriod _ _
      simp only [Function.IsPeriodicPt, Function.IsFixedPt, hiter, Sum.inl.injEq] at hper'
      have heq' : ((finRotate (2 * k))^[Function.minimalPeriod (diagramRotation k n) (.inl b)]) b =
          b := by
        have h1 : ((finRotate (2 * k))^[Function.minimalPeriod (diagramRotation k n) (.inl b)])
            ((rotInv^[Function.minimalPeriod (diagramRotation k n) (.inl b)]) b) = b := by
          rw [← Perm.coe_pow, ← Perm.coe_pow, ← Perm.mul_apply]
          simp [rotInv, inv_pow]
        rwa [hper'] at h1
      rw [finRotate_iterate_apply hpos] at heq'
      have hval := congrArg Fin.val heq'
      dsimp only at hval
      set q := Function.minimalPeriod (diagramRotation k n) (.inl b)
      have hdm : (2 * k) * ((b.val + q) / (2 * k)) + (b.val + q) % (2 * k) = b.val + q :=
        Nat.div_add_mod (b.val + q) (2 * k)
      have hlt_q : q < 2 * k := hlt
      have hb_lt : b.val < 2 * k := b.isLt
      have hdiv_le : (b.val + q) / (2 * k) ≤ 1 := by
        have : b.val + q < 2 * k * 2 := by omega
        exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul this)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdiv_le with h0 | h1
      · rw [h0] at hdm; omega
      · rw [h1] at hdm; omega
    rw [hper]; exact ⟨k, by omega⟩
  · have hiter : ∀ m : ℕ, ((diagramRotation k n)^[m]) (.inr (i, s)) =
        .inr (i, ((finRotate 4)^[m]) s) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; rfl
    have hper : Function.minimalPeriod (diagramRotation k n) (.inr (i, s)) = 4 := by
      have hfull : ((finRotate 4)^[4]) s = s := by fin_cases s <;> decide
      have hpt : Function.IsPeriodicPt (diagramRotation k n) 4 (.inr (i, s)) := by
        simp [Function.IsPeriodicPt, Function.IsFixedPt, hiter, hfull]
      have hle : Function.minimalPeriod (diagramRotation k n) (.inr (i, s)) ≤ 4 :=
        Nat.le_of_dvd (by omega) hpt.minimalPeriod_dvd
      have hmin_pos : 0 < Function.minimalPeriod (diagramRotation k n) (.inr (i, s)) :=
        Function.minimalPeriod_pos_of_mem_periodicPts ⟨4, by omega, hpt⟩
      by_contra hne
      have hlt : Function.minimalPeriod (diagramRotation k n) (.inr (i, s)) < 4 := by omega
      have hper' : Function.IsPeriodicPt (diagramRotation k n)
          (Function.minimalPeriod (diagramRotation k n) (.inr (i, s))) (.inr (i, s)) :=
        Function.isPeriodicPt_minimalPeriod _ _
      simp only [Function.IsPeriodicPt, Function.IsFixedPt, hiter, Sum.inr.injEq,
        Prod.mk.injEq] at hper'
      match hm : Function.minimalPeriod (diagramRotation k n) (.inr (i, s)),
          hmin_pos, hlt, hper'.right with
      | 1, _, _, h => fin_cases s <;> simp_all [finRotate_apply]
      | 2, _, _, h => fin_cases s <;> simp_all [finRotate_apply]
      | 3, _, _, h => fin_cases s <;> simp_all [finRotate_apply]
    rw [hper]; exact ⟨2, by omega⟩

/-- Canonical equivalence between the `4 * n` half-edges of a `TauCeti.PDCode n` and
`HalfEdge 0 n`. -/
def pdCodeHalfEdgeEquiv {n : ℕ} (D : TauCeti.PDCode n) : Fin (4 * n) ≃ HalfEdge 0 n :=
  (D.halfEdge.symm.trans (TauCeti.PDCode.crossingSlotEquiv n).symm).trans
    (Equiv.emptySum (Fin 0) (Fin n × Fin 4)).symm

theorem pdCodeHalfEdgeEquiv_crossing {n : ℕ} (D : TauCeti.PDCode n) (i : Fin n) (s : Fin 4) :
    pdCodeHalfEdgeEquiv D (D.crossing i s) = .inr (i, s) := by
  rw [TauCeti.PDCode.crossing_apply]
  simp [pdCodeHalfEdgeEquiv]

@[simp]
theorem pdCodeHalfEdgeEquiv_symm_inr {n : ℕ} (D : TauCeti.PDCode n) (i : Fin n) (s : Fin 4) :
    (pdCodeHalfEdgeEquiv D).symm (.inr (i, s)) = D.crossing i s := by
  rw [TauCeti.PDCode.crossing_apply]
  simp [pdCodeHalfEdgeEquiv]

/-- Transporting `D.crossingRotation` along `pdCodeHalfEdgeEquiv D` recovers
`diagramRotation 0 n`. -/
theorem permCongr_crossingRotation {n : ℕ} (D : TauCeti.PDCode n) :
    (pdCodeHalfEdgeEquiv D).permCongr D.crossingRotation = diagramRotation 0 n := by
  ext h
  rcases h with b | ⟨i, s⟩
  · exact Fin.elim0 b
  · simp only [Equiv.permCongr_apply, pdCodeHalfEdgeEquiv_symm_inr, diagramRotation_inr]
    have hrot : D.crossingRotation (D.crossing i s) = D.crossing i (finRotate 4 s) := by
      rw [TauCeti.PDCode.crossing_apply, D.crossingRotation_crossing i s]
      have hfin : s + 1 = finRotate 4 s := by fin_cases s <;> decide
      rw [hfin]
    rw [hrot, pdCodeHalfEdgeEquiv_crossing]

/-- `TauCeti.PDCode.IsPlanar` is equivalent to `IsPlanarWiring` of the transported arc matching
`(pdCodeHalfEdgeEquiv D).permCongr D.edgePair.val`. -/
theorem isPlanarWiring_pdCode_iff {n : ℕ} (D : TauCeti.PDCode n) :
    IsPlanarWiring ((pdCodeHalfEdgeEquiv D).permCongr D.edgePair.val) ↔ D.IsPlanar := by
  unfold IsPlanarWiring
  rw [← permCongr_crossingRotation D, isPlanarPair_permCongr (pdCodeHalfEdgeEquiv D)]
  rw [TauCeti.PDCode.isPlanar_iff_faceCount_eq]
  unfold IsPlanarPair
  rw [D.orbitCount_crossingRotation, D.orbitCount_edgePair, Nat.card_fin]
  have hface : orbitCount (D.edgePair.val * D.crossingRotation) = D.faceCount := by
    rw [D.faceCount_def, D.facePerm_def]
  have hgp : D.toPermutationTriple.monodromyGroup =
      Subgroup.closure {D.crossingRotation, D.edgePair.val} := by
    rw [← D.toPermutationTriple.closure_pair_eq_monodromyGroup,
      D.toPermutationTriple_σ0, D.toPermutationTriple_σ1]
  have hmon : Nat.card (MulAction.orbitRel.Quotient
      (Subgroup.closure {D.crossingRotation, D.edgePair.val}) (Fin (4 * n))) =
      Nat.card D.toPermutationTriple.MonodromyOrbit := by
    rw [← hgp]
  rw [hface, hmon]
  omega

end Papers.arxiv_math_0606542
