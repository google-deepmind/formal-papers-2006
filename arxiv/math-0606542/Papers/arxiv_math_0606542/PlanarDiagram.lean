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

public import Papers.arxiv_math_0606542.Cobordism
public import Papers.arxiv_math_0606542.Tangle

import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Planar Arc Diagrams and Horizontal Gluing of Smoothings

This module defines planar arc diagrams (`PlanarDiagram k n`), the forgetful map from
`TangleDiagram k n`, horizontal gluing of smoothings (`PlanarDiagram.applySmoothing`), and the
orbit partition / global colouring characterization (`PlanarDiagram.fullColor`).
-/

public section

namespace Papers.arxiv_math_0606542

open CategoryTheory CategoryTheory.Idempotents Equiv Equiv.Perm TauCeti

/-- A planar arc diagram with `2 * k` outer boundary points, `n` 4-valent input disks,
`closedCircles` closed loops, and genuine spherical ribbon-graph planarity
`isPlanar : IsPlanarWiring wiring`. The checkerboard parity `D.parity` is derived from
`D.isPlanar`. -/
structure PlanarDiagram (k n : ℕ) where
  /-- Fixed-point-free involution pairing half-edges into arcs of the planar diagram. -/
  wiring : Perm (HalfEdge k n)
  /-- `wiring` is an involution. -/
  wiring_inv : ∀ h, wiring (wiring h) = h
  /-- `wiring` has no fixed points. -/
  wiring_ne : ∀ h, wiring h ≠ h
  /-- Spherical ribbon-graph planarity of the diagram wiring. -/
  isPlanar : IsPlanarWiring wiring
  /-- Number of closed loops in the planar diagram itself. -/
  closedCircles : ℕ

/-- Every tangle diagram canonically forgets its over/under crossing information to yield a
`PlanarDiagram k n`. -/
def TangleDiagram.toPlanarDiagram {k n : ℕ} (T : TangleDiagram k n) : PlanarDiagram k n where
  wiring := T.pairing
  wiring_inv := T.pairing_apply_apply
  wiring_ne := T.pairing_ne
  isPlanar := T.isPlanar
  closedCircles := T.closedCircles

@[simp]
theorem TangleDiagram.toPlanarDiagram_wiring {k n : ℕ} (T : TangleDiagram k n) :
    T.toPlanarDiagram.wiring = T.pairing := by rfl

@[simp]
theorem TangleDiagram.toPlanarDiagram_closedCircles {k n : ℕ} (T : TangleDiagram k n) :
    T.toPlanarDiagram.closedCircles = T.closedCircles := by rfl

namespace PlanarDiagram

variable {k n : ℕ} (D : PlanarDiagram k n)

/-- Canonical checkerboard parity derived from spherical planarity `D.isPlanar`. -/
noncomputable def parity (h : HalfEdge k n) : Bool :=
  decide ((exists_checkerboard_of_isPlanarWiring D.isPlanar D.wiring_inv D.wiring_ne).choose h =
    .red)

/-- Every arc of the planar diagram connects opposite parities. -/
theorem parity_wiring (h : HalfEdge k n) : D.parity (D.wiring h) = !D.parity h := by
  have hspec :=
    (exists_checkerboard_of_isPlanarWiring D.isPlanar D.wiring_inv D.wiring_ne).choose_spec.left h
  dsimp only [parity]
  rw [hspec]
  cases (exists_checkerboard_of_isPlanarWiring D.isPlanar D.wiring_inv D.wiring_ne).choose h <;>
    simp

/-- Around the outer boundary, derived parity agrees with `boundaryParity`. -/
theorem parity_boundary (b : Fin (2 * k)) : D.parity (.inl b) = boundaryParity b := by
  have hspec :=
    (exists_checkerboard_of_isPlanarWiring
      D.isPlanar D.wiring_inv D.wiring_ne).choose_spec.right.right b
  dsimp only [parity, boundaryParity]
  rw [hspec]
  rcases Nat.mod_two_eq_zero_or_one b.val with h | h <;> simp [h]

/-- Around each input disk, derived parity flips when stepping counterclockwise by one slot. -/
theorem parity_crossing_succ (i : Fin n) (s : Fin 4) :
    D.parity (.inr (i, s + 1)) = !D.parity (.inr (i, s)) := by
  have hspec :=
    (exists_checkerboard_of_isPlanarWiring
      D.isPlanar D.wiring_inv D.wiring_ne).choose_spec.right.left i s
  dsimp only [parity]
  rw [hspec]
  cases (exists_checkerboard_of_isPlanarWiring D.isPlanar D.wiring_inv D.wiring_ne).choose
      (.inr (i, s)) <;> simp

@[simp]
theorem wiring_wiring (h : HalfEdge k n) : D.wiring (D.wiring h) = h :=
  D.wiring_inv h

@[simp]
theorem wiring_inv_eq : D.wiring⁻¹ = D.wiring := by
  ext h
  exact Perm.inv_eq_iff_eq.mpr (D.wiring_inv h).symm

theorem parity_crossing_matching (S : BoundarySmoothing 2) (i : Fin n) (s : Fin 4) :
    D.parity (.inr (i, S.matching s)) = !D.parity (.inr (i, s)) := by
  have h1 : D.parity (.inr (i, 1)) = !D.parity (.inr (i, 0)) := D.parity_crossing_succ i 0
  have h2 : D.parity (.inr (i, 2)) = !D.parity (.inr (i, 1)) := D.parity_crossing_succ i 1
  have h3 : D.parity (.inr (i, 3)) = !D.parity (.inr (i, 2)) := D.parity_crossing_succ i 2
  have hp : boundaryParity (k := 2) (S.matching s) = !boundaryParity (k := 2) s :=
    S.matching_parity s
  have hcase : ∀ t : Fin (2 * 2),
      boundaryParity (k := 2) t = !boundaryParity (k := 2) (s : Fin (2 * 2)) →
      D.parity (.inr (i, t)) = !D.parity (.inr (i, s)) := by
    intro t ht
    fin_cases s <;> fin_cases t <;> simp_all [boundaryParity]
  exact hcase (S.matching s) hp

/-! ### Horizontal Gluing of Smoothings -/

/-- The inner-disk matching involution on `HalfEdge k n`: fixes outer boundary points `inl b`
and applies `(S i).matching` on each input disk `i`. -/
def innerMatch (S : Fin n → BoundarySmoothing 2) : Perm (HalfEdge k n) :=
  Perm.sumCongr (1 : Perm (Fin (2 * k)))
    { toFun := fun p => (p.fst, (S p.fst).matching p.snd)
      invFun := fun p => (p.fst, (S p.fst).matching p.snd)
      left_inv := fun ⟨i, s⟩ => Prod.ext rfl ((S i).matching_inv s)
      right_inv := fun ⟨i, s⟩ => Prod.ext rfl ((S i).matching_inv s) }

@[simp]
theorem innerMatch_inl (S : Fin n → BoundarySmoothing 2) (b : Fin (2 * k)) :
    innerMatch (k := k) S (.inl b) = .inl b := by rfl

@[simp]
theorem innerMatch_inr (S : Fin n → BoundarySmoothing 2) (i : Fin n) (s : Fin 4) :
    innerMatch (k := k) S (.inr (i, s)) = .inr (i, (S i).matching s) := by rfl

@[simp]
theorem innerMatch_apply_apply (S : Fin n → BoundarySmoothing 2) (h : HalfEdge k n) :
    innerMatch (k := k) S (innerMatch (k := k) S h) = h := by
  rcases h with b | ⟨i, s⟩
  · rfl
  · exact congrArg (fun t => Sum.inr (i, t)) ((S i).matching_inv s)

@[simp]
theorem innerMatch_inv (S : Fin n → BoundarySmoothing 2) :
    (innerMatch (k := k) S)⁻¹ = innerMatch (k := k) S := by
  ext h
  exact Perm.inv_eq_iff_eq.mpr (innerMatch_apply_apply (k := k) S h).symm

/-- Stepping permutation `τ_S = innerMatch S * D.wiring` on `HalfEdge k n`. -/
def stepPerm (S : Fin n → BoundarySmoothing 2) : Perm (HalfEdge k n) :=
  innerMatch S * D.wiring

@[simp]
theorem stepPerm_apply (S : Fin n → BoundarySmoothing 2) (h : HalfEdge k n) :
    D.stepPerm S h = innerMatch (k := k) S (D.wiring h) := by rfl

private theorem innerMatch_zpow_stepPerm (S : Fin n → BoundarySmoothing 2) (m : ℤ)
    (h : HalfEdge k n) :
    innerMatch S ((D.stepPerm S ^ m) h) = (D.stepPerm S ^ (-m)) (innerMatch S h) := by
  have hconj : innerMatch S * D.stepPerm S * (innerMatch S)⁻¹ = (D.stepPerm S)⁻¹ := by
    ext x
    simp [stepPerm, mul_inv_rev]
  have hz : innerMatch S * D.stepPerm S ^ m * (innerMatch S)⁻¹ = D.stepPerm S ^ (-m) := by
    calc innerMatch S * D.stepPerm S ^ m * (innerMatch S)⁻¹
        = (innerMatch S * D.stepPerm S * (innerMatch S)⁻¹) ^ m := conj_zpow.symm
      _ = (D.stepPerm S)⁻¹ ^ m := by rw [hconj]
      _ = D.stepPerm S ^ (-m) := by rw [inv_zpow, zpow_neg]
  have happly := Equiv.Perm.congr_fun hz (innerMatch S h)
  simpa using happly

private theorem wiring_zpow_stepPerm (S : Fin n → BoundarySmoothing 2) (m : ℤ)
    (h : HalfEdge k n) :
    D.wiring ((D.stepPerm S ^ m) h) = (D.stepPerm S ^ (-m)) (D.wiring h) := by
  have hconj : D.wiring * D.stepPerm S * D.wiring⁻¹ = (D.stepPerm S)⁻¹ := by
    ext x
    simp [stepPerm, mul_inv_rev]
  have hz : D.wiring * D.stepPerm S ^ m * D.wiring⁻¹ = D.stepPerm S ^ (-m) := by
    calc D.wiring * D.stepPerm S ^ m * D.wiring⁻¹
        = (D.wiring * D.stepPerm S * D.wiring⁻¹) ^ m := conj_zpow.symm
      _ = (D.stepPerm S)⁻¹ ^ m := by rw [hconj]
      _ = D.stepPerm S ^ (-m) := by rw [inv_zpow, zpow_neg]
  have happly := Equiv.Perm.congr_fun hz (D.wiring h)
  simpa using happly

private theorem exists_exit_boundary (S : Fin n → BoundarySmoothing 2) (b : Fin (2 * k)) :
    ∃ m : ℕ, 0 < m ∧ ∃ b' : Fin (2 * k), (D.stepPerm S ^ m) (.inl b) = .inl b' := by
  have hfin : ∃ L : ℕ, 0 < L ∧ (D.stepPerm S ^ L) (.inl b) = .inl b :=
    ⟨orderOf (D.stepPerm S), orderOf_pos _, by rw [pow_orderOf_eq_one, Perm.coe_one, id]⟩
  classical
  let L := Nat.find hfin
  have hL_pos : 0 < L := (Nat.find_spec hfin).left
  have hL_pow : (D.stepPerm S ^ L) (.inl b) = .inl b := (Nat.find_spec hfin).right
  have hL_zpow : (D.stepPerm S ^ (L : ℤ)) (.inl b) = .inl b := by simpa using hL_pow
  have hL_even : Even L := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    rcases hodd with ⟨t, ht⟩
    have hfix : D.wiring ((D.stepPerm S ^ t) (.inl b)) = (D.stepPerm S ^ t) (.inl b) := by
      have hw1 : D.wiring (.inl b) = (D.stepPerm S)⁻¹ (.inl b) := by
        simp [stepPerm, mul_inv_rev]
      have h1 := D.wiring_zpow_stepPerm S (t : ℤ) (.inl b)
      rw [zpow_natCast, hw1] at h1
      rw [h1]
      have h2 : (D.stepPerm S ^ (-(t : ℤ))) ((D.stepPerm S)⁻¹ (.inl b)) =
          (D.stepPerm S ^ (-(t : ℤ) - 1)) (.inl b) := by
        rw [sub_eq_add_neg, zpow_add, Perm.mul_apply, zpow_neg_one]
      rw [h2]
      calc (D.stepPerm S ^ (-(t : ℤ) - 1)) (.inl b)
          = (D.stepPerm S ^ (-(t : ℤ) - 1)) ((D.stepPerm S ^ (L : ℤ)) (.inl b)) := by rw [hL_zpow]
        _ = (D.stepPerm S ^ (-(t : ℤ) - 1 + L)) (.inl b) := by
            rw [← Perm.mul_apply, ← zpow_add]
        _ = (D.stepPerm S ^ (t : ℤ)) (.inl b) := by congr 2; omega
        _ = (D.stepPerm S ^ t) (.inl b) := by rw [zpow_natCast]
    exact D.wiring_ne _ hfix
  rcases hL_even with ⟨m, hmL⟩
  have hm_pos : 0 < m := by omega
  have hfix : innerMatch S ((D.stepPerm S ^ m) (.inl b)) = (D.stepPerm S ^ m) (.inl b) := by
    have h1 := D.innerMatch_zpow_stepPerm S (m : ℤ) (.inl b)
    rw [zpow_natCast, innerMatch_inl] at h1
    rw [h1]
    calc (D.stepPerm S ^ (-(m : ℤ))) (.inl b)
        = (D.stepPerm S ^ (-(m : ℤ))) ((D.stepPerm S ^ (L : ℤ)) (.inl b)) := by rw [hL_zpow]
      _ = (D.stepPerm S ^ (-(m : ℤ) + L)) (.inl b) := by rw [← Perm.mul_apply, ← zpow_add]
      _ = (D.stepPerm S ^ (m : ℤ)) (.inl b) := by congr 2; omega
      _ = (D.stepPerm S ^ m) (.inl b) := by rw [zpow_natCast]
  cases hx : (D.stepPerm S ^ m) (.inl b) with
  | inl b' => exact ⟨m, hm_pos, b', hx⟩
  | inr p =>
    exfalso
    rcases p with ⟨i, s⟩
    rw [hx, innerMatch_inr] at hfix
    simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at hfix
    exact (S i).matching_ne s hfix

/-- First positive step time at which `stepPerm D S` returns from `inl b` to the outer boundary. -/
noncomputable def exitTime (S : Fin n → BoundarySmoothing 2) (b : Fin (2 * k)) : ℕ := by
  classical
  exact Nat.find (D.exists_exit_boundary S b)

private theorem exitTime_pos (S : Fin n → BoundarySmoothing 2) (b : Fin (2 * k)) :
    0 < D.exitTime S b := by
  classical
  exact (Nat.find_spec (D.exists_exit_boundary S b)).left

private theorem exitTime_spec (S : Fin n → BoundarySmoothing 2) (b : Fin (2 * k)) :
    ∃ b' : Fin (2 * k), (D.stepPerm S ^ D.exitTime S b) (.inl b) = .inl b' := by
  classical
  exact (Nat.find_spec (D.exists_exit_boundary S b)).right

private theorem exitTime_min (S : Fin n → BoundarySmoothing 2) (b : Fin (2 * k))
    {d : ℕ} (hd : 0 < d) (hlt : d < D.exitTime S b) :
    ∀ b' : Fin (2 * k), (D.stepPerm S ^ d) (.inl b) ≠ .inl b' := by
  classical
  intro b' heq
  exact Nat.find_min (D.exists_exit_boundary S b) hlt ⟨hd, b', heq⟩

/-- Partner of outer boundary point `b` after gluing `S` into `D`. -/
noncomputable def outerPartner (S : Fin n → BoundarySmoothing 2) (b : Fin (2 * k)) :
    Fin (2 * k) :=
  (D.exitTime_spec S b).choose

theorem stepPerm_exitTime_eq (S : Fin n → BoundarySmoothing 2) (b : Fin (2 * k)) :
    (D.stepPerm S ^ D.exitTime S b) (.inl b) = .inl (D.outerPartner S b) :=
  (D.exitTime_spec S b).choose_spec

private theorem exitTime_outerPartner (S : Fin n → BoundarySmoothing 2) (b : Fin (2 * k)) :
    D.exitTime S (D.outerPartner S b) = D.exitTime S b ∧
      (D.stepPerm S ^ D.exitTime S b) (.inl (D.outerPartner S b)) = .inl b := by
  let m := D.exitTime S b
  let b' := D.outerPartner S b
  have hm_pos : 0 < m := D.exitTime_pos S b
  have hmb : (D.stepPerm S ^ m) (.inl b) = .inl b' := D.stepPerm_exitTime_eq S b
  have hback : (D.stepPerm S ^ m) (.inl b') = .inl b := by
    have h1 := D.innerMatch_zpow_stepPerm S (m : ℤ) (.inl b)
    rw [zpow_natCast, hmb, innerMatch_inl, innerMatch_inl] at h1
    have h2 := congrArg (D.stepPerm S ^ (m : ℤ)) h1
    rw [← Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Perm.coe_one, id,
      zpow_natCast] at h2
    exact h2
  have hle : D.exitTime S b' ≤ m := by
    classical
    exact Nat.find_min' (D.exists_exit_boundary S b') ⟨hm_pos, b, hback⟩
  have hge : m ≤ D.exitTime S b' := by
    by_contra hlt
    push Not at hlt
    let d := D.exitTime S b'
    have hd_pos : 0 < d := D.exitTime_pos S b'
    let b'' := D.outerPartner S b'
    have hdb : (D.stepPerm S ^ d) (.inl b') = .inl b'' := D.stepPerm_exitTime_eq S b'
    have hmd : (D.stepPerm S ^ (m - d)) (.inl b) = .inl b'' := by
      have h1 := D.innerMatch_zpow_stepPerm S (d : ℤ) (.inl b')
      rw [zpow_natCast, hdb, innerMatch_inl, innerMatch_inl] at h1
      calc (D.stepPerm S ^ (m - d)) (.inl b)
          = (D.stepPerm S ^ ((m - d : ℕ) : ℤ)) (.inl b) := by rw [zpow_natCast]
        _ = (D.stepPerm S ^ (-(d : ℤ) + (m : ℤ))) (.inl b) := by congr 2; omega
        _ = (D.stepPerm S ^ (-(d : ℤ))) ((D.stepPerm S ^ (m : ℤ)) (.inl b)) := by
            rw [zpow_add, Perm.mul_apply]
        _ = (D.stepPerm S ^ (-(d : ℤ))) (.inl b') := by rw [zpow_natCast, hmb]
        _ = .inl b'' := h1.symm
    exact D.exitTime_min S b (by omega) (by omega) b'' hmd
  exact ⟨le_antisymm hle hge, hback⟩

theorem outerPartner_involutive (S : Fin n → BoundarySmoothing 2) (b : Fin (2 * k)) :
    D.outerPartner S (D.outerPartner S b) = b := by
  have hres := D.stepPerm_exitTime_eq S (D.outerPartner S b)
  rw [(D.exitTime_outerPartner S b).left, (D.exitTime_outerPartner S b).right] at hres
  exact Sum.inl.inj hres.symm

theorem parity_stepPerm_of_lt_exitTime (S : Fin n → BoundarySmoothing 2) (b : Fin (2 * k)) :
    ∀ d, d < D.exitTime S b → D.parity ((D.stepPerm S ^ d) (.inl b)) = boundaryParity b := by
  intro d
  induction d with
  | zero =>
    intro _
    simp [D.parity_boundary]
  | succ j ih =>
    intro hlt
    have hih := ih (by omega)
    have hstep : (D.stepPerm S ^ (j + 1)) (.inl b) =
        innerMatch S (D.wiring ((D.stepPerm S ^ j) (.inl b))) := by
      rw [pow_succ', Perm.mul_apply]; rfl
    rw [hstep]
    cases hw : D.wiring ((D.stepPerm S ^ j) (.inl b)) with
    | inl b' =>
      exfalso
      exact D.exitTime_min S b (by omega) hlt b' (by rw [hstep, hw, innerMatch_inl])
    | inr p =>
      rcases p with ⟨i, s⟩
      rw [innerMatch_inr, D.parity_crossing_matching (S i) i s, ← hw, D.parity_wiring, hih,
        Bool.not_not]

theorem outerPartner_parity (S : Fin n → BoundarySmoothing 2) (b : Fin (2 * k)) :
    boundaryParity (D.outerPartner S b) = !boundaryParity b := by
  let m := D.exitTime S b
  have hm_pos : 0 < m := D.exitTime_pos S b
  have hprev : D.parity ((D.stepPerm S ^ (m - 1)) (.inl b)) = boundaryParity b :=
    D.parity_stepPerm_of_lt_exitTime S b (m - 1) (by omega)
  have hnext : (D.stepPerm S ^ m) (.inl b) =
      innerMatch S (D.wiring ((D.stepPerm S ^ (m - 1)) (.inl b))) := by
    have hm : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm, pow_succ', Perm.mul_apply]
    rfl
  rw [D.stepPerm_exitTime_eq S b] at hnext
  have hw : D.wiring ((D.stepPerm S ^ (m - 1)) (.inl b)) = .inl (D.outerPartner S b) := by
    cases h : D.wiring ((D.stepPerm S ^ (m - 1)) (.inl b)) with
    | inl b' =>
      rw [h, innerMatch_inl] at hnext
      exact hnext.symm
    | inr p =>
      rw [h] at hnext
      rcases p with ⟨i, s⟩
      rw [innerMatch_inr] at hnext
      exact absurd hnext (by simp)
  calc boundaryParity (D.outerPartner S b)
      = D.parity (.inl (D.outerPartner S b)) := (D.parity_boundary _).symm
    _ = D.parity (D.wiring ((D.stepPerm S ^ (m - 1)) (.inl b))) := by rw [← hw]
    _ = !D.parity ((D.stepPerm S ^ (m - 1)) (.inl b)) := D.parity_wiring _
    _ = !boundaryParity b := by rw [hprev]

/-- The outer boundary matching permutation induced by gluing `S` into `D`. -/
noncomputable def outerMatching (S : Fin n → BoundarySmoothing 2) : Perm (Fin (2 * k)) where
  toFun := D.outerPartner S
  invFun := D.outerPartner S
  left_inv := D.outerPartner_involutive S
  right_inv := D.outerPartner_involutive S

@[simp]
theorem outerMatching_apply (S : Fin n → BoundarySmoothing 2) (b : Fin (2 * k)) :
    D.outerMatching S b = D.outerPartner S b := by rfl

/-- Combined matching involution `tildeMatch D S` on `HalfEdge k n`: acts as `outerMatching D S`
on outer boundary points and `(S i).matching` on each input disk `i`. -/
noncomputable def tildeMatch (S : Fin n → BoundarySmoothing 2) : Perm (HalfEdge k n) :=
  Perm.sumCongr (D.outerMatching S)
    { toFun := fun p => (p.fst, (S p.fst).matching p.snd)
      invFun := fun p => (p.fst, (S p.fst).matching p.snd)
      left_inv := fun ⟨i, s⟩ => Prod.ext rfl ((S i).matching_inv s)
      right_inv := fun ⟨i, s⟩ => Prod.ext rfl ((S i).matching_inv s) }

@[simp]
theorem tildeMatch_inl (S : Fin n → BoundarySmoothing 2) (b : Fin (2 * k)) :
    D.tildeMatch S (.inl b) = .inl (D.outerPartner S b) := by rfl

@[simp]
theorem tildeMatch_inr (S : Fin n → BoundarySmoothing 2) (i : Fin n) (s : Fin 4) :
    D.tildeMatch S (.inr (i, s)) = .inr (i, (S i).matching s) := by rfl

@[simp]
theorem tildeMatch_apply_apply (S : Fin n → BoundarySmoothing 2) (h : HalfEdge k n) :
    D.tildeMatch S (D.tildeMatch S h) = h := by
  rcases h with b | ⟨i, s⟩
  · simp [outerPartner_involutive]
  · exact congrArg (fun t => Sum.inr (i, t)) ((S i).matching_inv s)

theorem parity_tildeMatch (S : Fin n → BoundarySmoothing 2) (h : HalfEdge k n) :
    D.parity (D.tildeMatch S h) = !D.parity h := by
  rcases h with b | ⟨i, s⟩
  · rw [tildeMatch_inl, D.parity_boundary, D.parity_boundary, D.outerPartner_parity]
  · rw [tildeMatch_inr, D.parity_crossing_matching]

/-- Even half-edges of `D`: `{ h : HalfEdge k n // D.parity h = false }`. -/
abbrev EvenHalfEdge : Type :=
  { h : HalfEdge k n // D.parity h = false }

/-- The gluing permutation `D.wiring * D.tildeMatch S` restricted to even half-edges. -/
noncomputable def evenGluePerm (S : Fin n → BoundarySmoothing 2) : Perm D.EvenHalfEdge where
  toFun x :=
    ⟨D.wiring (D.tildeMatch S x.val), by
      rw [D.parity_wiring, D.parity_tildeMatch, x.property]; rfl⟩
  invFun x :=
    ⟨D.tildeMatch S (D.wiring x.val), by
      rw [D.parity_tildeMatch, D.parity_wiring, x.property]; rfl⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp

@[simp]
theorem evenGluePerm_apply (S : Fin n → BoundarySmoothing 2) (x : D.EvenHalfEdge) :
    (D.evenGluePerm S x).val = D.wiring (D.tildeMatch S x.val) := by rfl

theorem evenGluePerm_symm_apply (S : Fin n → BoundarySmoothing 2) (x : D.EvenHalfEdge) :
    ((D.evenGluePerm S)⁻¹ x).val = D.tildeMatch S (D.wiring x.val) := by rfl

/-- A `NewCircle D S` is an orbit of `evenGluePerm D S` containing no outer boundary point. -/
noncomputable abbrev NewCircle (S : Fin n → BoundarySmoothing 2) : Type :=
  { q : Quotient (SameCycle.setoid (D.evenGluePerm S)) //
    ∀ (b : Fin (2 * k)) (hb : D.parity (.inl b) = false),
      Quotient.mk (SameCycle.setoid (D.evenGluePerm S)) ⟨.inl b, hb⟩ ≠ q }

noncomputable instance (S : Fin n → BoundarySmoothing 2) : Fintype (D.NewCircle S) := by
  classical
  infer_instance

noncomputable instance (S : Fin n → BoundarySmoothing 2) : DecidableEq (D.NewCircle S) := by
  classical
  infer_instance

/-- Index type for all closed circles of the glued smoothing `D(S)`:
input circles, diagram circles, and newly formed circles. -/
noncomputable abbrev CircleIdx (S : Fin n → BoundarySmoothing 2) : Type :=
  (Σ i : Fin n, Fin (S i).circles) ⊕ Fin D.closedCircles ⊕ D.NewCircle S

theorem outerPartner_ne (S : Fin n → BoundarySmoothing 2) (b : Fin (2 * k)) :
    D.outerPartner S b ≠ b := by
  intro h
  have hp := D.outerPartner_parity S b
  rw [h] at hp
  cases hb : boundaryParity b <;> simp [hb] at hp

theorem outerMatching_noncrossing (S : Fin n → BoundarySmoothing 2) :
    IsNonCrossing (D.outerMatching S) :=
  isNonCrossing_outerMatch_of_isPlanarWiring D.isPlanar D.wiring_inv D.wiring_ne
    (inner := fun i => (S i).matching)
    (fun i => (S i).matching_inv) (fun i => (S i).matching_ne)
    (fun i => (S i).matching_noncrossing)
    (D.outerPartner_involutive S) (D.outerPartner_ne S)
    (fun b => ⟨D.exitTime S b, D.exitTime_pos S b, D.stepPerm_exitTime_eq S b, fun d hd hlt => by
      cases h : (D.stepPerm S ^ d) (.inl b) with
      | inl b' => exact absurd h (D.exitTime_min S b hd hlt b')
      | inr p => exact ⟨p, h⟩⟩)

/-- Horizontal gluing of smoothings: `D.applySmoothing S : BoundarySmoothing k`. -/
noncomputable def applySmoothing (S : Fin n → BoundarySmoothing 2) : BoundarySmoothing k where
  matching := D.outerMatching S
  matching_inv := D.outerPartner_involutive S
  matching_ne := D.outerPartner_ne S
  matching_noncrossing := D.outerMatching_noncrossing S
  circles := Fintype.card (D.CircleIdx S)

@[simp]
theorem applySmoothing_matching (S : Fin n → BoundarySmoothing 2) (b : Fin (2 * k)) :
    (D.applySmoothing S).matching b = D.outerPartner S b := by rfl

/-- Canonical equivalence identifying `Fin (D.applySmoothing S).circles` with `D.CircleIdx S`. -/
noncomputable def circleIdxEquiv (S : Fin n → BoundarySmoothing 2) :
    Fin (D.applySmoothing S).circles ≃ D.CircleIdx S :=
  (Fintype.equivFin (D.CircleIdx S)).symm

/-- Object-level planar composition in `Cob1 R`. -/
noncomputable abbrev applyObj {R : Type*} (S : Fin n → Cob1 R 2) : Cob1 R k :=
  ⟨D.applySmoothing (fun i => (S i).smoothing)⟩

/-! ### Orbit Partition of `evenGluePerm` and Glued Colourings -/

/-- The only outer boundary points in the `stepPerm S`-orbit of `inl b₁` are `b₁` and
`outerPartner S b₁`. -/
private theorem eq_or_eq_outerPartner_of_sameCycle_stepPerm (S : Fin n → BoundarySmoothing 2)
    {b₁ b₂ : Fin (2 * k)} (hc : (D.stepPerm S).SameCycle (.inl b₁) (.inl b₂)) :
    b₂ = b₁ ∨ b₂ = D.outerPartner S b₁ := by
  let m := D.exitTime S b₁
  have hm_pos : 0 < m := D.exitTime_pos S b₁
  have h2m : (D.stepPerm S ^ (2 * m)) (.inl b₁) = .inl b₁ := by
    rw [two_mul, pow_add, Perm.mul_apply, D.stepPerm_exitTime_eq,
      (D.exitTime_outerPartner S b₁).right]
  have h2m_zpow : (D.stepPerm S ^ ((2 * m : ℕ) : ℤ)) (.inl b₁) = .inl b₁ := by
    rw [zpow_natCast]; exact h2m
  rcases hc with ⟨r, hr⟩
  have hperiod : ∀ q : ℤ, (D.stepPerm S ^ (((2 * m : ℕ) : ℤ) * q)) (.inl b₁) = .inl b₁ := by
    intro q
    rw [zpow_mul]
    induction q using Int.induction_on with
    | zero => simp
    | succ i ih => rw [zpow_add_one, Perm.mul_apply, h2m_zpow, ih]
    | pred i ih =>
      rw [zpow_sub_one, Perm.mul_apply]
      have hinv : (D.stepPerm S ^ ((2 * m : ℕ) : ℤ))⁻¹ (.inl b₁) = .inl b₁ := by
        rw [Perm.inv_eq_iff_eq, h2m_zpow]
      rw [hinv, ih]
  let j : ℕ := (r % ((2 * m : ℕ) : ℤ)).toNat
  have h2m0 : (0 : ℤ) < ((2 * m : ℕ) : ℤ) := by omega
  have hmod_nonneg : 0 ≤ r % ((2 * m : ℕ) : ℤ) := Int.emod_nonneg r (ne_of_gt h2m0)
  have hmod_lt : r % ((2 * m : ℕ) : ℤ) < ((2 * m : ℕ) : ℤ) := Int.emod_lt_of_pos r h2m0
  have hj_lt : j < 2 * m := by omega
  have hj_eq : (D.stepPerm S ^ j) (.inl b₁) = .inl b₂ := by
    rw [← hr]
    have hcast : (j : ℤ) = r % ((2 * m : ℕ) : ℤ) := Int.toNat_of_nonneg hmod_nonneg
    rw [← zpow_natCast, hcast]
    calc (D.stepPerm S ^ (r % ((2 * m : ℕ) : ℤ))) (.inl b₁)
        = (D.stepPerm S ^ (r % ((2 * m : ℕ) : ℤ)))
            ((D.stepPerm S ^ (((2 * m : ℕ) : ℤ) * (r / ((2 * m : ℕ) : ℤ)))) (.inl b₁)) := by
          rw [hperiod]
      _ = (D.stepPerm S ^ (r % ((2 * m : ℕ) : ℤ) +
            ((2 * m : ℕ) : ℤ) * (r / ((2 * m : ℕ) : ℤ)))) (.inl b₁) := by
          rw [← Perm.mul_apply, ← zpow_add]
      _ = (D.stepPerm S ^ r) (.inl b₁) := by rw [Int.emod_add_mul_ediv]
  by_cases hj0 : j = 0
  · rw [hj0] at hj_eq; left; exact (Sum.inl.inj hj_eq).symm
  · by_cases hjm : j = m
    · rw [hjm] at hj_eq
      right
      rw [D.stepPerm_exitTime_eq] at hj_eq
      exact (Sum.inl.inj hj_eq).symm
    · exfalso
      rcases lt_or_gt_of_ne hjm with hlt | hgt
      · exact D.exitTime_min S b₁ (by omega) hlt b₂ hj_eq
      · have hstep : (D.stepPerm S ^ (j - m)) (.inl (D.outerPartner S b₁)) = .inl b₂ := by
          rw [← D.stepPerm_exitTime_eq S b₁, ← Perm.mul_apply, ← pow_add,
            Nat.sub_add_cancel (le_of_lt hgt), hj_eq]
        have hm' : D.exitTime S (D.outerPartner S b₁) = m :=
          (D.exitTime_outerPartner S b₁).left
        exact D.exitTime_min S (D.outerPartner S b₁) (by omega) (by omega) b₂ hstep

/-- Two even outer boundary points in the same `evenGluePerm`-orbit must be equal. -/
theorem sameCycle_evenGluePerm_inl_eq (S : Fin n → BoundarySmoothing 2)
    {b₁ b₂ : Fin (2 * k)} (hb₁ : D.parity (.inl b₁) = false) (hb₂ : D.parity (.inl b₂) = false)
    (hc : (D.evenGluePerm S).SameCycle ⟨.inl b₁, hb₁⟩ ⟨.inl b₂, hb₂⟩) :
    b₁ = b₂ := by
  have hfwd : ∀ x : D.EvenHalfEdge,
      ((D.stepPerm S).SameCycle (.inl b₁) x.val ∨
        (D.stepPerm S).SameCycle (.inl b₁) (D.wiring x.val)) →
      ((D.stepPerm S).SameCycle (.inl b₁) ((D.evenGluePerm S) x).val ∨
        (D.stepPerm S).SameCycle (.inl b₁) (D.wiring ((D.evenGluePerm S) x).val)) := by
    intro ⟨h, hp⟩ hx
    cases h with
    | inl b =>
      right
      rw [evenGluePerm_apply, D.wiring_wiring, tildeMatch_inl]
      have h1 : (D.stepPerm S).SameCycle (.inl b₁) (.inl b) := by
        rcases hx with h' | h'
        · exact h'
        · have hw : D.wiring (.inl b) = (D.stepPerm S)⁻¹ (.inl b) := by
            simp [stepPerm, mul_inv_rev]
          rw [hw] at h'
          exact h'.trans ⟨1, by simp⟩
      exact h1.trans ⟨D.exitTime S b, by rw [zpow_natCast, D.stepPerm_exitTime_eq]⟩
    | inr p =>
      rcases p with ⟨i, s⟩
      rcases hx with h' | h'
      · left
        rw [evenGluePerm_apply, tildeMatch_inr]
        have hs : D.wiring (.inr (i, (S i).matching s)) = (D.stepPerm S)⁻¹ (.inr (i, s)) := by
          simp [stepPerm, mul_inv_rev]
        rw [hs]
        exact h'.trans ⟨-1, by simp⟩
      · right
        rw [evenGluePerm_apply, tildeMatch_inr, D.wiring_wiring]
        exact h'.trans ⟨1, by simp [stepPerm]⟩
  -- Since `EvenHalfEdge` is finite, convert `zpow` to `pow` via `orderOf`.
  have hnat : ∃ m : ℕ, (D.evenGluePerm S ^ m) ⟨.inl b₁, hb₁⟩ = ⟨.inl b₂, hb₂⟩ := by
    rcases hc with ⟨r, hr⟩
    let N := orderOf (D.evenGluePerm S)
    have hN : 0 < N := orderOf_pos _
    have hN_zpow : D.evenGluePerm S ^ (N : ℤ) = 1 := by
      rw [zpow_natCast, pow_orderOf_eq_one]
    refine ⟨(r % (N : ℤ)).toNat, ?_⟩
    have hN0 : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
    have hcast : (((r % (N : ℤ)).toNat : ℕ) : ℤ) = r % (N : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg r (ne_of_gt hN0))
    rw [← hr, ← zpow_natCast, hcast]
    have hpow : D.evenGluePerm S ^ r = D.evenGluePerm S ^ (r % (N : ℤ)) := by
      conv_lhs => rw [← Int.emod_add_mul_ediv r (N : ℤ), zpow_add, zpow_mul, hN_zpow,
        one_zpow, mul_one]
    rw [hpow]
  rcases hnat with ⟨m, hm⟩
  have hinv : ∀ j : ℕ,
      (D.stepPerm S).SameCycle (.inl b₁) ((D.evenGluePerm S ^ j) ⟨.inl b₁, hb₁⟩).val ∨
        (D.stepPerm S).SameCycle (.inl b₁)
          (D.wiring ((D.evenGluePerm S ^ j) ⟨.inl b₁, hb₁⟩).val) := by
    intro j
    induction j with
    | zero => exact Or.inl (SameCycle.refl _ _)
    | succ j ih =>
      rw [pow_succ', Perm.mul_apply]
      exact hfwd _ ih
  have hstep_b2 : (D.stepPerm S).SameCycle (.inl b₁) (.inl b₂) := by
    have h0 := hinv m
    rw [hm] at h0
    rcases h0 with h' | h'
    · exact h'
    · have hw : D.wiring (.inl b₂) = (D.stepPerm S)⁻¹ (.inl b₂) := by
        simp [stepPerm, mul_inv_rev]
      rw [hw] at h'
      exact h'.trans ⟨1, by simp⟩
  rcases D.eq_or_eq_outerPartner_of_sameCycle_stepPerm S hstep_b2 with h | h
  · exact h.symm
  · exfalso
    have hp1 : boundaryParity b₁ = false := by rw [← D.parity_boundary]; exact hb₁
    have hp2 : boundaryParity b₂ = false := by rw [← D.parity_boundary]; exact hb₂
    rw [h, D.outerPartner_parity, hp1] at hp2
    simp at hp2

/-- Every orbit `q` of `evenGluePerm D S` is either uniquely an outer boundary orbit `inl b`
(with `boundaryParity b = false`) or a `NewCircle D S`. -/
noncomputable def evenGlueOrbitEquiv (S : Fin n → BoundarySmoothing 2) :
    Quotient (SameCycle.setoid (D.evenGluePerm S)) ≃
      { b : Fin (2 * k) // boundaryParity b = false } ⊕ D.NewCircle S := by
  classical
  have huniq : ∀ q : Quotient (SameCycle.setoid (D.evenGluePerm S)),
      (∃ b : { b : Fin (2 * k) // boundaryParity b = false },
        Quotient.mk (SameCycle.setoid (D.evenGluePerm S))
          ⟨.inl b.val, by rw [D.parity_boundary]; exact b.property⟩ = q) ∨
      (∀ (b : Fin (2 * k)) (hb : D.parity (.inl b) = false),
        Quotient.mk (SameCycle.setoid (D.evenGluePerm S)) ⟨.inl b, hb⟩ ≠ q) := by
    intro q
    by_cases h : ∃ (b : Fin (2 * k)) (hb : D.parity (.inl b) = false),
        Quotient.mk (SameCycle.setoid (D.evenGluePerm S)) ⟨.inl b, hb⟩ = q
    · left
      rcases h with ⟨b, hb, hq⟩
      exact ⟨⟨b, by rwa [← D.parity_boundary]⟩, hq⟩
    · right
      push Not at h
      exact h
  exact
    { toFun := fun q =>
        if h : ∃ b : { b : Fin (2 * k) // boundaryParity b = false },
            Quotient.mk (SameCycle.setoid (D.evenGluePerm S))
              ⟨.inl b.val, by rw [D.parity_boundary]; exact b.property⟩ = q then
          .inl h.choose
        else
          .inr ⟨q, fun b hb hq => h ⟨⟨b, by rwa [← D.parity_boundary]⟩, hq⟩⟩
      invFun := fun
        | .inl b => Quotient.mk (SameCycle.setoid (D.evenGluePerm S))
            ⟨.inl b.val, by rw [D.parity_boundary]; exact b.property⟩
        | .inr c => c.val
      left_inv := fun q => by
        by_cases h : ∃ b : { b : Fin (2 * k) // boundaryParity b = false },
            Quotient.mk (SameCycle.setoid (D.evenGluePerm S))
              ⟨.inl b.val, by rw [D.parity_boundary]; exact b.property⟩ = q
        · simp only [h, ↓reduceDIte]
          exact h.choose_spec
        · simp only [h, ↓reduceDIte]
      right_inv := fun x => by
        rcases x with b | c
        · have hex : ∃ b' : { b : Fin (2 * k) // boundaryParity b = false },
              Quotient.mk (SameCycle.setoid (D.evenGluePerm S))
                ⟨.inl b'.val, by rw [D.parity_boundary]; exact b'.property⟩ =
              Quotient.mk (SameCycle.setoid (D.evenGluePerm S))
                ⟨.inl b.val, by rw [D.parity_boundary]; exact b.property⟩ := ⟨b, rfl⟩
          simp only [hex, ↓reduceDIte, Sum.inl.injEq]
          apply Subtype.ext
          exact D.sameCycle_evenGluePerm_inl_eq S _ _ (Quotient.exact hex.choose_spec)
        · have hnot : ¬ ∃ b' : { b : Fin (2 * k) // boundaryParity b = false },
              Quotient.mk (SameCycle.setoid (D.evenGluePerm S))
                ⟨.inl b'.val, by rw [D.parity_boundary]; exact b'.property⟩ = c.val := by
            rintro ⟨b', hb'⟩
            exact c.property b'.val _ hb'
          simp only [hnot, ↓reduceDIte] }

@[simp]
theorem evenGlueOrbitEquiv_symm_inl (S : Fin n → BoundarySmoothing 2)
    (b : { b : Fin (2 * k) // boundaryParity b = false }) :
    (D.evenGlueOrbitEquiv S).symm (.inl b) =
      Quotient.mk (SameCycle.setoid (D.evenGluePerm S))
        ⟨.inl b.val, by rw [D.parity_boundary]; exact b.property⟩ := by rfl

@[simp]
theorem evenGlueOrbitEquiv_symm_inr (S : Fin n → BoundarySmoothing 2) (c : D.NewCircle S) :
    (D.evenGlueOrbitEquiv S).symm (.inr c) = c.val := by rfl

/-- Given an outer boundary colouring `bc₀` and new-circle colouring `c_new`, produce the
unique colouring `fullColor : HalfEdge k n → Color` of all half-edges that is constant on
`D.wiring` and `D.tildeMatch S` and restricts to `bc₀` on the outer boundary and `c_new` on
new circles. -/
noncomputable def fullColor (S : Fin n → BoundarySmoothing 2)
    (bc₀ : Fin (2 * k) → Color) (c_new : D.NewCircle S → Color) (h : HalfEdge k n) : Color :=
  let x : D.EvenHalfEdge :=
    if hp : D.parity h = false then ⟨h, hp⟩
    else ⟨D.wiring h, by rw [D.parity_wiring]; cases h' : D.parity h <;> simp_all⟩
  match D.evenGlueOrbitEquiv S (Quotient.mk (SameCycle.setoid (D.evenGluePerm S)) x) with
  | .inl b => bc₀ b.val
  | .inr c => c_new c

theorem fullColor_wiring (S : Fin n → BoundarySmoothing 2)
    (bc₀ : Fin (2 * k) → Color) (c_new : D.NewCircle S → Color) (h : HalfEdge k n) :
    D.fullColor S bc₀ c_new (D.wiring h) = D.fullColor S bc₀ c_new h := by
  unfold fullColor
  by_cases hp : D.parity h = false
  · have hpw : D.parity (D.wiring h) ≠ false := by rw [D.parity_wiring, hp]; decide
    simp only [hp, hpw, Bool.true_eq_false, ↓reduceDIte, D.wiring_wiring]
  · have hpt : D.parity h = true := by cases h' : D.parity h <;> simp_all
    have hpw : D.parity (D.wiring h) = false := by rw [D.parity_wiring, hpt]; rfl
    simp only [hp, hpw, Bool.true_eq_false, ↓reduceDIte]

theorem fullColor_tildeMatch (S : Fin n → BoundarySmoothing 2)
    (bc₀ : Fin (2 * k) → Color) (c_new : D.NewCircle S → Color) (h : HalfEdge k n) :
    D.fullColor S bc₀ c_new (D.tildeMatch S h) = D.fullColor S bc₀ c_new h := by
  unfold fullColor
  by_cases hp : D.parity h = false
  · have hpt : D.parity (D.tildeMatch S h) ≠ false := by
      rw [D.parity_tildeMatch, hp]; decide
    simp only [hp, hpt, Bool.true_eq_false, ↓reduceDIte]
    have hq : Quotient.mk (SameCycle.setoid (D.evenGluePerm S))
          ⟨D.wiring (D.tildeMatch S h), by rw [D.parity_wiring, D.parity_tildeMatch, hp]; rfl⟩ =
        Quotient.mk (SameCycle.setoid (D.evenGluePerm S)) ⟨h, hp⟩ :=
      Quotient.sound ⟨-1, by simp [evenGluePerm]⟩
    rw [hq]
  · have hp' : D.parity h = true := by cases h' : D.parity h <;> simp_all
    have hpt : D.parity (D.tildeMatch S h) = false := by rw [D.parity_tildeMatch, hp']; rfl
    simp only [hp, hpt, Bool.true_eq_false, ↓reduceDIte]
    have hq : Quotient.mk (SameCycle.setoid (D.evenGluePerm S)) ⟨D.tildeMatch S h, hpt⟩ =
        Quotient.mk (SameCycle.setoid (D.evenGluePerm S))
          ⟨D.wiring h, by rw [D.parity_wiring, hp']; rfl⟩ :=
      Quotient.sound ⟨1, by ext; simp [evenGluePerm]⟩
    rw [hq]

theorem fullColor_inl (S : Fin n → BoundarySmoothing 2)
    {bc₀ : Fin (2 * k) → Color} (hbd₀ : (D.applySmoothing S).CompatBoundary bc₀)
    (c_new : D.NewCircle S → Color) (b : Fin (2 * k)) :
    D.fullColor S bc₀ c_new (.inl b) = bc₀ b := by
  by_cases hp : boundaryParity b = false
  · have hpb : D.parity (.inl b) = false := by rw [D.parity_boundary]; exact hp
    unfold fullColor
    simp only [hpb, ↓reduceDIte]
    have heq : D.evenGlueOrbitEquiv S
        (Quotient.mk (SameCycle.setoid (D.evenGluePerm S)) ⟨.inl b, hpb⟩) = .inl ⟨b, hp⟩ :=
      (D.evenGlueOrbitEquiv S).apply_symm_apply (.inl ⟨b, hp⟩)
    rw [heq]
  · have hpb : boundaryParity (D.outerPartner S b) = false := by
      rw [D.outerPartner_parity]; cases h' : boundaryParity b <;> simp_all
    have h1 : D.fullColor S bc₀ c_new (.inl b) =
        D.fullColor S bc₀ c_new (.inl (D.outerPartner S b)) :=
      (D.fullColor_tildeMatch S bc₀ c_new (.inl b)).symm
    rw [h1]
    have hpb' : D.parity (.inl (D.outerPartner S b)) = false := by
      rw [D.parity_boundary]; exact hpb
    unfold fullColor
    simp only [hpb', ↓reduceDIte]
    have heq : D.evenGlueOrbitEquiv S
        (Quotient.mk (SameCycle.setoid (D.evenGluePerm S)) ⟨.inl (D.outerPartner S b), hpb'⟩) =
        .inl ⟨D.outerPartner S b, hpb⟩ :=
      (D.evenGlueOrbitEquiv S).apply_symm_apply (.inl ⟨D.outerPartner S b, hpb⟩)
    rw [heq]
    exact hbd₀ b

theorem fullColor_newCircle (S : Fin n → BoundarySmoothing 2)
    (bc₀ : Fin (2 * k) → Color) (c_new : D.NewCircle S → Color)
    (x : D.EvenHalfEdge) (c : D.NewCircle S)
    (hq : Quotient.mk (SameCycle.setoid (D.evenGluePerm S)) x = c.val) :
    D.fullColor S bc₀ c_new x.val = c_new c := by
  unfold fullColor
  simp only [x.property, ↓reduceDIte, hq]
  have heq : D.evenGlueOrbitEquiv S c.val = .inr c :=
    (D.evenGlueOrbitEquiv S).apply_symm_apply (.inr c)
  rw [heq]

theorem fullColor_compat_inner (S : Fin n → BoundarySmoothing 2)
    (bc₀ : Fin (2 * k) → Color) (c_new : D.NewCircle S → Color) (i : Fin n) :
    (S i).CompatBoundary (fun s => D.fullColor S bc₀ c_new (.inr (i, s))) := by
  intro s
  exact D.fullColor_tildeMatch S bc₀ c_new (.inr (i, s))

/-- Conversely, any function `col : HalfEdge k n → Color` constant on `D.wiring` and
`D.tildeMatch S` with `col (.inl b) = bc₀ b` is uniquely of the form `D.fullColor S bc₀ c_new`. -/
theorem eq_fullColor_of_invariant (S : Fin n → BoundarySmoothing 2)
    {bc₀ : Fin (2 * k) → Color}
    {col : HalfEdge k n → Color}
    (hw : ∀ h, col (D.wiring h) = col h)
    (hm : ∀ h, col (D.tildeMatch S h) = col h)
    (hbd : ∀ b, col (.inl b) = bc₀ b) :
    ∃! c_new : D.NewCircle S → Color, D.fullColor S bc₀ c_new = col := by
  have hconst_glue : ∀ x y : D.EvenHalfEdge,
      (D.evenGluePerm S).SameCycle x y → col x.val = col y.val := by
    intro x y ⟨r, hr⟩
    rw [← hr]
    suffices h : ∀ r : ℤ, col x.val = col ((D.evenGluePerm S ^ r) x).val from h r
    intro r
    induction r using Int.induction_on with
    | zero => rfl
    | succ i ih =>
      rw [add_comm (i : ℤ) 1, zpow_one_add, Perm.mul_apply]
      have hstep : col (D.wiring (D.tildeMatch S ((D.evenGluePerm S ^ (i : ℤ)) x).val)) =
          col ((D.evenGluePerm S ^ (i : ℤ)) x).val := by rw [hw, hm]
      exact ih.trans hstep.symm
    | pred i ih =>
      have hsplit : (-(i : ℤ) - 1) = (-1 : ℤ) + (-(i : ℤ)) := by omega
      rw [hsplit, zpow_add, Perm.mul_apply, zpow_neg_one]
      have hstep : col (D.tildeMatch S (D.wiring ((D.evenGluePerm S ^ (-(i : ℤ))) x).val)) =
          col ((D.evenGluePerm S ^ (-(i : ℤ))) x).val := by rw [hm, hw]
      exact ih.trans hstep.symm
  let c_new : D.NewCircle S → Color := fun c =>
    Quotient.liftOn c.val (fun x => col x.val) (fun _ _ hxy => hconst_glue _ _ hxy)
  refine ⟨c_new, ?_, ?_⟩
  · funext h
    have hreduce : ∀ x : D.EvenHalfEdge, D.fullColor S bc₀ c_new x.val = col x.val := by
      intro x
      cases hq : D.evenGlueOrbitEquiv S (Quotient.mk (SameCycle.setoid (D.evenGluePerm S)) x) with
      | inl b =>
        have h1 : Quotient.mk (SameCycle.setoid (D.evenGluePerm S)) x =
            Quotient.mk (SameCycle.setoid (D.evenGluePerm S))
              ⟨.inl b.val, by rw [D.parity_boundary]; exact b.property⟩ := by
          have := congrArg (D.evenGlueOrbitEquiv S).symm hq
          simpa using this
        unfold fullColor
        simp only [x.property, ↓reduceDIte, hq]
        rw [← hbd b.val]
        exact (hconst_glue _ _ (Quotient.exact h1)).symm
      | inr c =>
        have h1 : Quotient.mk (SameCycle.setoid (D.evenGluePerm S)) x = c.val := by
          have := congrArg (D.evenGlueOrbitEquiv S).symm hq
          simpa using this
        rw [D.fullColor_newCircle S bc₀ c_new x c h1]
        dsimp [c_new]
        rw [← h1]
        rfl
    by_cases hp : D.parity h = false
    · exact hreduce ⟨h, hp⟩
    · have hpw : D.parity (D.wiring h) = false := by
        rw [D.parity_wiring]; cases h' : D.parity h <;> simp_all
      rw [← D.fullColor_wiring, ← hw h]
      exact hreduce ⟨D.wiring h, hpw⟩
  · intro c_new' hc'
    funext c
    obtain ⟨x, hx⟩ := Quotient.exists_rep c.val
    calc c_new' c = D.fullColor S bc₀ c_new' x.val :=
          (D.fullColor_newCircle S bc₀ c_new' x c hx).symm
      _ = col x.val := congrFun hc' x.val
      _ = c_new c := by dsimp [c_new]; rw [← hx]; rfl

/-! ### Target Components of Glued Half-Edges and Input Circles -/

/-- The component of `D.applySmoothing S` containing half-edge `h`: either an outer boundary
point `b : Fin (2 * k)` (when `h` lies on an arc meeting the outer boundary) or a closed circle
index `Fin (D.applySmoothing S).circles` (when `h` lies on a newly closed loop). -/
noncomputable def dotTarget (S : Fin n → BoundarySmoothing 2) (h : HalfEdge k n) :
    Fin (2 * k) ⊕ Fin (D.applySmoothing S).circles :=
  let x : D.EvenHalfEdge :=
    if hp : D.parity h = false then ⟨h, hp⟩
    else ⟨D.wiring h, by rw [D.parity_wiring]; cases h' : D.parity h <;> simp_all⟩
  match D.evenGlueOrbitEquiv S (Quotient.mk (SameCycle.setoid (D.evenGluePerm S)) x) with
  | .inl b => .inl b.val
  | .inr c => .inr ((D.circleIdxEquiv S).symm (.inr (.inr c)))

/-- The closed-circle index in `D.applySmoothing S` corresponding to closed circle `j` of input
disk `i`. -/
noncomputable def inputCircleTarget (S : Fin n → BoundarySmoothing 2)
    (i : Fin n) (j : Fin (S i).circles) : Fin (D.applySmoothing S).circles :=
  (D.circleIdxEquiv S).symm (.inl ⟨i, j⟩)

theorem inputCircleTarget_def (S : Fin n → BoundarySmoothing 2)
    (i : Fin n) (j : Fin (S i).circles) :
    D.inputCircleTarget S i j = (D.circleIdxEquiv S).symm (.inl ⟨i, j⟩) := by rfl

/-- Evaluating a glued colouring `C` of `D.applySmoothing S` on `D.dotTarget S h` agrees with
`D.fullColor` at `h`. -/
theorem fullColor_eq_dotTarget (S : Fin n → BoundarySmoothing 2)
    (C : (D.applySmoothing S).Coloring) (h : HalfEdge k n) :
    D.fullColor S C.bd (fun c => C.circ ((D.circleIdxEquiv S).symm (.inr (.inr c)))) h =
      match D.dotTarget S h with
      | .inl b => C.bd b
      | .inr j => C.circ j := by
  unfold fullColor dotTarget
  dsimp only
  cases D.evenGlueOrbitEquiv S
      (Quotient.mk (SameCycle.setoid (D.evenGluePerm S))
        (if hp : D.parity h = false then ⟨h, hp⟩
         else ⟨D.wiring h, by rw [D.parity_wiring]; cases h' : D.parity h <;> simp_all⟩)) <;>
    rfl

end PlanarDiagram

end Papers.arxiv_math_0606542
