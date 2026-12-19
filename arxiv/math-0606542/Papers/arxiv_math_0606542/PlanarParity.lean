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

public import Papers.arxiv_math_0606542.PlanarDiagram

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Permutation-Sign Parity Theorem for Planar Gluing

This module proves that the difference between the sum of local symmetric exponents and the global
glued symmetric exponent is always even (`PlanarDiagram.even_planar_symExp_diff`), using the
permutation-sign parity theorem on `EvenHalfEdgeAt`. This ensures planar composition in `Cob1`
stays inside the base ring `R` without requiring square roots of `±2`.
-/

public section

namespace Papers.arxiv_math_0606542

open Equiv Equiv.Perm TauCeti

namespace PlanarDiagram

variable {k n : ℕ} (D : PlanarDiagram k n)

/-! ### The Permutation-Sign Parity Theorem for Planar Gluing -/

/-- Decompose a circle colouring of `D.applySmoothing S` into input, diagram, and new circles. -/
noncomputable def splitCirc (S : Fin n → BoundarySmoothing 2)
    (circ : Fin (D.applySmoothing S).circles → Color) :
    (∀ i : Fin n, Fin (S i).circles → Color) ×
      (Fin D.closedCircles → Color) ×
      (D.NewCircle S → Color) :=
  (fun i j => circ ((D.circleIdxEquiv S).symm (.inl ⟨i, j⟩)),
   fun j => circ ((D.circleIdxEquiv S).symm (.inr (.inl j))),
   fun c => circ ((D.circleIdxEquiv S).symm (.inr (.inr c))))

theorem splitCirc_fst_eq_inputCircleTarget (S : Fin n → BoundarySmoothing 2)
    (circ : Fin (D.applySmoothing S).circles → Color) (i : Fin n) (j : Fin (S i).circles) :
    (D.splitCirc S circ).fst i j = circ (D.inputCircleTarget S i j) := by
  rw [D.inputCircleTarget_def]; rfl

theorem splitCirc_snd_fst_eq (S : Fin n → BoundarySmoothing 2)
    (circ : Fin (D.applySmoothing S).circles → Color) (j : Fin D.closedCircles) :
    (D.splitCirc S circ).snd.fst j = circ ((D.circleIdxEquiv S).symm (.inr (.inl j))) := by rfl

theorem splitCirc_snd_snd_eq (S : Fin n → BoundarySmoothing 2)
    (circ : Fin (D.applySmoothing S).circles → Color) (c : D.NewCircle S) :
    (D.splitCirc S circ).snd.snd c = circ ((D.circleIdxEquiv S).symm (.inr (.inr c))) := by rfl

/-- Reassemble input, diagram, and new circle colourings into a circle colouring of
`D.applySmoothing S`. -/
noncomputable def joinCirc (S : Fin n → BoundarySmoothing 2)
    (c_in : ∀ i : Fin n, Fin (S i).circles → Color)
    (c_D : Fin D.closedCircles → Color)
    (c_new : D.NewCircle S → Color) :
    Fin (D.applySmoothing S).circles → Color :=
  fun idx =>
    match D.circleIdxEquiv S idx with
    | .inl ⟨i, j⟩ => c_in i j
    | .inr (.inl j) => c_D j
    | .inr (.inr c) => c_new c

theorem splitCirc_joinCirc (S : Fin n → BoundarySmoothing 2)
    (c_in : ∀ i : Fin n, Fin (S i).circles → Color)
    (c_D : Fin D.closedCircles → Color)
    (c_new : D.NewCircle S → Color) :
    D.splitCirc S (D.joinCirc S c_in c_D c_new) = (c_in, c_D, c_new) := by
  ext <;> simp [splitCirc, joinCirc]

theorem joinCirc_splitCirc (S : Fin n → BoundarySmoothing 2)
    (circ : Fin (D.applySmoothing S).circles → Color) :
    D.joinCirc S (D.splitCirc S circ).fst (D.splitCirc S circ).snd.fst
      (D.splitCirc S circ).snd.snd = circ := by
  funext idx
  dsimp [joinCirc, splitCirc]
  cases h : D.circleIdxEquiv S idx with
  | inl p =>
    rcases p with ⟨i, j⟩
    dsimp only
    have := congrArg (D.circleIdxEquiv S).symm h
    simp only [Equiv.symm_apply_apply] at this
    rw [← this]
  | inr q =>
    cases q with
    | inl j =>
      dsimp only
      have := congrArg (D.circleIdxEquiv S).symm h
      simp only [Equiv.symm_apply_apply] at this
      rw [← this]
    | inr c =>
      dsimp only
      have := congrArg (D.circleIdxEquiv S).symm h
      simp only [Equiv.symm_apply_apply] at this
      rw [← this]

private theorem circCount_applySmoothing (S : Fin n → BoundarySmoothing 2)
    (circ : Fin (D.applySmoothing S).circles → Color) (κ : Color) :
    (D.applySmoothing S).circCount circ κ =
      (∑ i : Fin n, (S i).circCount ((D.splitCirc S circ).fst i) κ) +
      (Finset.univ.filter fun j : Fin D.closedCircles => (D.splitCirc S circ).snd.fst j = κ).card +
      (Finset.univ.filter fun c : D.NewCircle S => (D.splitCirc S circ).snd.snd c = κ).card := by
  classical
  let e := D.circleIdxEquiv S
  have h1 : (D.applySmoothing S).circCount circ κ =
      (Finset.univ.filter fun idx : D.CircleIdx S => circ (e.symm idx) = κ).card := by
    rw [BoundarySmoothing.circCount_def]
    refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simpa [e] using hi
    · intro i₁ _ i₂ _ heq; exact e.injective heq
    · intro idx hidx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
      exact ⟨e.symm idx, by simp [hidx], e.apply_symm_apply idx⟩
  rw [h1, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hsig :
      (∑ p : Σ i : Fin n, Fin (S i).circles,
          if circ (e.symm (.inl p)) = κ then 1 else 0) =
        ∑ i : Fin n, (S i).circCount ((D.splitCirc S circ).fst i) κ := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [BoundarySmoothing.circCount_def, Finset.card_filter]
    rfl
  rw [hsig, ← Finset.card_filter, ← Finset.card_filter, add_assoc]
  rfl

/-- Even half-edges coloured `κ` under an invariant colouring `col`. -/
private abbrev EvenHalfEdgeAt (col : HalfEdge k n → Color) (κ : Color) : Type :=
  { h : HalfEdge k n // D.parity h = false ∧ col h = κ }

private noncomputable def evenGluePermAt (S : Fin n → BoundarySmoothing 2)
    (col : HalfEdge k n → Color)
    (hw : ∀ h, col (D.wiring h) = col h)
    (hm : ∀ h, col (D.tildeMatch S h) = col h) (κ : Color) :
    Perm (D.EvenHalfEdgeAt col κ) where
  toFun x :=
    ⟨D.wiring (D.tildeMatch S x.val),
      ⟨by rw [D.parity_wiring, D.parity_tildeMatch, x.property.left]; rfl,
       by rw [hw, hm, x.property.right]⟩⟩
  invFun x :=
    ⟨D.tildeMatch S (D.wiring x.val),
      ⟨by rw [D.parity_tildeMatch, D.parity_wiring, x.property.left]; rfl,
       by rw [hm, hw, x.property.right]⟩⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp

/-- `fullColor` is constant along orbits of `evenGluePerm`. -/
private theorem pp_fullColor_const_sameCycle (S : Fin n → BoundarySmoothing 2)
    (bc₀ : Fin (2 * k) → Color) (c_new : D.NewCircle S → Color)
    {x y : D.EvenHalfEdge} (hxy : (D.evenGluePerm S).SameCycle x y) :
    D.fullColor S bc₀ c_new x.val = D.fullColor S bc₀ c_new y.val := by
  rcases hxy with ⟨r, hr⟩
  rw [← hr]
  suffices h : ∀ r : ℤ,
      D.fullColor S bc₀ c_new x.val = D.fullColor S bc₀ c_new ((D.evenGluePerm S ^ r) x).val from
    h r
  intro r
  induction r using Int.induction_on with
  | zero => rfl
  | succ i ih =>
    rw [add_comm (i : ℤ) 1, zpow_one_add, Perm.mul_apply, evenGluePerm_apply]
    exact ih.trans (by rw [D.fullColor_wiring, D.fullColor_tildeMatch])
  | pred i ih =>
    have hsplit : (-(i : ℤ) - 1) = (-1 : ℤ) + (-(i : ℤ)) := by omega
    rw [hsplit, zpow_add, Perm.mul_apply, zpow_neg_one, evenGluePerm_symm_apply]
    exact ih.trans (by rw [D.fullColor_tildeMatch, D.fullColor_wiring])

/-- Descended colour of an `evenGluePerm`-orbit under `fullColor`. -/
private noncomputable def pp_orbitColor (S : Fin n → BoundarySmoothing 2)
    (bc₀ : Fin (2 * k) → Color) (c_new : D.NewCircle S → Color) :
    Quotient (SameCycle.setoid (D.evenGluePerm S)) → Color :=
  Quotient.lift (fun x => D.fullColor S bc₀ c_new x.val)
    (fun _ _ h => D.pp_fullColor_const_sameCycle S bc₀ c_new h)

/-- Orbits of `evenGluePermAt` at colour `κ` correspond bijectively to `evenGluePerm`-orbits
of colour `κ`. -/
private noncomputable def pp_evenGluePermAtOrbitEquiv (S : Fin n → BoundarySmoothing 2)
    (bc₀ : Fin (2 * k) → Color) (c_new : D.NewCircle S → Color) (κ : Color) :
    Quotient (SameCycle.setoid (D.evenGluePermAt S (D.fullColor S bc₀ c_new)
      (D.fullColor_wiring S bc₀ c_new) (D.fullColor_tildeMatch S bc₀ c_new) κ)) ≃
      { q : Quotient (SameCycle.setoid (D.evenGluePerm S)) //
        D.pp_orbitColor S bc₀ c_new q = κ } := by
  let col := D.fullColor S bc₀ c_new
  let τ := D.evenGluePermAt S col (D.fullColor_wiring S bc₀ c_new)
    (D.fullColor_tildeMatch S bc₀ c_new) κ
  have hpow : ∀ (x : D.EvenHalfEdgeAt col κ) (m : ℤ),
      ((τ ^ m) x).val = ((D.evenGluePerm S ^ m) ⟨x.val, x.property.left⟩).val := by
    intro x m
    induction m using Int.induction_on with
    | zero => rfl
    | succ i ih =>
      rw [add_comm (i : ℤ) 1, zpow_one_add, zpow_one_add, Perm.mul_apply, Perm.mul_apply,
        evenGluePerm_apply]
      exact congrArg (fun h => D.wiring (D.tildeMatch S h)) ih
    | pred i ih =>
      have hsplit : (-(i : ℤ) - 1) = (-1 : ℤ) + (-(i : ℤ)) := by omega
      rw [hsplit, zpow_add, zpow_add, Perm.mul_apply, Perm.mul_apply, zpow_neg_one, zpow_neg_one,
        evenGluePerm_symm_apply]
      exact congrArg (fun h => D.tildeMatch S (D.wiring h)) ih
  have hsc_iff : ∀ x y : D.EvenHalfEdgeAt col κ,
      τ.SameCycle x y ↔
        (D.evenGluePerm S).SameCycle ⟨x.val, x.property.left⟩ ⟨y.val, y.property.left⟩ := by
    intro x y
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨r, ?_⟩
      ext
      rw [← hpow x r, hr]
    · rintro ⟨r, hr⟩
      refine ⟨r, ?_⟩
      ext
      rw [hpow x r, hr]
  exact Equiv.ofBijective
    (Quotient.lift
      (fun x => ⟨Quotient.mk (SameCycle.setoid (D.evenGluePerm S)) ⟨x.val, x.property.left⟩,
        x.property.right⟩)
      (fun x y hxy => Subtype.ext (Quotient.sound ((hsc_iff x y).mp hxy))))
    ⟨by
      intro q₁ q₂ heq
      obtain ⟨x₁, rfl⟩ := Quotient.exists_rep q₁
      obtain ⟨x₂, rfl⟩ := Quotient.exists_rep q₂
      exact Quotient.sound ((hsc_iff x₁ x₂).mpr (Quotient.exact (congrArg Subtype.val heq))),
     by
      rintro ⟨q, hq⟩
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      exact ⟨Quotient.mk (SameCycle.setoid τ) ⟨x.val, x.property, hq⟩, rfl⟩⟩

/-- `evenGluePerm`-orbits of colour `κ` split into `κ`-coloured even outer points and `κ`-coloured
new circles. -/
private noncomputable def pp_orbitColorFiberEquiv (S : Fin n → BoundarySmoothing 2)
    (bc₀ : Fin (2 * k) → Color) (hbd₀ : (D.applySmoothing S).CompatBoundary bc₀)
    (c_new : D.NewCircle S → Color) (κ : Color) :
    { q : Quotient (SameCycle.setoid (D.evenGluePerm S)) //
      D.pp_orbitColor S bc₀ c_new q = κ } ≃
      EvenPt k bc₀ κ ⊕ { c : D.NewCircle S // c_new c = κ } where
  toFun := fun ⟨q, hq⟩ =>
    match h : D.evenGlueOrbitEquiv S q with
    | .inl b => .inl ⟨b.val, b.property, by
        have h1 : q = Quotient.mk (SameCycle.setoid (D.evenGluePerm S))
            ⟨.inl b.val, by rw [D.parity_boundary]; exact b.property⟩ := by
          have := congrArg (D.evenGlueOrbitEquiv S).symm h
          simpa using this
        rw [h1] at hq
        simpa [pp_orbitColor, D.fullColor_inl S hbd₀] using hq⟩
    | .inr c => .inr ⟨c, by
        have h1 : q = c.val := by
          have := congrArg (D.evenGlueOrbitEquiv S).symm h
          simpa using this
        obtain ⟨x, hx⟩ := Quotient.exists_rep c.val
        rw [h1, ← hx] at hq
        have hfc := D.fullColor_newCircle S bc₀ c_new x c hx
        simpa [pp_orbitColor, hfc] using hq⟩
  invFun := fun
    | .inl b =>
      ⟨Quotient.mk (SameCycle.setoid (D.evenGluePerm S))
          ⟨.inl b.val, by rw [D.parity_boundary]; exact b.property.left⟩,
       by simpa [pp_orbitColor, D.fullColor_inl S hbd₀] using b.property.right⟩
    | .inr c =>
      ⟨c.val.val, by
        obtain ⟨x, hx⟩ := Quotient.exists_rep c.val.val
        rw [← hx]
        have hfc := D.fullColor_newCircle S bc₀ c_new x c.val hx
        simpa [pp_orbitColor, hfc] using c.property⟩
  left_inv := fun ⟨q, hq⟩ => by
    apply Subtype.ext
    dsimp only
    split
    · rename_i b h
      split at h
      · rename_i b' hb'
        cases h
        have h1 := congrArg (D.evenGlueOrbitEquiv S).symm hb'
        simpa using h1.symm
      · cases h
    · rename_i c h
      split at h
      · cases h
      · rename_i c' hc'
        cases h
        have h1 := congrArg (D.evenGlueOrbitEquiv S).symm hc'
        simpa using h1.symm
  right_inv := fun x => by
    rcases x with b | c
    · dsimp only
      have heq : D.evenGlueOrbitEquiv S
          (Quotient.mk (SameCycle.setoid (D.evenGluePerm S))
            ⟨.inl b.val, by rw [D.parity_boundary]; exact b.property.left⟩) =
          .inl ⟨b.val, b.property.left⟩ := by
        have := (D.evenGlueOrbitEquiv S).apply_symm_apply (.inl ⟨b.val, b.property.left⟩)
        simpa using this
      split
      · rename_i b' hb'
        rw [heq] at hb'
        cases hb'
        rfl
      · rename_i c' hc'
        rw [heq] at hc'
        cases hc'
    · dsimp only
      have heq : D.evenGlueOrbitEquiv S c.val.val = .inr c.val := by
        have := (D.evenGlueOrbitEquiv S).apply_symm_apply (.inr c.val)
        simpa using this
      split
      · rename_i b' hb'
        rw [heq] at hb'
        cases hb'
      · rename_i c' hc'
        rw [heq] at hc'
        cases hc'
        rfl

private theorem orbitCount_evenGluePermAt (S : Fin n → BoundarySmoothing 2)
    (bc₀ : Fin (2 * k) → Color) (hbd₀ : (D.applySmoothing S).CompatBoundary bc₀)
    (c_new : D.NewCircle S → Color) (κ : Color) :
    orbitCount (D.evenGluePermAt S (D.fullColor S bc₀ c_new)
      (D.fullColor_wiring S bc₀ c_new) (D.fullColor_tildeMatch S bc₀ c_new) κ) =
      Fintype.card (EvenPt k bc₀ κ) +
      (Finset.univ.filter fun c : D.NewCircle S => c_new c = κ).card := by
  classical
  let e := (D.pp_evenGluePermAtOrbitEquiv S bc₀ c_new κ).trans
    (D.pp_orbitColorFiberEquiv S bc₀ hbd₀ c_new κ)
  rw [orbitCount_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sum]
  congr 1
  exact Fintype.card_subtype _

/-- Even half-edges at crossing `i` coloured `κ` under `col` have the same cardinality as
`EvenPt 2 innerBc κ`, and the induced `(S' i * S i)` permutation has the same orbit count as
`loopPerm (S i) (S' i) innerBc κ`. -/
private theorem crossing_even_card_and_orbitCount (S S' : Fin n → BoundarySmoothing 2)
    (col : HalfEdge k n → Color)
    (hm : ∀ h, col (D.tildeMatch S h) = col h)
    (hm' : ∀ h, col (D.tildeMatch S' h) = col h)
    (i : Fin n) (κ : Color) :
    let innerBc : Fin 4 → Color := fun s => col (.inr (i, s))
    let hbd : (S i).CompatBoundary innerBc := fun s => by
      simpa [innerBc, tildeMatch_inr] using hm (.inr (i, s))
    let hbd' : (S' i).CompatBoundary innerBc := fun s => by
      simpa [innerBc, tildeMatch_inr] using hm' (.inr (i, s))
    let X := { s : Fin 4 // D.parity (.inr (i, s)) = false ∧ innerBc s = κ }
    let σ : Perm X :=
      { toFun := fun x =>
          ⟨(S' i).matching ((S i).matching x.val),
            ⟨by rw [D.parity_crossing_matching (S' i), D.parity_crossing_matching (S i),
                  x.property.left]
                rfl,
             by rw [hbd', hbd, x.property.right]⟩⟩
        invFun := fun x =>
          ⟨(S i).matching ((S' i).matching x.val),
            ⟨by rw [D.parity_crossing_matching (S i), D.parity_crossing_matching (S' i),
                  x.property.left]
                rfl,
             by rw [hbd, hbd', x.property.right]⟩⟩
        left_inv := fun x => Subtype.ext (by
          dsimp only; rw [(S' i).matching_inv, (S i).matching_inv])
        right_inv := fun x => Subtype.ext (by
          dsimp only; rw [(S i).matching_inv, (S' i).matching_inv]) }
    Fintype.card X = Fintype.card (EvenPt 2 innerBc κ) ∧
      orbitCount σ = orbitCount (loopPerm (S i) (S' i) innerBc hbd hbd' κ) := by
  intro innerBc hbd hbd' X σ
  have h1 : D.parity (.inr (i, 1)) = !D.parity (.inr (i, 0)) := D.parity_crossing_succ i 0
  have h2 : D.parity (.inr (i, 2)) = !D.parity (.inr (i, 1)) := D.parity_crossing_succ i 1
  have h3 : D.parity (.inr (i, 3)) = !D.parity (.inr (i, 2)) := D.parity_crossing_succ i 2
  cases hp0 : D.parity (.inr (i, 0))
  · -- Same parity as `boundaryParity` on `Fin 4`!
    have hpar_eq : ∀ s : Fin (2 * 2), D.parity (.inr (i, s)) = boundaryParity s := by
      intro s; fin_cases s <;> simp_all [boundaryParity]
    let e : X ≃ EvenPt 2 innerBc κ :=
      { toFun := fun x => ⟨x.val, by rw [← hpar_eq]; exact x.property.left, x.property.right⟩
        invFun := fun x => ⟨x.val, by rw [hpar_eq]; exact x.property.left, x.property.right⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine ⟨Fintype.card_congr e, ?_⟩
    have hconj : loopPerm (S i) (S' i) innerBc hbd hbd' κ = e.permCongr σ := by
      ext x
      simp [e, σ, Equiv.permCongr_apply]
    rw [hconj, orbitCount_def, orbitCount_def]
    refine Nat.card_congr (Quotient.congr e fun a b => ?_)
    exact (Equiv.Perm.sameCycle_permCongr (e := e) (σ := σ)).symm
  · -- Opposite parity to `boundaryParity` on `Fin 4`; conjugate via `(S i).matching`!
    have hpar_eq : ∀ s : Fin (2 * 2), D.parity (.inr (i, s)) = !boundaryParity s := by
      intro s; fin_cases s <;> simp_all [boundaryParity]
    let e : X ≃ EvenPt 2 innerBc κ :=
      { toFun := fun x =>
          ⟨(S i).matching x.val,
            ⟨by rw [(S i).matching_parity]
                have := x.property.left
                rw [hpar_eq] at this
                exact this,
             by rw [hbd]; exact x.property.right⟩⟩
        invFun := fun x =>
          ⟨(S i).matching x.val,
            ⟨by rw [hpar_eq, (S i).matching_parity, x.property.left]; rfl,
             by rw [hbd]; exact x.property.right⟩⟩
        left_inv := fun x => Subtype.ext ((S i).matching_inv x.val)
        right_inv := fun x => Subtype.ext ((S i).matching_inv x.val) }
    refine ⟨Fintype.card_congr e, ?_⟩
    -- Under `e`, `σ` conjugates to `(loopPerm (S i) (S' i))⁻¹`!
    have hconj : (loopPerm (S i) (S' i) innerBc hbd hbd' κ)⁻¹ = e.permCongr σ := by
      ext x
      have hinv_lp : ((loopPerm (S i) (S' i) innerBc hbd hbd' κ)⁻¹ x).val =
          (S i).matching ((S' i).matching x.val) := by
        have h' := congrArg Subtype.val
          ((loopPerm (S i) (S' i) innerBc hbd hbd' κ).apply_symm_apply x)
        rw [loopPerm_apply] at h'
        have h'' := congrArg (fun t => (S i).matching ((S' i).matching t)) h'
        simpa [(S i).matching_inv, (S' i).matching_inv] using h''
      rw [hinv_lp]
      simp [e, σ, Equiv.permCongr_apply, (S i).matching_inv]
    have hinv_orb : orbitCount (loopPerm (S i) (S' i) innerBc hbd hbd' κ)⁻¹ =
        orbitCount (loopPerm (S i) (S' i) innerBc hbd hbd' κ) := by
      rw [orbitCount_def, orbitCount_def]
      refine Nat.card_congr (Quotient.congr (Equiv.refl _) fun a b => ?_)
      constructor <;> rintro ⟨m, hm⟩ <;> exact ⟨-m, by simpa using hm⟩
    rw [← hinv_orb, hconj, orbitCount_def, orbitCount_def]
    refine Nat.card_congr (Quotient.congr e fun a b => ?_)
    exact (Equiv.Perm.sameCycle_permCongr (e := e) (σ := σ)).symm

/-- Orbit count of a direct-sum permutation equals the sum of orbit counts. -/
private theorem pp_orbitCount_sumCongr {α β : Type*} [Finite α] [Finite β]
    (σ₁ : Perm α) (σ₂ : Perm β) :
    orbitCount (Perm.sumCongr σ₁ σ₂) = orbitCount σ₁ + orbitCount σ₂ := by
  have hpow : ∀ m : ℤ, ∀ a : α, (Perm.sumCongr σ₁ σ₂ ^ m) (.inl a) = .inl ((σ₁ ^ m) a) := by
    intro m a
    induction m using Int.induction_on with
    | zero => rfl
    | succ j ih =>
      rw [add_comm (j : ℤ) 1, zpow_one_add, zpow_one_add, Perm.mul_apply, Perm.mul_apply, ih]; rfl
    | pred j ih =>
      have hs : (-(j : ℤ) - 1) = (-1 : ℤ) + (-(j : ℤ)) := by omega
      rw [hs, zpow_add, zpow_add, Perm.mul_apply, Perm.mul_apply, zpow_neg_one, zpow_neg_one, ih]
      rfl
  have hpow' : ∀ m : ℤ, ∀ b : β, (Perm.sumCongr σ₁ σ₂ ^ m) (.inr b) = .inr ((σ₂ ^ m) b) := by
    intro m b
    induction m using Int.induction_on with
    | zero => rfl
    | succ j ih =>
      rw [add_comm (j : ℤ) 1, zpow_one_add, zpow_one_add, Perm.mul_apply, Perm.mul_apply, ih]; rfl
    | pred j ih =>
      have hs : (-(j : ℤ) - 1) = (-1 : ℤ) + (-(j : ℤ)) := by omega
      rw [hs, zpow_add, zpow_add, Perm.mul_apply, Perm.mul_apply, zpow_neg_one, zpow_neg_one, ih]
      rfl
  rw [orbitCount_def, orbitCount_def, orbitCount_def, ← Nat.card_sum]
  refine Nat.card_congr (Equiv.ofBijective
    (Quotient.lift
      (fun x => match x with
        | .inl a => .inl (Quotient.mk (SameCycle.setoid σ₁) a)
        | .inr b => .inr (Quotient.mk (SameCycle.setoid σ₂) b))
      (by
        intro x y ⟨r, hr⟩
        cases x with
        | inl a =>
          rw [hpow r a] at hr
          cases y with
          | inl a' => exact congrArg Sum.inl (Quotient.sound ⟨r, Sum.inl.inj hr⟩)
          | inr b' => exact absurd hr (by simp)
        | inr b =>
          rw [hpow' r b] at hr
          cases y with
          | inl a' => exact absurd hr (by simp)
          | inr b' => exact congrArg Sum.inr (Quotient.sound ⟨r, Sum.inr.inj hr⟩)))
    ⟨by
      intro q₁ q₂ heq
      obtain ⟨x₁, rfl⟩ := Quotient.exists_rep q₁
      obtain ⟨x₂, rfl⟩ := Quotient.exists_rep q₂
      cases x₁ with
      | inl a₁ =>
        cases x₂ with
        | inl a₂ =>
          obtain ⟨r, hr⟩ := Quotient.exact (Sum.inl.inj heq)
          exact Quotient.sound ⟨r, by rw [hpow r a₁, hr]⟩
        | inr b₂ => exact absurd heq (by simp)
      | inr b₁ =>
        cases x₂ with
        | inl a₂ => exact absurd heq (by simp)
        | inr b₂ =>
          obtain ⟨r, hr⟩ := Quotient.exact (Sum.inr.inj heq)
          exact Quotient.sound ⟨r, by rw [hpow' r b₁, hr]⟩,
     by
      intro y
      rcases y with q | q
      · obtain ⟨a, rfl⟩ := Quotient.exists_rep q
        exact ⟨Quotient.mk _ (.inl a), rfl⟩
      · obtain ⟨b, rfl⟩ := Quotient.exists_rep q
        exact ⟨Quotient.mk _ (.inr b), rfl⟩⟩)

/-- Orbit count of a fiberwise sigma permutation equals the sum of fiber orbit counts. -/
private theorem pp_orbitCount_sigma {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Finite (α i)] (σ_in : ∀ i, Perm (α i)) :
    let σ_sig : Perm (Σ i : ι, α i) :=
      { toFun := fun p => ⟨p.fst, σ_in p.fst p.snd⟩
        invFun := fun p => ⟨p.fst, (σ_in p.fst)⁻¹ p.snd⟩
        left_inv := fun ⟨_, _⟩ => by simp
        right_inv := fun ⟨_, _⟩ => by simp }
    orbitCount σ_sig = ∑ i : ι, orbitCount (σ_in i) := by
  classical
  have : ∀ i, Fintype (α i) := fun i => Fintype.ofFinite (α i)
  intro σ_sig
  rw [orbitCount_def]
  have hpow_sig : ∀ (m : ℤ) (i : ι) (a : α i), (σ_sig ^ m) ⟨i, a⟩ = ⟨i, (σ_in i ^ m) a⟩ := by
    intro m i a
    induction m using Int.induction_on with
    | zero => rfl
    | succ j ih =>
      rw [add_comm (j : ℤ) 1, zpow_one_add, zpow_one_add, Perm.mul_apply, Perm.mul_apply, ih]; rfl
    | pred j ih =>
      have hs : (-(j : ℤ) - 1) = (-1 : ℤ) + (-(j : ℤ)) := by omega
      rw [hs, zpow_add, zpow_add, Perm.mul_apply, Perm.mul_apply, zpow_neg_one, zpow_neg_one, ih]
      rfl
  have heq_card : Nat.card (Quotient (SameCycle.setoid σ_sig)) =
      Nat.card (Σ i : ι, Quotient (SameCycle.setoid (σ_in i))) := by
    refine Nat.card_congr (Equiv.ofBijective
      (Quotient.lift
        (fun p => ⟨p.fst, Quotient.mk (SameCycle.setoid (σ_in p.fst)) p.snd⟩)
        (by
          rintro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ ⟨r, hr⟩
          rw [hpow_sig r i₁ a₁] at hr
          cases hr
          exact Sigma.ext rfl (heq_of_eq (Quotient.sound ⟨r, rfl⟩))))
      ⟨by
        intro q₁ q₂ heq
        obtain ⟨⟨i₁, a₁⟩, rfl⟩ := Quotient.exists_rep q₁
        obtain ⟨⟨i₂, a₂⟩, rfl⟩ := Quotient.exists_rep q₂
        have hi : i₁ = i₂ := congrArg Sigma.fst heq
        subst hi
        have hq : Quotient.mk (SameCycle.setoid (σ_in i₁)) a₁ =
            Quotient.mk (SameCycle.setoid (σ_in i₁)) a₂ := eq_of_heq (Sigma.mk.inj heq).right
        obtain ⟨r, hr⟩ := Quotient.exact hq
        exact Quotient.sound ⟨r, by rw [hpow_sig r i₁ a₁, hr]⟩,
       by
        rintro ⟨i, q⟩
        obtain ⟨a, rfl⟩ := Quotient.exists_rep q
        exact ⟨Quotient.mk _ ⟨i, a⟩, rfl⟩⟩)
  rw [heq_card, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [orbitCount_def, Nat.card_eq_fintype_card]

/-- Parity relation
`card - orbitCount (τ₂⁻¹ * τ₁) ≡ (card - orbitCount τ₂) + (card - orbitCount τ₁)` modulo `2`,
derived from `Perm.sign_eq_neg_one_pow_card_sub_orbitCount`. -/
private theorem pp_card_sub_orbitCount_mod_two_mul {α : Type*} [Fintype α]
    (τ₁ τ₂ : Perm α) :
    (Fintype.card α - orbitCount (τ₂⁻¹ * τ₁)) % 2 =
      ((Fintype.card α - orbitCount τ₂) + (Fintype.card α - orbitCount τ₁)) % 2 := by
  classical
  have hsign : Equiv.Perm.sign (τ₂⁻¹ * τ₁) = Equiv.Perm.sign τ₂ * Equiv.Perm.sign τ₁ := by
    simp [map_mul]
  rw [Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount,
    Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount,
    Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount, ← pow_add] at hsign
  have hab : ((-1 : ℤ) ^ (Fintype.card α - orbitCount (τ₂⁻¹ * τ₁))) =
      (-1 : ℤ) ^ ((Fintype.card α - orbitCount τ₂) + (Fintype.card α - orbitCount τ₁)) := by
    simpa using congrArg Units.val hsign
  have ha' := neg_one_pow_eq_pow_mod_two (R := ℤ) (n := Fintype.card α - orbitCount (τ₂⁻¹ * τ₁))
  have hb' := neg_one_pow_eq_pow_mod_two (R := ℤ)
    (n := (Fintype.card α - orbitCount τ₂) + (Fintype.card α - orbitCount τ₁))
  rw [ha', hb'] at hab
  rcases Nat.mod_two_eq_zero_or_one (Fintype.card α - orbitCount (τ₂⁻¹ * τ₁)) with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one
      ((Fintype.card α - orbitCount τ₂) + (Fintype.card α - orbitCount τ₁)) with hb | hb
  · omega
  · rw [ha, hb] at hab; norm_num at hab
  · rw [ha, hb] at hab; norm_num at hab
  · omega

/-- Decompose `Fintype.card (EvenHalfEdgeAt col κ)` and `orbitCount (τ₂⁻¹ * τ₁)` into outer
boundary and crossing contributions. -/
private theorem pp_evenHalfEdgeAt_card_and_orbitCount (S S' : Fin n → BoundarySmoothing 2)
    (bc₀ : Fin (2 * k) → Color)
    (hbd₀ : (D.applySmoothing S).CompatBoundary bc₀)
    (hbd₀' : (D.applySmoothing S').CompatBoundary bc₀)
    (c_new : D.NewCircle S → Color)
    (hm' : ∀ h, D.fullColor S bc₀ c_new (D.tildeMatch S' h) = D.fullColor S bc₀ c_new h)
    (κ : Color) :
    let col := D.fullColor S bc₀ c_new
    let innerBc := fun i s => col (.inr (i, s))
    let hw := D.fullColor_wiring S bc₀ c_new
    let hm := D.fullColor_tildeMatch S bc₀ c_new
    let hbd_in' : ∀ i : Fin n, (S' i).CompatBoundary (innerBc i) := fun i s => by
      simpa [innerBc, tildeMatch_inr] using hm' (.inr (i, s))
    let σ := (D.evenGluePermAt S' col hw hm' κ)⁻¹ * D.evenGluePermAt S col hw hm κ
    Fintype.card (D.EvenHalfEdgeAt col κ) =
      Fintype.card (EvenPt k bc₀ κ) + ∑ i : Fin n, Fintype.card (EvenPt 2 (innerBc i) κ) ∧
    orbitCount σ =
      orbitCount (loopPerm (D.applySmoothing S) (D.applySmoothing S') bc₀ hbd₀ hbd₀' κ) +
      ∑ i : Fin n, orbitCount (loopPerm (S i) (S' i) (innerBc i)
        (D.fullColor_compat_inner S bc₀ c_new i) (hbd_in' i) κ) := by
  classical
  intro col innerBc hw hm hbd_in' σ
  let X (i : Fin n) := { s : Fin 4 // D.parity (.inr (i, s)) = false ∧ innerBc i s = κ }
  let eSplit : D.EvenHalfEdgeAt col κ ≃ EvenPt k bc₀ κ ⊕ (Σ i : Fin n, X i) :=
    { toFun := fun
        | ⟨.inl b, hp, hc⟩ => .inl ⟨b, by rwa [← D.parity_boundary],
            (D.fullColor_inl S hbd₀ c_new b).symm.trans hc⟩
        | ⟨.inr (i, s), hp, hc⟩ => .inr ⟨i, ⟨s, hp, hc⟩⟩
      invFun := fun
        | .inl ⟨b, hp, hc⟩ => ⟨.inl b, by rw [D.parity_boundary]; exact hp,
            (D.fullColor_inl S hbd₀ c_new b).trans hc⟩
        | .inr ⟨i, ⟨s, hp, hc⟩⟩ => ⟨.inr (i, s), hp, hc⟩
      left_inv := fun ⟨h, _, _⟩ => by cases h <;> rfl
      right_inv := fun x => by rcases x with ⟨_, _, _⟩ | ⟨_, ⟨_, _, _⟩⟩ <;> rfl }
  have hcard_total : Fintype.card (D.EvenHalfEdgeAt col κ) =
      Fintype.card (EvenPt k bc₀ κ) + ∑ i : Fin n, Fintype.card (EvenPt 2 (innerBc i) κ) := by
    rw [Fintype.card_congr eSplit, Fintype.card_sum, Fintype.card_sigma]
    congr 1
    exact Finset.sum_congr rfl fun i _ =>
      (D.crossing_even_card_and_orbitCount S S' col hm hm' i κ).left
  let σ_out : Perm (EvenPt k bc₀ κ) :=
    loopPerm (D.applySmoothing S) (D.applySmoothing S') bc₀ hbd₀ hbd₀' κ
  let σ_in (i : Fin n) : Perm (X i) :=
    { toFun := fun x =>
        ⟨(S' i).matching ((S i).matching x.val),
          ⟨by rw [D.parity_crossing_matching (S' i), D.parity_crossing_matching (S i),
                x.property.left]; rfl,
           by
            rw [hbd_in' i]
            exact (D.fullColor_compat_inner S bc₀ c_new i x.val).trans x.property.right⟩⟩
      invFun := fun x =>
        ⟨(S i).matching ((S' i).matching x.val),
          ⟨by rw [D.parity_crossing_matching (S i), D.parity_crossing_matching (S' i),
                x.property.left]; rfl,
           by
            exact (D.fullColor_compat_inner S bc₀ c_new i ((S' i).matching x.val)).trans
              ((hbd_in' i x.val).trans x.property.right)⟩⟩
      left_inv := fun x => Subtype.ext (by
        dsimp only; rw [(S' i).matching_inv, (S i).matching_inv])
      right_inv := fun x => Subtype.ext (by
        dsimp only; rw [(S i).matching_inv, (S' i).matching_inv]) }
  let σ_sig : Perm (Σ i : Fin n, X i) :=
    { toFun := fun p => ⟨p.fst, σ_in p.fst p.snd⟩
      invFun := fun p => ⟨p.fst, (σ_in p.fst)⁻¹ p.snd⟩
      left_inv := fun ⟨_, _⟩ => by simp
      right_inv := fun ⟨_, _⟩ => by simp }
  have hσ_conj : eSplit.permCongr σ = Perm.sumCongr σ_out σ_sig := by
    ext x
    have hσ_val : ∀ y : D.EvenHalfEdgeAt col κ,
        (σ y).val = D.tildeMatch S' (D.tildeMatch S y.val) := by
      intro y
      simp only [σ, Perm.mul_apply, Perm.inv_def, evenGluePermAt, Equiv.coe_fn_symm_mk,
        Equiv.coe_fn_mk, D.wiring_wiring]
    rcases x with ⟨b, hp, hc⟩ | ⟨i, ⟨s, hp, hc⟩⟩
    · have hv : (σ (eSplit.symm (.inl ⟨b, hp, hc⟩))).val =
          .inl (D.outerPartner S' (D.outerPartner S b)) := by
        rw [hσ_val]; simp [eSplit, tildeMatch_inl]
      cases hσ : σ (eSplit.symm (.inl ⟨b, hp, hc⟩)) with
      | mk h hh =>
        rw [hσ] at hv
        dsimp only at hv
        subst hv
        simp only [Equiv.permCongr_apply, hσ, Perm.sumCongr_apply, Sum.map_inl]
        apply congrArg Sum.inl
        apply Subtype.ext
        simp [σ_out]
    · have hv : (σ (eSplit.symm (.inr ⟨i, ⟨s, hp, hc⟩⟩))).val =
          .inr (i, (S' i).matching ((S i).matching s)) := by
        rw [hσ_val]; simp [eSplit, tildeMatch_inr]
      cases hσ : σ (eSplit.symm (.inr ⟨i, ⟨s, hp, hc⟩⟩)) with
      | mk h hh =>
        rw [hσ] at hv
        dsimp only at hv
        subst hv
        simp only [Equiv.permCongr_apply, hσ, Perm.sumCongr_apply, Sum.map_inr]
        rfl
  refine ⟨hcard_total, ?_⟩
  have h1 : orbitCount σ = orbitCount (eSplit.permCongr σ) := by
    rw [orbitCount_def, orbitCount_def]
    refine Nat.card_congr (Quotient.congr eSplit fun _ _ => ?_)
    exact (Equiv.Perm.sameCycle_permCongr (e := eSplit) (σ := σ)).symm
  rw [h1, hσ_conj, pp_orbitCount_sumCongr, pp_orbitCount_sigma σ_in]
  congr 1
  exact Finset.sum_congr rfl fun i _ =>
    (D.crossing_even_card_and_orbitCount S S' col hm hm' i κ).right

/-- Key parity theorem: for any planar gluing `D`,
`∑ i, symExp (S i) (S' i) κ - symExp (D(S)) (D(S')) κ` is ALWAYS even! -/
theorem even_planar_symExp_diff (S S' : Fin n → BoundarySmoothing 2)
    (bc₀ : Fin (2 * k) → Color)
    (hbd₀ : (D.applySmoothing S).CompatBoundary bc₀)
    (hbd₀' : (D.applySmoothing S').CompatBoundary bc₀)
    (circ₀ : Fin (D.applySmoothing S).circles → Color)
    (circ₀' : Fin (D.applySmoothing S').circles → Color)
    (hcol_eq : D.fullColor S bc₀ (D.splitCirc S circ₀).snd.snd =
      D.fullColor S' bc₀ (D.splitCirc S' circ₀').snd.snd)
    (hD_eq : (D.splitCirc S circ₀).snd.fst = (D.splitCirc S' circ₀').snd.fst)
    (κ : Color) :
    let col := D.fullColor S bc₀ (D.splitCirc S circ₀).snd.snd
    let innerBc := fun i s => col (.inr (i, s))
    Even ((∑ i : Fin n, symExp (S i) (S' i) (innerBc i)
        (D.fullColor_compat_inner S bc₀ _ i)
        (by
          intro s
          dsimp only [innerBc, col]
          rw [hcol_eq]
          simpa [tildeMatch_inr] using D.fullColor_tildeMatch S' bc₀ _ (.inr (i, s)))
        ((D.splitCirc S circ₀).fst i) ((D.splitCirc S' circ₀').fst i) κ) -
      symExp (D.applySmoothing S) (D.applySmoothing S') bc₀ hbd₀ hbd₀' circ₀ circ₀' κ) := by
  classical
  intro col innerBc
  have hw : ∀ h, col (D.wiring h) = col h := D.fullColor_wiring S bc₀ _
  have hm : ∀ h, col (D.tildeMatch S h) = col h := D.fullColor_tildeMatch S bc₀ _
  have hm' : ∀ h, col (D.tildeMatch S' h) = col h := fun h => by
    dsimp only [col]; rw [hcol_eq]; exact D.fullColor_tildeMatch S' bc₀ _ h
  let τ₁ := D.evenGluePermAt S col hw hm κ
  let τ₂ := D.evenGluePermAt S' col hw hm' κ
  let σ : Perm (D.EvenHalfEdgeAt col κ) := τ₂⁻¹ * τ₁
  have hmod := pp_card_sub_orbitCount_mod_two_mul τ₁ τ₂
  obtain ⟨hcard_total, horb_sum⟩ :=
    D.pp_evenHalfEdgeAt_card_and_orbitCount S S' bc₀ hbd₀ hbd₀' (D.splitCirc S circ₀).snd.snd hm' κ
  have hbd_in' : ∀ i : Fin n, (S' i).CompatBoundary (innerBc i) := fun i s => by
    simpa [innerBc, tildeMatch_inr] using hm' (.inr (i, s))
  have horb1 : orbitCount τ₁ = Fintype.card (EvenPt k bc₀ κ) +
      (Finset.univ.filter fun c : D.NewCircle S => (D.splitCirc S circ₀).snd.snd c = κ).card :=
    D.orbitCount_evenGluePermAt S bc₀ hbd₀ (D.splitCirc S circ₀).snd.snd κ
  have horb2 : orbitCount τ₂ = Fintype.card (EvenPt k bc₀ κ) +
      (Finset.univ.filter fun c : D.NewCircle S' => (D.splitCirc S' circ₀').snd.snd c = κ).card :=
    by
    have h2' := D.orbitCount_evenGluePermAt S' bc₀ hbd₀' (D.splitCirc S' circ₀').snd.snd κ
    let col' := D.fullColor S' bc₀ (D.splitCirc S' circ₀').snd.snd
    let τ₂' := D.evenGluePermAt S' col'
      (D.fullColor_wiring S' bc₀ _) (D.fullColor_tildeMatch S' bc₀ _) κ
    let eEq : D.EvenHalfEdgeAt col κ ≃ D.EvenHalfEdgeAt col' κ :=
      { toFun := fun x => ⟨x.val, x.property.left, (congrFun hcol_eq x.val).symm.trans
          x.property.right⟩
        invFun := fun x => ⟨x.val, x.property.left, (congrFun hcol_eq x.val).trans
          x.property.right⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hconj : τ₂' = eEq.permCongr τ₂ := by ext x; rfl
    have hτ2 : orbitCount τ₂ = orbitCount τ₂' := by
      rw [hconj, orbitCount_def, orbitCount_def]
      refine Nat.card_congr (Quotient.congr eEq fun _ _ => ?_)
      exact (Equiv.Perm.sameCycle_permCongr (e := eEq) (σ := τ₂)).symm
    rw [hτ2, h2']
  have hle_σ : orbitCount σ ≤ Fintype.card (D.EvenHalfEdgeAt col κ) := by
    simpa [Nat.card_eq_fintype_card] using Equiv.Perm.orbitCount_le_card σ
  have hle_τ1 : orbitCount τ₁ ≤ Fintype.card (D.EvenHalfEdgeAt col κ) := by
    simpa [Nat.card_eq_fintype_card] using Equiv.Perm.orbitCount_le_card τ₁
  have hle_τ2 : orbitCount τ₂ ≤ Fintype.card (D.EvenHalfEdgeAt col κ) := by
    simpa [Nat.card_eq_fintype_card] using Equiv.Perm.orbitCount_le_card τ₂
  have hc0 := D.circCount_applySmoothing S circ₀ κ
  have hc0' := D.circCount_applySmoothing S' circ₀' κ
  have hsum_symExp :
      (∑ i : Fin n, symExp (S i) (S' i) (innerBc i)
        (D.fullColor_compat_inner S bc₀ _ i) (hbd_in' i)
        ((D.splitCirc S circ₀).fst i) ((D.splitCirc S' circ₀').fst i) κ) =
      ((∑ i : Fin n, Fintype.card (EvenPt 2 (innerBc i) κ) : ℕ) : ℤ) -
        ((∑ i : Fin n, orbitCount (loopPerm (S i) (S' i) (innerBc i)
          (D.fullColor_compat_inner S bc₀ _ i) (hbd_in' i) κ) : ℕ) : ℤ) -
        ((∑ i : Fin n, (S i).circCount ((D.splitCirc S circ₀).fst i) κ : ℕ) : ℤ) -
        ((∑ i : Fin n, (S' i).circCount ((D.splitCirc S' circ₀').fst i) κ : ℕ) : ℤ) := by
    simp only [symExp_def, Finset.sum_sub_distrib, Nat.cast_sum]
  rw [hsum_symExp, symExp_def, hc0, hc0', hD_eq]
  have hdiff_even : ∃ t : ℤ,
      ((Fintype.card (D.EvenHalfEdgeAt col κ) - orbitCount σ : ℕ) : ℤ) -
      (((Fintype.card (D.EvenHalfEdgeAt col κ) - orbitCount τ₂ : ℕ) : ℤ) +
        ((Fintype.card (D.EvenHalfEdgeAt col κ) - orbitCount τ₁ : ℕ) : ℤ)) = 2 * t := by
    have hnat_even : Even ((Fintype.card (D.EvenHalfEdgeAt col κ) - orbitCount σ) +
        ((Fintype.card (D.EvenHalfEdgeAt col κ) - orbitCount τ₂) +
          (Fintype.card (D.EvenHalfEdgeAt col κ) - orbitCount τ₁))) := by
      rw [Nat.even_iff]
      dsimp only [σ]
      omega
    rcases hnat_even with ⟨t, ht⟩
    refine ⟨(t : ℤ) - ((Fintype.card (D.EvenHalfEdgeAt col κ) - orbitCount τ₂ : ℕ) : ℤ) -
      ((Fintype.card (D.EvenHalfEdgeAt col κ) - orbitCount τ₁ : ℕ) : ℤ), ?_⟩
    omega
  rcases hdiff_even with ⟨t, ht⟩
  refine ⟨((Finset.univ.filter fun c : D.NewCircle S =>
        (D.splitCirc S circ₀).snd.snd c = κ).card : ℤ) +
      ((Finset.univ.filter fun c : D.NewCircle S' =>
        (D.splitCirc S' circ₀').snd.snd c = κ).card : ℤ) +
      ((Finset.univ.filter fun j : Fin D.closedCircles =>
        (D.splitCirc S' circ₀').snd.fst j = κ).card : ℤ) -
      ((∑ i : Fin n, orbitCount (loopPerm (S i) (S' i) (innerBc i)
        (D.fullColor_compat_inner S bc₀ _ i) (hbd_in' i) κ) : ℕ) : ℤ) - t,
    ?_⟩
  rw [Nat.cast_sub hle_σ, Nat.cast_sub hle_τ1, Nat.cast_sub hle_τ2,
    horb_sum, horb1, horb2, hcard_total] at ht
  dsimp only [innerBc, col] at ht ⊢
  push_cast at ht ⊢
  omega

/-- Half-exponent in the planar horizontal composition formula of `Cob1`. -/
noncomputable def planarHalfExp (S S' : Fin n → BoundarySmoothing 2)
    (bc₀ : Fin (2 * k) → Color)
    (hbd₀ : (D.applySmoothing S).CompatBoundary bc₀)
    (hbd₀' : (D.applySmoothing S').CompatBoundary bc₀)
    (circ₀ : Fin (D.applySmoothing S).circles → Color)
    (circ₀' : Fin (D.applySmoothing S').circles → Color)
    (hcol_eq : D.fullColor S bc₀ (D.splitCirc S circ₀).snd.snd =
      D.fullColor S' bc₀ (D.splitCirc S' circ₀').snd.snd)
    (κ : Color) : ℤ :=
  ((∑ i : Fin n, symExp (S i) (S' i)
      (fun s => D.fullColor S bc₀ (D.splitCirc S circ₀).snd.snd (.inr (i, s)))
      (D.fullColor_compat_inner S bc₀ _ i)
      (by
        intro s
        dsimp only
        rw [hcol_eq]
        simpa [tildeMatch_inr] using D.fullColor_tildeMatch S' bc₀ _ (.inr (i, s)))
      ((D.splitCirc S circ₀).fst i) ((D.splitCirc S' circ₀').fst i) κ) -
    symExp (D.applySmoothing S) (D.applySmoothing S') bc₀ hbd₀ hbd₀' circ₀ circ₀' κ) / 2

theorem two_mul_planarHalfExp (S S' : Fin n → BoundarySmoothing 2)
    (bc₀ : Fin (2 * k) → Color)
    (hbd₀ : (D.applySmoothing S).CompatBoundary bc₀)
    (hbd₀' : (D.applySmoothing S').CompatBoundary bc₀)
    (circ₀ : Fin (D.applySmoothing S).circles → Color)
    (circ₀' : Fin (D.applySmoothing S').circles → Color)
    (hcol_eq : D.fullColor S bc₀ (D.splitCirc S circ₀).snd.snd =
      D.fullColor S' bc₀ (D.splitCirc S' circ₀').snd.snd)
    (hD_eq : (D.splitCirc S circ₀).snd.fst = (D.splitCirc S' circ₀').snd.fst)
    (κ : Color) :
    2 * D.planarHalfExp S S' bc₀ hbd₀ hbd₀' circ₀ circ₀' hcol_eq κ =
      (∑ i : Fin n, symExp (S i) (S' i)
        (fun s => D.fullColor S bc₀ (D.splitCirc S circ₀).snd.snd (.inr (i, s)))
        (D.fullColor_compat_inner S bc₀ _ i)
        (by
          intro s
          dsimp only
          rw [hcol_eq]
          simpa [tildeMatch_inr] using D.fullColor_tildeMatch S' bc₀ _ (.inr (i, s)))
        ((D.splitCirc S circ₀).fst i) ((D.splitCirc S' circ₀').fst i) κ) -
      symExp (D.applySmoothing S) (D.applySmoothing S') bc₀ hbd₀ hbd₀' circ₀ circ₀' κ := by
  rcases D.even_planar_symExp_diff S S' bc₀ hbd₀ hbd₀' circ₀ circ₀' hcol_eq hD_eq κ with ⟨m, hm⟩
  dsimp only [planarHalfExp]
  rw [hm]
  omega


end PlanarDiagram

end Papers.arxiv_math_0606542
