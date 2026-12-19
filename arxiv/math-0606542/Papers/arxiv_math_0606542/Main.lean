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

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
public import Papers.arxiv_math_0606542.CrossingComplex
public import Papers.arxiv_math_0606542.PlanarAlgebra

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Main Theorem (Theorem 1.2) and Lee's Degeneration of Khovanov Homology

This module combines the planar tensor product machinery (`PlanarComplex.lean`) and the
single-crossing Karoubi reduction (`CrossingComplex.lean`) to prove the main theorem of
Bar-Natan and Morrison (arXiv:math/0606542v4) universally for **any** `LeePlanarAlgebra R`
(over any commutative ring `R` with `2` invertible), and then instantiates it on the verified
concrete model `cob1LeePlanarAlgebra R`:

1. **Theorem 1.2 (`khovanovLeeHomotopyEquivAltColored`)**: for any `P : LeePlanarAlgebra R` and
   any oriented tangle diagram `T` with `2 * k` boundary points and `n` crossings, the
   Khovanov-Lee complex `khovanovLeeComplex P T` in
   `CochainComplex (Mat_ (Karoubi (P.Cat k))) ℤ` is homotopy equivalent to the zero-differential
   complex `altColoredComplex P T` spanned by the alternately coloured smoothings of `T`, with
   each generator `α` sitting in homological degree `T.homologicalHeight α.state`.
2. **Base-complex and `Karoubi (Mat_ _)` form (`toKaroubiKhovanovLeeBaseIso`,
   `khovanovLeeBaseHomotopyEquivAltColoredKaroubiMat`)**: the formal complex
   `khovanovLeeBaseComplex P T` in `CochainComplex (Mat_ (P.Cat k)) ℤ`, mapped into
   `CochainComplex (Karoubi (Mat_ (P.Cat k))) ℤ` via `toKaroubi (Mat_ (P.Cat k))`, is canonically
   isomorphic to the image of `khovanovLeeComplex P T` under the full, faithful, additive functor
   `matKaroubiToKaroubiMat (P.Cat k)`, yielding Theorem 1.2 directly on
   `((toKaroubi (Mat_ (P.Cat k))).mapHomologicalComplex _).obj (khovanovLeeBaseComplex P T)`.
3. **Lee's Degeneration Theorem (`leeHomologyIsoOrientations`, `isZero_leeHomology_of_not_mem`,
   `moduleFinite_leeHomology`, `sum_finrank_leeHomology_eq_two_pow`,
   `finsum_finrank_leeHomology_eq_two_pow`)**: applying the additive Lee TQFT functor
   `leeTQFT R : Mat_ (Karoubi (Cob1 R 0)) ⥤ ModuleCat R` to `khovanovLeeComplex
   (cob1LeePlanarAlgebra R) L` produces homology in degree `d` isomorphic to the free `R`-module
   on `{ ω : L.toTangleDiagram.Orientation // L.tangleLinkingNumber ω = d }`, vanishing outside
   `[-n, n]` and having total dimension `2 ^ c` over any field `K` with `2` invertible.
-/

public section

namespace Papers.arxiv_math_0606542

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits HomologicalComplex
open Equiv Equiv.Perm

/-! ### Section 1: Local Degree Bounds and Global Colourings of Alternately Coloured Smoothings -/

section DegreeAndColoring

variable {k n : ℕ}

/-- Lower homological degree bound at crossing `i`: `-1` for a negative crossing, `0` for a
positive crossing. -/
def OrientedTangleDiagram.localLo (T : OrientedTangleDiagram k n) (i : Fin n) : ℤ :=
  if T.crossingSign i = -1 then -1 else 0

theorem OrientedTangleDiagram.localLo_def (T : OrientedTangleDiagram k n) (i : Fin n) :
    T.localLo i = if T.crossingSign i = -1 then -1 else 0 := by rfl

/-- Upper homological degree bound at crossing `i`: `localLo i + 1`. -/
def OrientedTangleDiagram.localHi (T : OrientedTangleDiagram k n) (i : Fin n) : ℤ :=
  T.localLo i + 1

theorem OrientedTangleDiagram.localHi_def (T : OrientedTangleDiagram k n) (i : Fin n) :
    T.localHi i = T.localLo i + 1 := by rfl

/-- Smoothing bit at crossing `i` determined by a local degree `m` (`overPair i` when
`m = localLo i`, `!overPair i` otherwise). -/
def OrientedTangleDiagram.localState (T : OrientedTangleDiagram k n) (i : Fin n) (m : ℤ) : Bool :=
  if m = T.localLo i then T.overPair i else !T.overPair i

/-- Smoothing state associated to a degree tuple `deg : DegTuple T.localLo T.localHi d`. -/
def OrientedTangleDiagram.stateOfDeg (T : OrientedTangleDiagram k n) {d : ℤ}
    (deg : DegTuple T.localLo T.localHi d) : SmoothingState n :=
  fun i => T.localState i (deg.val i : ℤ)

/-- Local degree at crossing `i` for a smoothing state `st`. -/
def OrientedTangleDiagram.localDeg (T : OrientedTangleDiagram k n)
    (st : SmoothingState n) (i : Fin n) : ℤ :=
  T.localLo i + if T.cubeBit st i = true then 1 else 0

theorem OrientedTangleDiagram.localDeg_mem_Icc (T : OrientedTangleDiagram k n)
    (st : SmoothingState n) (i : Fin n) :
    T.localDeg st i ∈ Finset.Icc (T.localLo i) (T.localHi i) := by
  simp only [localDeg, localHi, Finset.mem_Icc]
  split_ifs <;> omega

theorem OrientedTangleDiagram.sum_localDeg (T : OrientedTangleDiagram k n)
    (st : SmoothingState n) :
    ∑ i : Fin n, T.localDeg st i = T.homologicalHeight st := by
  rw [T.homologicalHeight_eq_sum]
  unfold localDeg localLo
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> omega

theorem OrientedTangleDiagram.localState_localDeg (T : OrientedTangleDiagram k n)
    (st : SmoothingState n) (i : Fin n) :
    T.localState i (T.localDeg st i) = st i := by
  unfold localState localDeg
  rw [T.cubeBit_def]
  cases hst : st i <;> cases hov : T.overPair i <;> simp

theorem OrientedTangleDiagram.localDeg_localState (T : OrientedTangleDiagram k n)
    (i : Fin n) {m : ℤ} (hm : m ∈ Finset.Icc (T.localLo i) (T.localHi i)) :
    T.localDeg (fun j => T.localState j m) i = m := by
  have hm' := Finset.mem_Icc.mp hm
  unfold localHi at hm'
  unfold localDeg localState
  rw [T.cubeBit_def]
  by_cases h : m = T.localLo i
  · subst h
    cases T.overPair i <;> simp
  · have hm1 : m = T.localLo i + 1 := by omega
    subst hm1
    cases T.overPair i <;> simp [h]

/-- Degree tuple associated to a smoothing state `st` of homological height `d`. -/
def OrientedTangleDiagram.degOfState (T : OrientedTangleDiagram k n) {d : ℤ}
    (st : SmoothingState n) (h : T.homologicalHeight st = d) :
    DegTuple T.localLo T.localHi d :=
  ⟨fun i => ⟨T.localDeg st i, T.localDeg_mem_Icc st i⟩, by
    simpa [T.sum_localDeg st] using h⟩

theorem OrientedTangleDiagram.stateOfDeg_degOfState (T : OrientedTangleDiagram k n) {d : ℤ}
    (st : SmoothingState n) (h : T.homologicalHeight st = d) :
    T.stateOfDeg (T.degOfState st h) = st := by
  funext i
  exact T.localState_localDeg st i

theorem OrientedTangleDiagram.degOfState_stateOfDeg (T : OrientedTangleDiagram k n) {d : ℤ}
    (deg : DegTuple T.localLo T.localHi d)
    (h : T.homologicalHeight (T.stateOfDeg deg) = d) :
    T.degOfState (T.stateOfDeg deg) h = deg := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  change T.localDeg (T.stateOfDeg deg) i = (deg.val i : ℤ) -- unfold degOfState
  have h1 := T.localDeg_localState i (deg.val i).property
  unfold localDeg at h1 ⊢
  unfold stateOfDeg
  rw [T.cubeBit_def] at h1 ⊢
  exact h1

theorem OrientedTangleDiagram.homologicalHeight_stateOfDeg (T : OrientedTangleDiagram k n) {d : ℤ}
    (deg : DegTuple T.localLo T.localHi d) :
    T.homologicalHeight (T.stateOfDeg deg) = d := by
  rw [← T.sum_localDeg (T.stateOfDeg deg)]
  trans (∑ i : Fin n, (deg.val i : ℤ))
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := T.localDeg_localState i (deg.val i).property
    unfold localDeg at h1 ⊢
    unfold stateOfDeg
    rw [T.cubeBit_def] at h1 ⊢
    exact h1
  · exact deg.property

theorem OrientedTangleDiagram.stateOfDeg_injective (T : OrientedTangleDiagram k n) {d : ℤ} :
    Function.Injective (T.stateOfDeg (d := d)) := by
  intro deg₁ deg₂ h
  have h1 := T.homologicalHeight_stateOfDeg deg₁
  have h2 := T.homologicalHeight_stateOfDeg deg₂
  rw [← T.degOfState_stateOfDeg deg₁ h1, ← T.degOfState_stateOfDeg deg₂ h2]
  simp only [h]

/-- Helper: any colouring of `HalfEdge k n` invariant under `D.wiring` and `innerMatch S` is
compatible with the outer boundary matching `D.outerMatching S`. -/
private theorem compatBoundary_of_invariant (D : PlanarDiagram k n)
    (S : Fin n → BoundarySmoothing 2) (col : HalfEdge k n → Color)
    (hw : ∀ h, col (D.wiring h) = col h)
    (hm : ∀ h, col (PlanarDiagram.innerMatch S h) = col h) :
    (D.applySmoothing S).CompatBoundary (fun b => col (.inl b)) := by
  intro b
  rw [D.applySmoothing_matching]
  have hstep : ∀ h, col (D.stepPerm S h) = col h := fun h => by
    rw [D.stepPerm_apply, hm, hw]
  have hpow : ∀ m : ℕ, ∀ h, col ((D.stepPerm S ^ m) h) = col h := by
    intro m
    induction m with
    | zero => intro h; simp
    | succ m ih =>
      intro h
      rw [pow_succ', Perm.mul_apply, hstep, ih]
  have hexit := hpow (D.exitTime S b) (.inl b)
  rw [D.stepPerm_exitTime_eq S b] at hexit
  exact hexit

/-- The global smoothing `BoundarySmoothing k` obtained by gluing `crossingSmoothing (st i)` into
`T.toPlanarDiagram`. -/
noncomputable abbrev TangleDiagram.gluedSmoothing (T : TangleDiagram k n) (st : SmoothingState n) :
    BoundarySmoothing k :=
  T.toPlanarDiagram.applySmoothing (fun i => Cob1.crossingSmoothing (st i))

/-- The global object in `P.Cat k` obtained by placing `T.gluedSmoothing st` into `P`. -/
noncomputable abbrev TangleDiagram.gluedObj {R : Type*} [CommRing R] [Invertible (2 : R)]
    (P : LeePlanarAlgebra R) (T : TangleDiagram k n) (st : SmoothingState n) : P.Cat k :=
  P.obj (T.gluedSmoothing st)

private theorem altColoring_inv_innerMatch (T : TangleDiagram k n)
    (α : T.AltColoredSmoothing) (h : HalfEdge k n) :
    α.color (PlanarDiagram.innerMatch (fun i => Cob1.crossingSmoothing (α.state i)) h) =
      α.color h := by
  rcases h with b | ⟨i, s⟩
  · simp
  · rw [PlanarDiagram.innerMatch_inr]
    exact α.color_smoothing i s

private theorem altColoring_compatBoundary (T : TangleDiagram k n) (α : T.AltColoredSmoothing) :
    (T.gluedSmoothing α.state).CompatBoundary (fun b => α.color (.inl b)) :=
  compatBoundary_of_invariant T.toPlanarDiagram (fun i => Cob1.crossingSmoothing (α.state i))
    α.color (fun h => by simpa using α.color_pairing h) (altColoring_inv_innerMatch T α)

private theorem altColoring_inv_tildeMatch (T : TangleDiagram k n)
    (α : T.AltColoredSmoothing) (h : HalfEdge k n) :
    α.color (T.toPlanarDiagram.tildeMatch (fun i => Cob1.crossingSmoothing (α.state i)) h) =
      α.color h := by
  rcases h with b | ⟨i, s⟩
  · rw [PlanarDiagram.tildeMatch_inl, ← PlanarDiagram.applySmoothing_matching]
    exact altColoring_compatBoundary T α b
  · rw [PlanarDiagram.tildeMatch_inr]
    exact α.color_smoothing i s

/-- Every tangle diagram has finitely many alternately coloured smoothings (via Proposition 1.3). -/
noncomputable instance TangleDiagram.fintypeAltColoredSmoothing (T : TangleDiagram k n) :
    Fintype T.AltColoredSmoothing := by
  have hfin : Finite T.AltColoredSmoothing :=
    (Nat.card_pos_iff.mp (by rw [T.card_altColoredSmoothing]; positivity)).right
  exact Fintype.ofFinite _

/-- The unique colouring of the glued global smoothing `T.gluedSmoothing α.state` induced by an
alternately coloured smoothing `α : T.AltColoredSmoothing`. -/
noncomputable def TangleDiagram.altGlobalColoring (T : TangleDiagram k n)
    (α : T.AltColoredSmoothing) : (T.gluedSmoothing α.state).Coloring :=
  let D := T.toPlanarDiagram
  let Sm := fun i => Cob1.crossingSmoothing (α.state i)
  let huniq := D.eq_fullColor_of_invariant Sm (bc₀ := fun b => α.color (.inl b))
    (fun h => by dsimp only [D]; rw [T.toPlanarDiagram_wiring]; exact α.color_pairing h)
    (altColoring_inv_tildeMatch T α)
    (fun _ => rfl)
  ⟨fun b => α.color (.inl b),
   altColoring_compatBoundary T α,
   D.joinCirc Sm (fun _ => Fin.elim0)
     (fun j => α.circleColor (Fin.cast T.toPlanarDiagram_closedCircles j))
     huniq.choose⟩

theorem TangleDiagram.fullColor_altGlobalColoring (T : TangleDiagram k n)
    (α : T.AltColoredSmoothing) :
    T.toPlanarDiagram.fullColor (fun i => Cob1.crossingSmoothing (α.state i))
      (T.altGlobalColoring α).bd
      (T.toPlanarDiagram.splitCirc (fun i => Cob1.crossingSmoothing (α.state i))
        (T.altGlobalColoring α).circ).snd.snd = α.color := by
  dsimp only [altGlobalColoring]
  rw [PlanarDiagram.splitCirc_joinCirc]
  exact (T.toPlanarDiagram.eq_fullColor_of_invariant
    (fun i => Cob1.crossingSmoothing (α.state i))
    (bc₀ := fun b => α.color (.inl b))
    (fun h => by rw [T.toPlanarDiagram_wiring]; exact α.color_pairing h)
    (altColoring_inv_tildeMatch T α)
    (fun _ => rfl)).choose_spec.left

theorem TangleDiagram.splitCirc_altGlobalColoring_diag (T : TangleDiagram k n)
    (α : T.AltColoredSmoothing) (j : Fin T.toPlanarDiagram.closedCircles) :
    (T.toPlanarDiagram.splitCirc (fun i => Cob1.crossingSmoothing (α.state i))
      (T.altGlobalColoring α).circ).snd.fst j =
      α.circleColor (Fin.cast T.toPlanarDiagram_closedCircles j) := by
  dsimp only [altGlobalColoring]
  rw [PlanarDiagram.splitCirc_joinCirc]

/-- `altGlobalColoring` is injective on alternately coloured smoothings sharing the same
`SmoothingState`. -/
theorem TangleDiagram.altGlobalColoring_injective_of_state_eq (T : TangleDiagram k n)
    {st : SmoothingState n} {α₁ α₂ : T.AltColoredSmoothing}
    (h1 : α₁.state = st) (h2 : α₂.state = st)
    (heq : h1 ▸ T.altGlobalColoring α₁ = h2 ▸ T.altGlobalColoring α₂) :
    α₁ = α₂ := by
  subst h1
  cases α₁ with
  | mk st₁ col₁ hp₁ hs₁ hc₁ cc₁ =>
    cases α₂ with
    | mk st₂ col₂ hp₂ hs₂ hc₂ cc₂ =>
      dsimp only at h2 heq
      subst h2
      dsimp only at heq
      have hcol : col₁ = col₂ := by
        have h1' := T.fullColor_altGlobalColoring ⟨st₂, col₁, hp₁, hs₁, hc₁, cc₁⟩
        have h2' := T.fullColor_altGlobalColoring ⟨st₂, col₂, hp₂, hs₂, hc₂, cc₂⟩
        rw [heq] at h1'
        exact h1'.symm.trans h2'
      have hcc : cc₁ = cc₂ := by
        funext j
        have h := T.splitCirc_altGlobalColoring_diag ⟨st₂, col₁, hp₁, hs₁, hc₁, cc₁⟩
          (Fin.cast T.toPlanarDiagram_closedCircles.symm j)
        have h' := T.splitCirc_altGlobalColoring_diag ⟨st₂, col₂, hp₂, hs₂, hc₂, cc₂⟩
          (Fin.cast T.toPlanarDiagram_closedCircles.symm j)
        rw [heq] at h
        simpa using h.symm.trans h'
      subst hcol; subst hcc; rfl

/-- Key planar idempotent decomposition in **any** `LeePlanarAlgebra R`: for any smoothing state
`st` and local alternating colours `κ : Fin n → Color`, the planar composition
`P.planarSmoothMap T.toPlanarDiagram (fun i => P.coloringProj _ (altColoring (st i) (κ i)))`
equals the sum of global colouring projections
`P.coloringProj (T.gluedSmoothing st) (altGlobalColoring α)` over all alternately coloured
smoothings `α` with `α.state = st` and `α.color (.inr (i, 0)) = κ i`. Proved purely from Lemma 4.1
and dot-sliding (`P.planarSmoothMap_coloringProj_eq_sum_global`). -/
theorem planarSmoothMap_altColoringProj_eq_sum {R : Type*} [CommRing R] [Invertible (2 : R)]
    (P : LeePlanarAlgebra R) (T : TangleDiagram k n) (st : SmoothingState n) (κ : Fin n → Color) :
    P.planarSmoothMap T.toPlanarDiagram
      (fun i => P.coloringProj (Cob1.crossingSmoothing (st i))
        (Cob1.altColoring (st i) (κ i))) =
      ∑ α : { α : T.AltColoredSmoothing //
          α.state = st ∧ ∀ i : Fin n, α.color (.inr (i, 0)) = κ i },
        P.coloringProj (T.gluedSmoothing st) (α.2.1 ▸ T.altGlobalColoring α.1) := by
  classical
  let D := T.toPlanarDiagram
  let Sm := fun i => Cob1.crossingSmoothing (st i)
  rw [P.planarSmoothMap_coloringProj_eq_sum_global D Sm (fun i => Cob1.altColoring (st i) (κ i))]
  rw [← Finset.sum_filter]
  let Pcond : (T.gluedSmoothing st).Coloring → Prop := fun C =>
    ∀ i : Fin n,
      (∀ s : Fin 4,
        D.fullColor Sm C.bd (fun nc => C.circ ((D.circleIdxEquiv Sm).symm (.inr (.inr nc))))
          (.inr (i, s)) = (Cob1.altColoring (st i) (κ i)).bd s) ∧
      (∀ r : Fin (Sm i).circles,
        C.circ (D.inputCircleTarget Sm i r) = (Cob1.altColoring (st i) (κ i)).circ r)
  -- Rewrite the filtered sum using `Pcond`.
  change ∑ C ∈ Finset.univ.filter Pcond, P.coloringProj (T.gluedSmoothing st) C = _
  symm
  refine Finset.sum_bij
    (fun α _ => (α.property.left ▸ T.altGlobalColoring α.val : (T.gluedSmoothing st).Coloring))
    ?_ ?_ ?_ ?_
  · intro α _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases α with ⟨α, hst, hκ⟩
    subst hst
    intro i
    refine ⟨fun s => ?_, fun r => Fin.elim0 r⟩
    have hsc : (fun nc => (T.altGlobalColoring α).circ
        ((D.circleIdxEquiv Sm).symm (.inr (.inr nc)))) =
        (D.splitCirc Sm (T.altGlobalColoring α).circ).snd.snd :=
      funext fun nc => (D.splitCirc_snd_snd_eq Sm (T.altGlobalColoring α).circ nc).symm
    rw [hsc]
    have hfull := T.fullColor_altGlobalColoring α
    -- Unfold `Pcond` to `D.fullColor` at `.inr (i, s)`.
    change D.fullColor Sm (T.altGlobalColoring α).bd
      (D.splitCirc Sm (T.altGlobalColoring α).circ).snd.snd (.inr (i, s)) = _
    rw [hfull, Cob1.altColoring_bd, ← hκ i]
    have hsm := α.color_smoothing i 0
    have h02 := α.color_confluence i 0
    have h13 := α.color_confluence i 1
    cases hst' : α.state i <;> rw [hst'] at hsm <;>
      fin_cases s <;> simp_all [Equiv.swap_apply_def]
  · intro α₁ _ α₂ _ heq
    exact Subtype.ext (T.altGlobalColoring_injective_of_state_eq α₁.property.left
      α₂.property.left heq)
  · intro C hC
    have hcond : Pcond C := (Finset.mem_filter.mp hC).right
    let col : HalfEdge k n → Color :=
      D.fullColor Sm C.bd (fun nc => C.circ ((D.circleIdxEquiv Sm).symm (.inr (.inr nc))))
    have hcol_inr : ∀ i s, col (.inr (i, s)) = (Cob1.altColoring (st i) (κ i)).bd s :=
      fun i s => (hcond i).left s
    let α₀ : T.AltColoredSmoothing :=
      { state := st
        color := col
        color_pairing := fun h => by
          rw [← T.toPlanarDiagram_wiring]
          exact D.fullColor_wiring Sm C.bd _ h
        color_smoothing := fun i s => by
          simpa [PlanarDiagram.tildeMatch_inr] using D.fullColor_tildeMatch Sm C.bd _ (.inr (i, s))
        color_confluence := fun i s => by
          rw [hcol_inr i (s + 2), hcol_inr i s]
          cases st i <;> fin_cases s <;> cases κ i <;> simp [Equiv.swap_apply_def]
        circleColor := fun j =>
          (D.splitCirc Sm C.circ).snd.fst (Fin.cast T.toPlanarDiagram_closedCircles.symm j) }
    have hα₀_κ : ∀ i : Fin n, α₀.color (.inr (i, 0)) = κ i := fun i => by
      change col (.inr (i, 0)) = κ i -- unfold `α₀.color`
      rw [hcol_inr i 0]; simp
    refine ⟨⟨α₀, rfl, hα₀_κ⟩, Finset.mem_univ _, ?_⟩
    apply BoundarySmoothing.Coloring.ext
    · funext b
      exact D.fullColor_inl Sm C.hbd _ b
    · have hfull := T.fullColor_altGlobalColoring α₀
      have hsc_C : (D.splitCirc Sm C.circ).snd.snd =
          fun nc => C.circ ((D.circleIdxEquiv Sm).symm (.inr (.inr nc))) :=
        funext (D.splitCirc_snd_snd_eq Sm C.circ)
      have huniq := D.eq_fullColor_of_invariant Sm (bc₀ := C.bd)
        (D.fullColor_wiring Sm C.bd (D.splitCirc Sm C.circ).snd.snd)
        (D.fullColor_tildeMatch Sm C.bd (D.splitCirc Sm C.circ).snd.snd)
        (fun b => D.fullColor_inl Sm C.hbd (D.splitCirc Sm C.circ).snd.snd b)
      have hbd_eq : (T.altGlobalColoring α₀).bd = C.bd :=
        funext fun b => D.fullColor_inl Sm C.hbd _ b
      have hfull' : D.fullColor Sm C.bd (D.splitCirc Sm (T.altGlobalColoring α₀).circ).snd.snd =
          D.fullColor Sm C.bd (D.splitCirc Sm C.circ).snd.snd := by
        conv_lhs => rw [← hbd_eq, hfull]
        exact congrArg (D.fullColor Sm C.bd) hsc_C.symm
      have hcnew_eq : (D.splitCirc Sm (T.altGlobalColoring α₀).circ).snd.snd =
          (D.splitCirc Sm C.circ).snd.snd := huniq.unique hfull' rfl
      change (T.altGlobalColoring α₀).circ = C.circ -- unfold `Coloring.circ`
      rw [← D.joinCirc_splitCirc Sm (T.altGlobalColoring α₀).circ,
        ← D.joinCirc_splitCirc Sm C.circ]
      have hc_in : (D.splitCirc Sm (T.altGlobalColoring α₀).circ).fst =
          (D.splitCirc Sm C.circ).fst := funext fun _ => funext fun j => Fin.elim0 j
      have hc_D : (D.splitCirc Sm (T.altGlobalColoring α₀).circ).snd.fst =
          (D.splitCirc Sm C.circ).snd.fst := funext fun j => by
        rw [T.splitCirc_altGlobalColoring_diag α₀ j]
        simp [α₀]
      rw [hc_in, hc_D, hcnew_eq]
  · intro _ _; rfl

end DegreeAndColoring

/-! ### Section 2: Khovanov-Lee Complex and Theorem 1.2 for Any `LeePlanarAlgebra R` -/

section MainTheorem

variable {R : Type*} [CommRing R] [Invertible (2 : R)] {k n : ℕ}

/-- The base-level Khovanov-Lee complex of an oriented tangle diagram `T` in
`CochainComplex (Mat_ (P.Cat k)) ℤ` (before passing to the Karoubi envelope). -/
noncomputable def khovanovLeeBaseComplex (P : LeePlanarAlgebra R)
    (T : OrientedTangleDiagram k n) : CochainComplex (Mat_ (P.Cat k)) ℤ :=
  P.planarTensorBaseComplex T.toTangleDiagram.toPlanarDiagram
    T.localLo T.localHi
    (fun i => crossingBaseComplex P (T.overPair i) (T.localLo i))
    (fun i => crossingBaseComplex_supported P (T.overPair i) (T.localLo i))

/-- The Khovanov-Lee complex of an oriented tangle diagram `T` in
`CochainComplex (Mat_ (Karoubi (P.Cat k))) ℤ`, defined as the planar tensor product of the
single-crossing Khovanov-Lee complexes placed in the planar diagram of `T`. -/
noncomputable def khovanovLeeComplex (P : LeePlanarAlgebra R)
    (T : OrientedTangleDiagram k n) : CochainComplex (Mat_ (Karoubi (P.Cat k))) ℤ :=
  P.planarTensorComplex T.toTangleDiagram.toPlanarDiagram
    T.localLo T.localHi
    (fun i => crossingKaroubiComplex P (T.overPair i) (T.localLo i))
    (fun i => crossingKaroubiComplex_supported P (T.overPair i) (T.localLo i))

theorem khovanovLeeComplex_X (P : LeePlanarAlgebra R) (T : OrientedTangleDiagram k n) (d : ℤ) :
    (khovanovLeeComplex P T).X d =
      P.planarTensorObj T.toTangleDiagram.toPlanarDiagram T.localLo T.localHi
        (fun i => crossingKaroubiComplex P (T.overPair i) (T.localLo i)) d :=
  P.planarTensorComplex_X _ _ _ _ _ d

theorem khovanovLeeComplex_d_succ (P : LeePlanarAlgebra R) (T : OrientedTangleDiagram k n)
    (d : ℤ) :
    eqToHom (khovanovLeeComplex_X P T d).symm ≫ (khovanovLeeComplex P T).d d (d + 1) ≫
      eqToHom (khovanovLeeComplex_X P T (d + 1)) =
      ∑ j : Fin n,
        (P.planarKaroubiMultifunctor T.toTangleDiagram.toPlanarDiagram).slotOp
          T.localLo T.localHi
          (fun i m => 𝟙 ((crossingKaroubiComplex P (T.overPair i) (T.localLo i)).X m)) j 1
          (fun m => (crossingKaroubiComplex P (T.overPair j) (T.localLo j)).d m (m + 1))
          d (d + 1) :=
  P.planarTensorComplex_d _ _ _ _ _ d (d + 1)

/-- The degree-`d` object of the reduced alternately-coloured complex in
`Mat_ (Karoubi (P.Cat k))`: direct sum over all alternately coloured smoothings `α` of `T` of
homological height `d` of the colouring projection
`im (P.coloringProj (T.gluedSmoothing α.state) (altGlobalColoring α))`. -/
noncomputable abbrev altColoredObj (P : LeePlanarAlgebra R)
    (T : OrientedTangleDiagram k n) (d : ℤ) : Mat_ (Karoubi (P.Cat k)) where
  ι := { α : T.toTangleDiagram.AltColoredSmoothing // T.homologicalHeight α.state = d }
  fintype := by classical infer_instance
  X α :=
    karoubiImage
      (P.coloringProj (T.toTangleDiagram.gluedSmoothing α.1.state)
        (T.toTangleDiagram.altGlobalColoring α.1))
      (P.coloringProj_idem _ _)

/-- The zero-differential complex in `CochainComplex (Mat_ (Karoubi (P.Cat k))) ℤ` whose
degree-`d` object is the direct sum of the alternately coloured smoothings of `T` at homological
height `d` (Theorem 1.2). -/
noncomputable def altColoredComplex (P : LeePlanarAlgebra R)
    (T : OrientedTangleDiagram k n) : CochainComplex (Mat_ (Karoubi (P.Cat k))) ℤ where
  X d := altColoredObj P T d
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := zero_comp

theorem altColoredComplex_d (P : LeePlanarAlgebra R)
    (T : OrientedTangleDiagram k n) (d₁ d₂ : ℤ) :
    (altColoredComplex P T).d d₁ d₂ = 0 := by rfl

/-- Intermediate planar tensor product of the reduced 4-generator single-crossing complexes. -/
private noncomputable def reducedTensorComplex (P : LeePlanarAlgebra R)
    (T : OrientedTangleDiagram k n) : CochainComplex (Mat_ (Karoubi (P.Cat k))) ℤ :=
  P.planarTensorComplex T.toTangleDiagram.toPlanarDiagram
    T.localLo T.localHi
    (fun i => crossingReducedComplex P (T.overPair i) (T.localLo i))
    (fun i => crossingReducedComplex_supported P (T.overPair i) (T.localLo i))

private theorem reducedTensorComplex_d (P : LeePlanarAlgebra R)
    (T : OrientedTangleDiagram k n) (d₁ d₂ : ℤ) :
    (reducedTensorComplex P T).d d₁ d₂ = 0 :=
  P.planarTensorComplex_d_eq_zero T.toTangleDiagram.toPlanarDiagram T.localLo T.localHi _ _
    (fun i d₁ d₂ => crossingReducedComplex_d P (T.overPair i) (T.localLo i) d₁ d₂) d₁ d₂

/-- Cleanly typed degree-`d` object isomorphic to `(reducedTensorComplex P T).X d`, indexed by
`(deg : DegTuple T.localLo T.localHi d, κ : Fin n → Color)`. -/
private noncomputable abbrev reducedCleanObj (P : LeePlanarAlgebra R)
    (T : OrientedTangleDiagram k n) (d : ℤ) : Mat_ (Karoubi (P.Cat k)) where
  ι := DegTuple T.localLo T.localHi d × (Fin n → Color)
  fintype := by classical infer_instance
  X p :=
    P.planarKaroubiObj T.toTangleDiagram.toPlanarDiagram
      (fun i =>
        karoubiImage
          (P.coloringProj (Cob1.crossingSmoothing (T.stateOfDeg p.fst i))
            (Cob1.altColoring (T.stateOfDeg p.fst i) (p.snd i)))
          (P.coloringProj_idem _ _))

/-- Degreewise isomorphism `(reducedTensorComplex P T).X d ≅ reducedCleanObj P T d`. -/
private noncomputable def reducedTensorObjIsoClean (P : LeePlanarAlgebra R)
    (T : OrientedTangleDiagram k n) (d : ℤ) :
    (reducedTensorComplex P T).X d ≅ reducedCleanObj P T d := by
  classical
  let K := fun i => crossingReducedComplex P (T.overPair i) (T.localLo i)
  let M : Mat_ (Karoubi (P.Cat k)) :=
    P.planarTensorObj T.toTangleDiagram.toPlanarDiagram T.localLo T.localHi K d
  have hM : (reducedTensorComplex P T).X d = M :=
    P.planarTensorComplex_X T.toTangleDiagram.toPlanarDiagram T.localLo T.localHi K _ d
  let hX : ∀ (deg : DegTuple T.localLo T.localHi d) (i : Fin n),
      (K i).X (deg.val i : ℤ) = crossingReducedObj0 P (T.stateOfDeg deg i) := fun deg i =>
    crossingReducedComplex_X_eq P (T.overPair i) (T.localLo i) (deg.val i).property
  let toCol : ∀ (deg : DegTuple T.localLo T.localHi d) (i : Fin n),
      ((K i).X (deg.val i : ℤ)).ι → Color := fun deg i a =>
    cast (congrArg Mat_.ι (hX deg i)) a
  let ofCol : ∀ (deg : DegTuple T.localLo T.localHi d) (i : Fin n),
      Color → ((K i).X (deg.val i : ℤ)).ι := fun deg i κ =>
    cast (congrArg Mat_.ι (hX deg i)).symm κ
  have hobj : ∀ (deg : DegTuple T.localLo T.localHi d)
      (a : ∀ i, ((K i).X (deg.val i : ℤ)).ι),
      M.X ⟨deg, a⟩ =
        (reducedCleanObj P T d).X (deg, fun i => toCol deg i (a i)) := by
    intro deg a
    -- Unfold `M.X` and `reducedCleanObj.X` to `planarKaroubiObj`.
    change P.planarKaroubiObj T.toTangleDiagram.toPlanarDiagram
        (fun i => ((K i).X (deg.val i : ℤ)).X (a i)) =
      P.planarKaroubiObj T.toTangleDiagram.toPlanarDiagram
        (fun i => (crossingReducedObj0 P (T.stateOfDeg deg i)).X (toCol deg i (a i)))
    congr 1
    funext i
    have hCast : ∀ (A B : Mat_ (Karoubi (P.Cat 2))) (hAB : A = B) (x : A.ι),
        A.X x = B.X (cast (congrArg Mat_.ι hAB) x) := by
      intro A B hAB x; subst hAB; rfl
    exact hCast _ _ (hX deg i) (a i)
  let eIdx : M.ι ≃ (reducedCleanObj P T d).ι :=
    { toFun := fun ⟨deg, a⟩ => (deg, fun i => toCol deg i (a i))
      invFun := fun ⟨deg, κ⟩ => ⟨deg, fun i => ofCol deg i (κ i)⟩
      left_inv := fun ⟨deg, a⟩ => by
        refine Sigma.ext rfl (heq_of_eq ?_)
        funext i
        dsimp only [ofCol, toCol]
        exact cast_cast _ _ _
      right_inv := fun ⟨deg, κ⟩ => by
        refine Prod.ext rfl ?_
        funext i
        dsimp only [ofCol, toCol]
        exact cast_cast _ _ _ }
  let homM : M ⟶ reducedCleanObj P T d := fun x y =>
    if h : eIdx x = y then eqToHom (by rw [← h]; exact hobj x.fst x.snd) else 0
  let invM : reducedCleanObj P T d ⟶ M := fun y x =>
    if h : eIdx x = y then eqToHom (by rw [← h]; exact (hobj x.fst x.snd).symm) else 0
  have hIsoM : M ≅ reducedCleanObj P T d :=
    { hom := homM
      inv := invM
      hom_inv_id := by
        funext x₁ x₂
        rw [Mat_.comp_apply, Finset.sum_eq_single (eIdx x₁)]
        · dsimp only [homM, invM]
          rw [dite_eq_left rfl]
          by_cases hx : x₁ = x₂
          · subst hx
            rw [dite_eq_left rfl, Mat_.id_apply_self, eqToHom_trans, eqToHom_refl]
          · have hne : eIdx x₂ ≠ eIdx x₁ := fun h => hx (eIdx.injective h).symm
            rw [dite_eq_right hne, comp_zero, Mat_.id_apply_of_ne _ _ _ hx]
        · intro y _ hy
          dsimp only [homM]
          rw [dite_eq_right (Ne.symm hy), zero_comp]
        · intro h; exact absurd (Finset.mem_univ _) h
      inv_hom_id := by
        funext y₁ y₂
        rw [Mat_.comp_apply, Finset.sum_eq_single (eIdx.symm y₁)]
        · dsimp only [homM, invM]
          rw [dite_eq_left (eIdx.apply_symm_apply y₁)]
          by_cases hy : y₁ = y₂
          · subst hy
            rw [dite_eq_left (eIdx.apply_symm_apply y₁), Mat_.id_apply_self,
              eqToHom_trans, eqToHom_refl]
          · have hne : eIdx (eIdx.symm y₁) ≠ y₂ := by
              rw [eIdx.apply_symm_apply]; exact hy
            rw [dite_eq_right hne, comp_zero, Mat_.id_apply_of_ne _ _ _ hy]
        · intro x _ hx
          dsimp only [invM]
          have hne : eIdx x ≠ y₁ := fun h => hx (by rw [← h, eIdx.symm_apply_apply])
          rw [dite_eq_right hne, zero_comp]
        · intro h; exact absurd (Finset.mem_univ _) h }
  exact (eqToIso hM) ≪≫ hIsoM

private def mn_pOfAlt (T : OrientedTangleDiagram k n) (d : ℤ)
    (α : { α : T.toTangleDiagram.AltColoredSmoothing // T.homologicalHeight α.state = d }) :
    DegTuple T.localLo T.localHi d × (Fin n → Color) :=
  (T.degOfState α.val.state α.property, fun i => α.val.color (.inr (i, 0)))

private theorem mn_proj_absorb_left (P : LeePlanarAlgebra R) (T : TangleDiagram k n)
    (α : T.AltColoredSmoothing) :
    P.planarSmoothMap T.toPlanarDiagram (fun i =>
        P.coloringProj (Cob1.crossingSmoothing (α.state i))
          (Cob1.altColoring (α.state i) (α.color (.inr (i, 0))))) ≫
      P.coloringProj (T.gluedSmoothing α.state) (T.altGlobalColoring α) =
      P.coloringProj (T.gluedSmoothing α.state) (T.altGlobalColoring α) := by
  classical
  rw [planarSmoothMap_altColoringProj_eq_sum, Preadditive.sum_comp]
  let q₀ : { β : T.AltColoredSmoothing //
      β.state = α.state ∧ ∀ i : Fin n, β.color (.inr (i, 0)) = α.color (.inr (i, 0)) } :=
    ⟨α, rfl, fun _ => rfl⟩
  rw [Finset.sum_eq_single q₀]
  · exact P.coloringProj_idem _ _
  · intro q _ hne
    refine P.coloringProj_mul_ne _ fun heq => hne (Subtype.ext ?_)
    exact T.altGlobalColoring_injective_of_state_eq q.property.left rfl heq
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem mn_proj_absorb_right (P : LeePlanarAlgebra R) (T : TangleDiagram k n)
    (α : T.AltColoredSmoothing) :
    P.coloringProj (T.gluedSmoothing α.state) (T.altGlobalColoring α) ≫
      P.planarSmoothMap T.toPlanarDiagram (fun i =>
        P.coloringProj (Cob1.crossingSmoothing (α.state i))
          (Cob1.altColoring (α.state i) (α.color (.inr (i, 0))))) =
      P.coloringProj (T.gluedSmoothing α.state) (T.altGlobalColoring α) := by
  classical
  rw [planarSmoothMap_altColoringProj_eq_sum, Preadditive.comp_sum]
  let q₀ : { β : T.AltColoredSmoothing //
      β.state = α.state ∧ ∀ i : Fin n, β.color (.inr (i, 0)) = α.color (.inr (i, 0)) } :=
    ⟨α, rfl, fun _ => rfl⟩
  rw [Finset.sum_eq_single q₀]
  · exact P.coloringProj_idem _ _
  · intro q _ hne
    refine P.coloringProj_mul_ne _ fun heq => hne (Subtype.ext ?_)
    exact (T.altGlobalColoring_injective_of_state_eq rfl q.property.left heq).symm
  · intro h; exact absurd (Finset.mem_univ _) h

private noncomputable def mn_cleanObj_X_iso (P : LeePlanarAlgebra R)
    (T : OrientedTangleDiagram k n) (d : ℤ) (α : (altColoredObj P T d).ι) :
    ((reducedCleanObj P T d).X (mn_pOfAlt T d α)).X ≅ ((altColoredObj P T d).X α).X :=
  (P.planarObjIso T.toTangleDiagram.toPlanarDiagram
    (fun i => Cob1.crossingSmoothing
      (T.stateOfDeg (T.degOfState α.val.state α.property) i))).trans
    (eqToIso (congrArg (T.toTangleDiagram.gluedObj P)
      (T.stateOfDeg_degOfState α.val.state α.property)))

private theorem mn_cleanObj_p_left (P : LeePlanarAlgebra R)
    (T : OrientedTangleDiagram k n) (d : ℤ) (α : (altColoredObj P T d).ι) :
    ((reducedCleanObj P T d).X (mn_pOfAlt T d α)).p ≫ (mn_cleanObj_X_iso P T d α).hom =
      (mn_cleanObj_X_iso P T d α).hom ≫
        P.planarSmoothMap T.toTangleDiagram.toPlanarDiagram (fun i =>
          P.coloringProj (Cob1.crossingSmoothing (α.val.state i))
            (Cob1.altColoring (α.val.state i) (α.val.color (.inr (i, 0))))) := by
  let D := T.toTangleDiagram.toPlanarDiagram
  let isoObj : ∀ st : SmoothingState n,
      P.planarObj D (fun i => P.obj (Cob1.crossingSmoothing (st i))) ≅
        T.toTangleDiagram.gluedObj P st := fun st =>
    P.planarObjIso D (fun i => Cob1.crossingSmoothing (st i))
  have hcon : ∀ (st₁ st₂ : SmoothingState n) (h : st₁ = st₂),
      P.planarMap D (fun i =>
        P.coloringProj (Cob1.crossingSmoothing (st₁ i))
          (Cob1.altColoring (st₁ i) (α.val.color (.inr (i, 0))))) ≫
        ((isoObj st₁).trans (eqToIso (congrArg (T.toTangleDiagram.gluedObj P) h))).hom =
      ((isoObj st₁).trans (eqToIso (congrArg (T.toTangleDiagram.gluedObj P) h))).hom ≫
        P.planarSmoothMap D (fun i =>
          P.coloringProj (Cob1.crossingSmoothing (st₂ i))
            (Cob1.altColoring (st₂ i) (α.val.color (.inr (i, 0))))) := by
    intro st₁ st₂ h; subst h
    rw [LeePlanarAlgebra.planarSmoothMap_def]
    simp only [Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Category.comp_id,
      Iso.hom_inv_id_assoc, isoObj]
  simpa only [reducedCleanObj, mn_pOfAlt, mn_cleanObj_X_iso, LeePlanarAlgebra.planarKaroubiObj_p,
    LeePlanarAlgebra.planarKaroubiObj_X, TangleDiagram.gluedObj, isoObj] using
    hcon _ _ (T.stateOfDeg_degOfState α.val.state α.property)

private theorem mn_cleanObj_p_right (P : LeePlanarAlgebra R)
    (T : OrientedTangleDiagram k n) (d : ℤ) (α : (altColoredObj P T d).ι) :
    (mn_cleanObj_X_iso P T d α).inv ≫ ((reducedCleanObj P T d).X (mn_pOfAlt T d α)).p =
      P.planarSmoothMap T.toTangleDiagram.toPlanarDiagram (fun i =>
        P.coloringProj (Cob1.crossingSmoothing (α.val.state i))
          (Cob1.altColoring (α.val.state i) (α.val.color (.inr (i, 0))))) ≫
        (mn_cleanObj_X_iso P T d α).inv := by
  let D := T.toTangleDiagram.toPlanarDiagram
  let isoObj : ∀ st : SmoothingState n,
      P.planarObj D (fun i => P.obj (Cob1.crossingSmoothing (st i))) ≅
        T.toTangleDiagram.gluedObj P st := fun st =>
    P.planarObjIso D (fun i => Cob1.crossingSmoothing (st i))
  have hcon : ∀ (st₁ st₂ : SmoothingState n) (h : st₁ = st₂),
      ((isoObj st₁).trans (eqToIso (congrArg (T.toTangleDiagram.gluedObj P) h))).inv ≫
        P.planarMap D (fun i =>
          P.coloringProj (Cob1.crossingSmoothing (st₁ i))
            (Cob1.altColoring (st₁ i) (α.val.color (.inr (i, 0))))) =
      P.planarSmoothMap D (fun i =>
        P.coloringProj (Cob1.crossingSmoothing (st₂ i))
          (Cob1.altColoring (st₂ i) (α.val.color (.inr (i, 0))))) ≫
        ((isoObj st₁).trans (eqToIso (congrArg (T.toTangleDiagram.gluedObj P) h))).inv := by
    intro st₁ st₂ h; subst h
    rw [LeePlanarAlgebra.planarSmoothMap_def]
    simp only [Iso.trans_inv, eqToIso_refl, Iso.refl_inv, Category.id_comp, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, isoObj]
  simpa only [reducedCleanObj, mn_pOfAlt, mn_cleanObj_X_iso, LeePlanarAlgebra.planarKaroubiObj_p,
    LeePlanarAlgebra.planarKaroubiObj_X, TangleDiagram.gluedObj, isoObj] using
    hcon _ _ (T.stateOfDeg_degOfState α.val.state α.property)

private noncomputable def mn_toAlt (P : LeePlanarAlgebra R)
    (T : OrientedTangleDiagram k n) (d : ℤ) (α : (altColoredObj P T d).ι) :
    (reducedCleanObj P T d).X (mn_pOfAlt T d α) ⟶ (altColoredObj P T d).X α :=
  ⟨(mn_cleanObj_X_iso P T d α).hom ≫
      P.coloringProj (T.toTangleDiagram.gluedSmoothing α.val.state)
        (T.toTangleDiagram.altGlobalColoring α.val), by
    dsimp only [altColoredObj, karoubiImage_p]
    rw [Category.assoc, P.coloringProj_idem, ← Category.assoc, mn_cleanObj_p_left P T d α,
      Category.assoc, mn_proj_absorb_left P T.toTangleDiagram α.val]⟩

private noncomputable def mn_ofAlt (P : LeePlanarAlgebra R)
    (T : OrientedTangleDiagram k n) (d : ℤ) (α : (altColoredObj P T d).ι) :
    (altColoredObj P T d).X α ⟶ (reducedCleanObj P T d).X (mn_pOfAlt T d α) :=
  ⟨P.coloringProj (T.toTangleDiagram.gluedSmoothing α.val.state)
        (T.toTangleDiagram.altGlobalColoring α.val) ≫ (mn_cleanObj_X_iso P T d α).inv, by
    dsimp only [altColoredObj, karoubiImage_p]
    rw [Category.assoc, mn_cleanObj_p_right P T d α, ← Category.assoc, ← Category.assoc,
      P.coloringProj_idem, mn_proj_absorb_right P T.toTangleDiagram α.val]⟩

private noncomputable def mn_cleanToAlt (P : LeePlanarAlgebra R)
    (T : OrientedTangleDiagram k n) (d : ℤ) :
    reducedCleanObj P T d ⟶ altColoredObj P T d :=
  open scoped Classical in
  fun p α => if h : p = mn_pOfAlt T d α then eqToHom (by rw [h]) ≫ mn_toAlt P T d α else 0

private noncomputable def mn_altToClean (P : LeePlanarAlgebra R)
    (T : OrientedTangleDiagram k n) (d : ℤ) :
    altColoredObj P T d ⟶ reducedCleanObj P T d :=
  open scoped Classical in
  fun α p => if h : p = mn_pOfAlt T d α then mn_ofAlt P T d α ≫ eqToHom (by rw [h]) else 0

private theorem mn_clean_hom_inv_term (P : LeePlanarAlgebra R)
    (T : OrientedTangleDiagram k n) (d : ℤ)
    (p : DegTuple T.localLo T.localHi d × (Fin n → Color))
    (α : (altColoredObj P T d).ι) (heq : p = mn_pOfAlt T d α)
    (hst : α.val.state = T.stateOfDeg p.fst) :
    (mn_cleanToAlt P T d p α ≫ mn_altToClean P T d α p).f =
      (P.planarObjIso T.toTangleDiagram.toPlanarDiagram
          (fun i => Cob1.crossingSmoothing (T.stateOfDeg p.fst i))).hom ≫
        P.coloringProj (T.toTangleDiagram.gluedSmoothing (T.stateOfDeg p.fst))
          (hst ▸ T.toTangleDiagram.altGlobalColoring α.val) ≫
        (P.planarObjIso T.toTangleDiagram.toPlanarDiagram
          (fun i => Cob1.crossingSmoothing (T.stateOfDeg p.fst i))).inv := by
  subst heq
  dsimp only [mn_cleanToAlt, mn_altToClean]
  rw [dite_eq_left rfl, dite_eq_left rfl, eqToHom_refl, Category.id_comp, Category.comp_id]
  simp only [Karoubi.comp_f, mn_toAlt, mn_ofAlt, mn_cleanObj_X_iso, Category.assoc]
  rw [← Category.assoc (P.coloringProj _ _), P.coloringProj_idem]
  have hcast : ∀ (st₁ st₂ : SmoothingState n) (h : st₁ = st₂)
      (c : (T.toTangleDiagram.gluedSmoothing st₁).Coloring),
      ((P.planarObjIso T.toTangleDiagram.toPlanarDiagram
            (fun i => Cob1.crossingSmoothing (st₂ i))).trans
          (eqToIso (congrArg (T.toTangleDiagram.gluedObj P) h.symm))).hom ≫
        P.coloringProj (T.toTangleDiagram.gluedSmoothing st₁) c ≫
        ((P.planarObjIso T.toTangleDiagram.toPlanarDiagram
            (fun i => Cob1.crossingSmoothing (st₂ i))).trans
          (eqToIso (congrArg (T.toTangleDiagram.gluedObj P) h.symm))).inv =
      (P.planarObjIso T.toTangleDiagram.toPlanarDiagram
          (fun i => Cob1.crossingSmoothing (st₂ i))).hom ≫
        P.coloringProj (T.toTangleDiagram.gluedSmoothing st₂) (h ▸ c) ≫
        (P.planarObjIso T.toTangleDiagram.toPlanarDiagram
          (fun i => Cob1.crossingSmoothing (st₂ i))).inv := by
    intro st₁ st₂ h c; subst h
    simp only [Iso.trans_hom, Iso.trans_inv, eqToIso_refl, Iso.refl_hom, Iso.refl_inv,
      Category.comp_id, Category.id_comp]
  exact hcast α.val.state (T.stateOfDeg (mn_pOfAlt T d α).fst) hst
    (T.toTangleDiagram.altGlobalColoring α.val)

private theorem mn_clean_hom_inv_diag (P : LeePlanarAlgebra R)
    (T : OrientedTangleDiagram k n) (d : ℤ) (p₁ : (reducedCleanObj P T d).ι) :
    (∑ α : (altColoredObj P T d).ι,
      mn_cleanToAlt P T d p₁ α ≫ mn_altToClean P T d α p₁) =
      𝟙 ((reducedCleanObj P T d).X p₁) := by
  classical
  let D := T.toTangleDiagram.toPlanarDiagram
  apply Karoubi.hom_ext
  have hsum_f : ∀ (s : Finset (altColoredObj P T d).ι)
      (g : (altColoredObj P T d).ι →
        ((reducedCleanObj P T d).X p₁ ⟶ (reducedCleanObj P T d).X p₁)),
      (∑ x ∈ s, g x).f = ∑ x ∈ s, (g x).f := by
    intro s g
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  rw [hsum_f, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun α => p₁ = mn_pOfAlt T d α)]
  have hzero :
      ∑ α ∈ Finset.univ.filter (fun α => ¬ p₁ = mn_pOfAlt T d α),
        (mn_cleanToAlt P T d p₁ α ≫ mn_altToClean P T d α p₁).f = 0 := by
    refine Finset.sum_eq_zero fun α hα => ?_
    have hne : ¬ p₁ = mn_pOfAlt T d α := (Finset.mem_filter.mp hα).right
    dsimp only [mn_cleanToAlt, mn_altToClean]
    rw [dite_eq_right hne, zero_comp]; rfl
  rw [hzero, add_zero]
  rcases p₁ with ⟨deg, κ⟩
  rw [Karoubi.id_f, LeePlanarAlgebra.planarKaroubiObj_p]
  let isoObj := P.planarObjIso D (fun i => Cob1.crossingSmoothing (T.stateOfDeg deg i))
  have hpmap :
      P.planarMap D (fun i =>
        P.coloringProj (Cob1.crossingSmoothing (T.stateOfDeg deg i))
          (Cob1.altColoring (T.stateOfDeg deg i) (κ i))) =
      isoObj.hom ≫
        (∑ q : { α : T.toTangleDiagram.AltColoredSmoothing //
            α.state = T.stateOfDeg deg ∧ ∀ i : Fin n, α.color (.inr (i, 0)) = κ i },
          P.coloringProj (T.toTangleDiagram.gluedSmoothing (T.stateOfDeg deg))
            (q.property.left ▸ T.toTangleDiagram.altGlobalColoring q.val)) ≫
        isoObj.inv := by
    rw [← planarSmoothMap_altColoringProj_eq_sum P T.toTangleDiagram (T.stateOfDeg deg) κ,
      LeePlanarAlgebra.planarSmoothMap_def]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id, isoObj, D]
  -- Unfold `reducedCleanObj.X` projection to `P.planarMap D`.
  change _ = P.planarMap D (fun i =>
    P.coloringProj (Cob1.crossingSmoothing (T.stateOfDeg deg i))
      (Cob1.altColoring (T.stateOfDeg deg i) (κ i)))
  rw [hpmap, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_bij
    (fun α hα =>
      ⟨α.val,
       by
         have heq : (deg, κ) = mn_pOfAlt T d α := (Finset.mem_filter.mp hα).right
         have hst := congrArg T.stateOfDeg (congrArg Prod.fst heq)
         simpa [mn_pOfAlt, T.stateOfDeg_degOfState] using hst.symm,
       fun i => (congrFun (congrArg Prod.snd (Finset.mem_filter.mp hα).right) i).symm⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ heq => Subtype.ext (Subtype.mk.inj heq)) ?_ ?_
  · intro q _
    have hht : T.homologicalHeight q.val.state = d := by
      rw [q.property.left]; exact T.homologicalHeight_stateOfDeg deg
    refine ⟨⟨q.val, hht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by apply Subtype.ext; rfl⟩
    dsimp only [mn_pOfAlt]
    refine Prod.ext ?_ (funext fun i => (q.property.right i).symm)
    have h1 := T.degOfState_stateOfDeg deg (T.homologicalHeight_stateOfDeg deg)
    have h2 : T.degOfState (T.stateOfDeg deg) (T.homologicalHeight_stateOfDeg deg) =
        T.degOfState q.val.state hht := by
      have hq := q.property.left
      apply Subtype.ext; funext i; apply Subtype.ext
      simp only [OrientedTangleDiagram.degOfState, hq]
    exact h1.symm.trans h2
  · intro α hα
    exact mn_clean_hom_inv_term P T d (deg, κ) α (Finset.mem_filter.mp hα).right _

private theorem mn_clean_inv_hom_id (P : LeePlanarAlgebra R)
    (T : OrientedTangleDiagram k n) (d : ℤ) :
    mn_altToClean P T d ≫ mn_cleanToAlt P T d = 𝟙 (altColoredObj P T d) := by
  classical
  funext α₁ α₂
  rw [Mat_.comp_apply, Finset.sum_eq_single (mn_pOfAlt T d α₁)]
  · dsimp only [mn_cleanToAlt, mn_altToClean]
    rw [dite_eq_left rfl]
    by_cases hα : α₁ = α₂
    · subst hα
      rw [dite_eq_left rfl, Mat_.id_apply_self]
      apply Karoubi.hom_ext
      simp only [Karoubi.comp_f, Karoubi.id_f, mn_ofAlt, mn_toAlt, eqToHom_refl,
        Category.comp_id, Category.id_comp, Category.assoc, Iso.inv_hom_id_assoc, altColoredObj]
      exact P.coloringProj_idem _ _
    · rw [Mat_.id_apply_of_ne _ _ _ hα]
      by_cases hp : mn_pOfAlt T d α₁ = mn_pOfAlt T d α₂
      · rw [dite_eq_left hp]
        apply Karoubi.hom_ext
        have hst : α₁.val.state = α₂.val.state := by
          have hst' := congrArg T.stateOfDeg (congrArg Prod.fst hp)
          simpa [mn_pOfAlt, T.stateOfDeg_degOfState] using hst'
        have h_eqTo_f : ∀ {A B : Karoubi (P.Cat k)} (hAB : A = B),
            (eqToHom hAB).f = eqToHom (congrArg Karoubi.X hAB) ≫ B.p := by
          intro A B hAB; subst hAB; simp
        have hmid :
            ((eqToHom (congrArg (reducedCleanObj P T d).X hp) :
                (reducedCleanObj P T d).X (mn_pOfAlt T d α₁) ⟶
                  (reducedCleanObj P T d).X (mn_pOfAlt T d α₂)) ≫ mn_toAlt P T d α₂).f =
            eqToHom (congrArg Karoubi.X (congrArg (reducedCleanObj P T d).X hp)) ≫
              (mn_cleanObj_X_iso P T d α₂).hom ≫
              P.coloringProj (T.toTangleDiagram.gluedSmoothing α₂.val.state)
                (T.toTangleDiagram.altGlobalColoring α₂.val) := by
          rw [Karoubi.comp_f, h_eqTo_f, Category.assoc]
          have hpc := Karoubi.p_comp (mn_toAlt P T d α₂)
          simpa only [mn_toAlt] using
            congrArg (eqToHom (congrArg Karoubi.X
              (congrArg (reducedCleanObj P T d).X hp)) ≫ ·) hpc
        rw [Karoubi.comp_f, eqToHom_refl, Category.comp_id, hmid]
        dsimp only [mn_ofAlt]
        have hiso_cancel :
            (mn_cleanObj_X_iso P T d α₁).inv ≫
              eqToHom (congrArg Karoubi.X (congrArg (reducedCleanObj P T d).X hp)) ≫
              (mn_cleanObj_X_iso P T d α₂).hom =
            eqToHom (congrArg (T.toTangleDiagram.gluedObj P) hst) := by
          have hdeg : T.degOfState α₁.val.state α₁.property =
              T.degOfState α₂.val.state α₂.property := congrArg Prod.fst hp
          have hgen : ∀ (deg₁ deg₂ : DegTuple T.localLo T.localHi d) (hd : deg₁ = deg₂)
              (st₁ st₂ : SmoothingState n) (h₁ : T.stateOfDeg deg₁ = st₁)
              (h₂ : T.stateOfDeg deg₂ = st₂) (h12 : st₁ = st₂)
              (heqX : P.planarObj T.toTangleDiagram.toPlanarDiagram
                  (fun i => P.obj (Cob1.crossingSmoothing (T.stateOfDeg deg₁ i))) =
                P.planarObj T.toTangleDiagram.toPlanarDiagram
                  (fun i => P.obj (Cob1.crossingSmoothing (T.stateOfDeg deg₂ i)))),
              ((P.planarObjIso T.toTangleDiagram.toPlanarDiagram
                    (fun i => Cob1.crossingSmoothing (T.stateOfDeg deg₁ i))).trans
                  (eqToIso (congrArg (T.toTangleDiagram.gluedObj P) h₁))).inv ≫
                eqToHom heqX ≫
                ((P.planarObjIso T.toTangleDiagram.toPlanarDiagram
                    (fun i => Cob1.crossingSmoothing (T.stateOfDeg deg₂ i))).trans
                  (eqToIso (congrArg (T.toTangleDiagram.gluedObj P) h₂))).hom =
              eqToHom (congrArg (T.toTangleDiagram.gluedObj P) h12) := by
            intro deg₁ deg₂ hd st₁ st₂ h₁ h₂ h12 heqX
            subst hd; subst h₁; subst h₂
            simp only [Iso.trans_inv, Iso.trans_hom, eqToIso_refl, Iso.refl_inv, Iso.refl_hom,
              eqToHom_refl, Category.id_comp, Category.comp_id, Iso.inv_hom_id]
          exact hgen _ _ hdeg α₁.val.state α₂.val.state
            (T.stateOfDeg_degOfState α₁.val.state α₁.property)
            (T.stateOfDeg_degOfState α₂.val.state α₂.property) hst
            (congrArg Karoubi.X (congrArg (reducedCleanObj P T d).X hp))
        rw [Category.assoc, ← Category.assoc (mn_cleanObj_X_iso P T d α₁).inv,
          ← Category.assoc ((mn_cleanObj_X_iso P T d α₁).inv ≫ _),
          Category.assoc (mn_cleanObj_X_iso P T d α₁).inv, hiso_cancel]
        have hzero : ∀ (st₁ st₂ : SmoothingState n) (hst : st₁ = st₂)
            (c₁ : (T.toTangleDiagram.gluedSmoothing st₁).Coloring)
            (c₂ : (T.toTangleDiagram.gluedSmoothing st₂).Coloring)
            (hne : hst ▸ c₁ ≠ c₂),
            P.coloringProj (T.toTangleDiagram.gluedSmoothing st₁) c₁ ≫
              eqToHom (congrArg (T.toTangleDiagram.gluedObj P) hst) ≫
              P.coloringProj (T.toTangleDiagram.gluedSmoothing st₂) c₂ = 0 := by
          intro st₁ st₂ hst c₁ c₂ hne; subst hst
          simpa using P.coloringProj_mul_ne _ hne
        exact hzero α₁.val.state α₂.val.state hst
          (T.toTangleDiagram.altGlobalColoring α₁.val)
          (T.toTangleDiagram.altGlobalColoring α₂.val)
          (fun heq => hα (Subtype.ext
            (T.toTangleDiagram.altGlobalColoring_injective_of_state_eq hst rfl heq)))
      · rw [dite_eq_right hp, comp_zero]
  · intro p _ hp
    dsimp only [mn_altToClean]
    rw [dite_eq_right hp, zero_comp]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Degreewise isomorphism `reducedCleanObj P T d ≅ altColoredObj P T d` splitting each planar
alternating-colouring projection into its constituent global colouring projections via
`planarSmoothMap_altColoringProj_eq_sum`. -/
private noncomputable def reducedCleanObjIsoAltColored (P : LeePlanarAlgebra R)
    (T : OrientedTangleDiagram k n) (d : ℤ) :
    reducedCleanObj P T d ≅ altColoredObj P T d where
  hom := mn_cleanToAlt P T d
  inv := mn_altToClean P T d
  hom_inv_id := by
    classical
    funext p₁ p₂
    rw [Mat_.comp_apply]
    by_cases hp : p₁ = p₂
    · subst hp; rw [Mat_.id_apply_self]; exact mn_clean_hom_inv_diag P T d p₁
    · rw [Mat_.id_apply_of_ne _ _ _ hp]
      refine Finset.sum_eq_zero fun α _ => ?_
      dsimp only [mn_cleanToAlt, mn_altToClean]
      by_cases h1 : p₁ = mn_pOfAlt T d α
      · exact (congrArg _ (dite_eq_right fun h => hp (h1.trans h.symm))).trans comp_zero
      · exact (congrArg (· ≫ _) (dite_eq_right h1)).trans zero_comp
  inv_hom_id := mn_clean_inv_hom_id P T d

/-- Complex isomorphism between the planar tensor product of reduced single-crossing complexes
and `altColoredComplex P T`. -/
private noncomputable def reducedTensorIsoAltColored (P : LeePlanarAlgebra R)
    (T : OrientedTangleDiagram k n) :
    reducedTensorComplex P T ≅ altColoredComplex P T :=
  HomologicalComplex.Hom.isoOfComponents
    (fun d => (reducedTensorObjIsoClean P T d) ≪≫ (reducedCleanObjIsoAltColored P T d))
    (fun d₁ d₂ _ => by
      rw [reducedTensorComplex_d, altColoredComplex_d, zero_comp, comp_zero])

/-- **Theorem 1.2 (`thm:main`)**: over any commutative ring `R` with `2` invertible and for any
`P : LeePlanarAlgebra R`, the Khovanov-Lee complex `khovanovLeeComplex P T` of any oriented tangle
diagram `T` in `CochainComplex (Mat_ (Karoubi (P.Cat k))) ℤ` is homotopy equivalent to the
zero-differential complex `altColoredComplex P T` spanned by the alternately coloured smoothings
of `T`, with each alternately coloured smoothing `α` sitting in homological degree
`T.homologicalHeight α.state`. -/
noncomputable def khovanovLeeHomotopyEquivAltColored (P : LeePlanarAlgebra R)
    (T : OrientedTangleDiagram k n) :
    HomotopyEquiv (khovanovLeeComplex P T) (altColoredComplex P T) :=
  (P.planarTensorHomotopyEquiv T.toTangleDiagram.toPlanarDiagram
    T.localLo T.localHi
    (fun i => crossingKaroubiComplex_supported P (T.overPair i) (T.localLo i))
    (fun i => crossingReducedComplex_supported P (T.overPair i) (T.localLo i))
    (fun i => crossingHomotopyEquiv P (T.overPair i) (T.localLo i))).trans
    (HomotopyEquiv.ofIso (reducedTensorIsoAltColored P T))

/-- **Theorem 1.2 in `Kom(Karoubi (Mat_ (P.Cat k)))`**: transporting
`khovanovLeeHomotopyEquivAltColored` along the full, faithful, additive embedding
`matKaroubiToKaroubiMat (P.Cat k)`. -/
noncomputable def khovanovLeeHomotopyEquivAltColoredKaroubiMat (P : LeePlanarAlgebra R)
    (T : OrientedTangleDiagram k n) :
    HomotopyEquiv
      (((matKaroubiToKaroubiMat (P.Cat k)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (khovanovLeeComplex P T))
      (((matKaroubiToKaroubiMat (P.Cat k)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (altColoredComplex P T)) :=
  (matKaroubiToKaroubiMat (P.Cat k)).mapHomotopyEquiv
    (khovanovLeeHomotopyEquivAltColored P T)

/-- Natural isomorphism identifying the `toKaroubi (Mat_ (P.Cat k))`-image of the formal base
complex `khovanovLeeBaseComplex P T` in `CochainComplex (Mat_ (P.Cat k)) ℤ` with the
`matKaroubiToKaroubiMat (P.Cat k)`-image of `khovanovLeeComplex P T`. -/
noncomputable def toKaroubiKhovanovLeeBaseIso (P : LeePlanarAlgebra R)
    (T : OrientedTangleDiagram k n) :
    ((toKaroubi (Mat_ (P.Cat k))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (khovanovLeeBaseComplex P T) ≅
    ((matKaroubiToKaroubiMat (P.Cat k)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (khovanovLeeComplex P T) := by
  let D := T.toTangleDiagram.toPlanarDiagram
  let Kbase := fun i => crossingBaseComplex P (T.overPair i) (T.localLo i)
  let hKbase : ∀ i : Fin n, SupportedIn (T.localLo i) (T.localHi i) (Kbase i) :=
    fun i => crossingBaseComplex_supported P (T.overPair i) (T.localLo i)
  let hKkar : ∀ i : Fin n, SupportedIn (T.localLo i) (T.localHi i)
      (crossingKaroubiComplex P (T.overPair i) (T.localLo i)) :=
    fun i => crossingKaroubiComplex_supported P (T.overPair i) (T.localLo i)
  let eSlot := fun i => toKaroubiMatCrossingBaseIso P (T.overPair i) (T.localLo i)
  let eTensor :
      P.planarTensorComplex D T.localLo T.localHi
        (fun i => ((toKaroubiMat (P.Cat 2)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (Kbase i)) hKbase ≅
      khovanovLeeComplex P T :=
    P.planarTensorIso D T.localLo T.localHi hKbase hKkar eSlot
  exact (toKaroubiPlanarTensorBaseIso P D T.localLo T.localHi Kbase hKbase) ≪≫
    ((matKaroubiToKaroubiMat (P.Cat k)).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso eTensor

/-- **Theorem 1.2 directly on `toKaroubi (Mat_ (P.Cat k))` applied to `khovanovLeeBaseComplex`**:
the formal Khovanov-Lee complex of `T` in `Kom(Mat_ (P.Cat k))`, embedded into
`Kom(Karoubi (Mat_ (P.Cat k)))` via `toKaroubi`, is homotopy equivalent to the zero-differential
alternately-coloured complex. -/
noncomputable def khovanovLeeBaseHomotopyEquivAltColoredKaroubiMat (P : LeePlanarAlgebra R)
    (T : OrientedTangleDiagram k n) :
    HomotopyEquiv
      (((toKaroubi (Mat_ (P.Cat k))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (khovanovLeeBaseComplex P T))
      (((matKaroubiToKaroubiMat (P.Cat k)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (altColoredComplex P T)) :=
  (HomotopyEquiv.ofIso (toKaroubiKhovanovLeeBaseIso P T)).trans
    (khovanovLeeHomotopyEquivAltColoredKaroubiMat P T)

end MainTheorem

/-! ### Section 3: Lee's TQFT Functor on `Cob1` and the `2^c`-Dimensional Degeneration Theorem -/

section LeeDegeneration

universe u

variable {n : ℕ}

/-- The `R`-module assigned by the Lee TQFT to an object `P : Karoubi (Cob1 R 0)`: the submodule
of morphisms `x : ∅ ⟶ P.X` fixed by `P.p`, i.e. `{ x // x ≫ P.p = x }`. -/
noncomputable def leeKaroubiSubmodule (R : Type u) [CommRing R] [Invertible (2 : R)]
    (P : Karoubi (Cob1 R 0)) : Submodule R (Cob1.emptyObj (R := R) ⟶ P.X) where
  carrier := { x | x ≫ P.p = x }
  add_mem' {x y} hx hy := by
    change (x + y) ≫ P.p = x + y -- unfold carrier membership
    rw [Preadditive.add_comp, hx, hy]
  zero_mem' := zero_comp
  smul_mem' r {x} hx := by
    change (r • x) ≫ P.p = r • x -- unfold carrier membership
    rw [Linear.smul_comp, hx]

theorem mem_leeKaroubiSubmodule (R : Type u) [CommRing R] [Invertible (2 : R)]
    (P : Karoubi (Cob1 R 0)) (x : Cob1.emptyObj (R := R) ⟶ P.X) :
    x ∈ leeKaroubiSubmodule R P ↔ x ≫ P.p = x := by rfl

/-- The additive Lee TQFT functor `Mat_ (Karoubi (Cob1 R 0)) ⥤ ModuleCat.{u} R`, sending a formal
direct sum `M` to the product `∀ i : M.ι, leeKaroubiSubmodule R (M.X i)` and a matrix `f` to the
induced `R`-linear map. -/
noncomputable def leeTQFT (R : Type u) [CommRing R] [Invertible (2 : R)] :
    Mat_ (Karoubi (Cob1 R 0)) ⥤ ModuleCat.{u} R where
  obj M := ModuleCat.of R (∀ i : M.ι, leeKaroubiSubmodule R (M.X i))
  map {M N} f :=
    ModuleCat.ofHom
      { toFun := fun v j =>
          ⟨∑ i : M.ι, (v i).val ≫ (f i j).f, by
            change (∑ i : M.ι, (v i).val ≫ (f i j).f) ≫ (N.X j).p = _ -- unfold carrier
            rw [Preadditive.sum_comp]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Category.assoc, Karoubi.comp_p]⟩
        map_add' := fun v w => by
          funext j
          apply Subtype.ext
          -- Unfold submodule addition componentwise.
          change ∑ i : M.ι, ((v i).val + (w i).val) ≫ (f i j).f =
            (∑ i : M.ι, (v i).val ≫ (f i j).f) + (∑ i : M.ι, (w i).val ≫ (f i j).f)
          simp only [Preadditive.add_comp, Finset.sum_add_distrib]
        map_smul' := fun r v => by
          funext j
          apply Subtype.ext
          -- Unfold submodule scalar multiplication componentwise.
          change ∑ i : M.ι, (r • (v i).val) ≫ (f i j).f = r • ∑ i : M.ι, (v i).val ≫ (f i j).f
          simp only [Linear.smul_comp, Finset.smul_sum] }
  map_id M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext; intro v
    funext j
    apply Subtype.ext
    change (∑ i : M.ι, (v i).val ≫ (𝟙 M i j).f) = (v j).val -- unfold leeTQFT.map
    rw [Finset.sum_eq_single j]
    · rw [Mat_.id_apply_self, Karoubi.id_f]
      exact (v j).property
    · intro i _ hij
      rw [Mat_.id_apply_of_ne _ _ _ hij]
      exact comp_zero
    · intro h; exact absurd (Finset.mem_univ _) h
  map_comp {M N P} f g := by
    classical
    apply ModuleCat.hom_ext
    apply LinearMap.ext; intro v
    funext k
    apply Subtype.ext
    -- Unfold `leeTQFT.map` composition componentwise.
    change (∑ i : M.ι, (v i).val ≫ ((f ≫ g) i k).f) =
      ∑ j : N.ι, (∑ i : M.ι, (v i).val ≫ (f i j).f) ≫ (g j k).f
    have hsum_f : ∀ (i : M.ι) (s : Finset N.ι) (h : N.ι → (M.X i ⟶ P.X k)),
        (∑ j ∈ s, h j).f = ∑ j ∈ s, (h j).f := by
      intro i s h
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    simp only [Mat_.comp_apply, hsum_f, Karoubi.comp_f, Preadditive.comp_sum, Preadditive.sum_comp,
      Category.assoc]
    rw [Finset.sum_comm]

instance leeTQFT_additive (R : Type u) [CommRing R] [Invertible (2 : R)] :
    (leeTQFT R).Additive where
  map_add := by
    intro M N f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext; intro v
    funext j
    apply Subtype.ext
    -- Unfold `leeTQFT.map` on matrix sum componentwise.
    change ∑ i : M.ι, (v i).val ≫ ((f i j).f + (g i j).f) =
      (∑ i : M.ι, (v i).val ≫ (f i j).f) + (∑ i : M.ι, (v i).val ≫ (g i j).f)
    simp only [Preadditive.comp_add, Finset.sum_add_distrib]

/-- For any closed smoothing `S : Cob1 R 0` and colouring `c : S.smoothing.Coloring`, the Lee
module of the rank-1 colouring projection `karoubiImage (Cob1.coloringProj S c)` is canonically
isomorphic to `R`. -/
noncomputable def leeKaroubiSubmoduleColoringProjEquiv
    (R : Type u) [CommRing R] [Invertible (2 : R)]
    (S : Cob1 R 0) (c : S.smoothing.Coloring) :
    leeKaroubiSubmodule R (karoubiImage (Cob1.coloringProj S c) (Cob1.coloringProj_idem S c))
      ≃ₗ[R] R := by
  classical
  let idxOf : (c' : S.smoothing.Coloring) →
      BoundarySmoothing.CompatibleColoring Cob1.emptySmoothing S.smoothing :=
    fun c' => ⟨Fin.elim0, fun b => Fin.elim0 b, fun b => Fin.elim0 b, Fin.elim0, c'.circ⟩
  have hmem : ∀ (r : R),
      (⟨fun p => if p.circ₂ = c.circ then r else 0⟩ : Cob1.emptyObj (R := R) ⟶ S) ∈
        leeKaroubiSubmodule R
          (karoubiImage (Cob1.coloringProj S c) (Cob1.coloringProj_idem S c)) := by
    intro r
    -- Unfold `leeKaroubiSubmodule` membership on `karoubiImage`.
    change (⟨fun p => if p.circ₂ = c.circ then r else 0⟩ : Cob1.emptyObj (R := R) ⟶ S) ≫
        Cob1.coloringProj S c = _
    apply Cob1.toSymMatrix_injective
    funext bc x y
    rw [Cob1.toSymMatrix_comp_hom, Matrix.mul_apply]
    rw [Finset.sum_eq_single y]
    · rw [Cob1.toSymMatrix_coloringProj]
      by_cases hy : y.circ = c.circ
      · have hcy : (⟨bc, y.hbd, y.circ⟩ : S.smoothing.Coloring) = c := by
          ext s
          · exact Fin.elim0 s
          · exact congrFun hy s
        simp [hcy]
      · have hcy : (⟨bc, y.hbd, y.circ⟩ : S.smoothing.Coloring) ≠ c := fun h =>
          hy (congrArg BoundarySmoothing.Coloring.circ h)
        rw [ite_eq_right (fun h => hcy h.right), mul_zero]
        rw [Cob1.toSymMatrix_apply]
        simp [hy]
    · intro z _ hzy
      rw [Cob1.toSymMatrix_coloringProj, ite_eq_right (fun h => hzy h.left), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact
    { toFun := fun x => x.val.coeff (idxOf c)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun r => ⟨⟨fun p => if p.circ₂ = c.circ then r else 0⟩, hmem r⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        ext p
        by_cases hp : p.circ₂ = c.circ
        · simp only [hp, ↓reduceIte]
          congr 1
          rcases p with ⟨bd, h1, h2, c1, c2⟩
          dsimp only [idxOf] at hp ⊢
          subst hp
          have hbd : bd = Fin.elim0 := funext fun b => Fin.elim0 b
          have hc1 : c1 = Fin.elim0 := funext fun b => Fin.elim0 b
          subst hbd; subst hc1; rfl
        · simp only [hp, ↓reduceIte]
          have hsym := congrFun (congrFun (congrFun (congrArg Cob1.toSymMatrix hx) p.bd)
            ⟨p.hbd₁, p.circ₁⟩) ⟨p.hbd₂, p.circ₂⟩
          rw [Cob1.toSymMatrix_comp_hom, Matrix.mul_apply] at hsym
          have h0 : (∑ z : S.smoothing.ColoringAt p.bd,
              Cob1.toSymMatrix x p.bd ⟨p.hbd₁, p.circ₁⟩ z *
                Cob1.toSymMatrix (Cob1.coloringProj S c) p.bd z ⟨p.hbd₂, p.circ₂⟩) = 0 := by
            refine Finset.sum_eq_zero fun z _ => ?_
            rw [Cob1.toSymMatrix_coloringProj]
            have hne : ¬ (z = ⟨p.hbd₂, p.circ₂⟩ ∧
                (⟨p.bd, z.hbd, z.circ⟩ : S.smoothing.Coloring) = c) := by
              rintro ⟨rfl, hc⟩
              exact hp (congrArg BoundarySmoothing.Coloring.circ hc)
            rw [ite_eq_right hne, mul_zero]
          rw [h0] at hsym
          rw [Cob1.toSymMatrix_apply] at hsym
          let eRed : ℤ :=
            symExp Cob1.emptySmoothing S.smoothing p.bd p.hbd₁ p.hbd₂ p.circ₁ p.circ₂ .red
          let eGrn : ℤ :=
            symExp Cob1.emptySmoothing S.smoothing p.bd p.hbd₁ p.hbd₂ p.circ₁ p.circ₂ .green
          have hunit : IsUnit
              ((((QuadExt.alphaUnit (R := R) .red ^ eRed : (QuadExt R)ˣ) : QuadExt R) *
                ((QuadExt.alphaUnit (R := R) .green ^ eGrn : (QuadExt R)ˣ) : QuadExt R))) :=
            (Units.isUnit _).mul (Units.isUnit _)
          have hbase : QuadExt.ofBaseHom (x.coeff p) = 0 := by
            rw [mul_assoc] at hsym
            exact (hunit.mul_left_eq_zero).mp (by
              simpa only [mul_comm, eRed, eGrn] using hsym.symm)
          exact QuadExt.ofBaseHom_injective ((map_zero QuadExt.ofBaseHom).trans hbase.symm)
      right_inv := fun r => by simp [idxOf] }

/-- The Lee cochain complex of a closed oriented link diagram `L` with coefficients in `R`,
obtained by instantiating `khovanovLeeComplex` on `cob1LeePlanarAlgebra R` and applying
`leeTQFT R`. -/
noncomputable def leeChainComplex (R : Type u) [CommRing R] [Invertible (2 : R)]
    (L : OrientedTangleDiagram 0 n) : CochainComplex (ModuleCat.{u} R) ℤ :=
  ((leeTQFT R).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (khovanovLeeComplex (cob1LeePlanarAlgebra R) L)

theorem leeTQFT_obj (R : Type u) [CommRing R] [Invertible (2 : R)]
    (M : Mat_ (Karoubi (Cob1 R 0))) :
    (leeTQFT R).obj M = ModuleCat.of R (∀ i : M.ι, leeKaroubiSubmodule R (M.X i)) := by rfl

theorem leeTQFT_map_apply (R : Type u) [CommRing R] [Invertible (2 : R)]
    {M N : Mat_ (Karoubi (Cob1 R 0))} (f : M ⟶ N)
    (v : ∀ i : M.ι, leeKaroubiSubmodule R (M.X i)) (j : N.ι) :
    ((eqToHom (leeTQFT_obj R M).symm ≫ (leeTQFT R).map f ≫ eqToHom (leeTQFT_obj R N))
      v j).val = ∑ i : M.ι, (v i).val ≫ (f i j).f := by rfl

theorem leeChainComplex_X (R : Type u) [CommRing R] [Invertible (2 : R)]
    (L : OrientedTangleDiagram 0 n) (d : ℤ) :
    (leeChainComplex R L).X d =
      (leeTQFT R).obj ((khovanovLeeComplex (cob1LeePlanarAlgebra R) L).X d) := by rfl

theorem leeChainComplex_d (R : Type u) [CommRing R] [Invertible (2 : R)]
    (L : OrientedTangleDiagram 0 n) (d₁ d₂ : ℤ) :
    (leeChainComplex R L).d d₁ d₂ =
      eqToHom (leeChainComplex_X R L d₁) ≫
        (leeTQFT R).map ((khovanovLeeComplex (cob1LeePlanarAlgebra R) L).d d₁ d₂) ≫
        eqToHom (leeChainComplex_X R L d₂).symm := by
  -- Unfold `leeChainComplex` differential as `(leeTQFT R).map`.
  change (leeTQFT R).map _ = eqToHom rfl ≫ (leeTQFT R).map _ ≫ eqToHom rfl; simp

/-- The degree-`d` Lee homology of a closed oriented link diagram `L` with coefficients in `R`. -/
noncomputable abbrev leeHomology (R : Type u) [CommRing R] [Invertible (2 : R)]
    (L : OrientedTangleDiagram 0 n) (d : ℤ) : ModuleCat.{u} R :=
  (leeChainComplex R L).homology d

/-- **Lee's Degeneration Theorem (graded isomorphism)**: for any closed oriented link diagram `L`
and any commutative ring `R` with `2` invertible, the degree-`d` Lee homology `leeHomology R L d`
is isomorphic to the free `R`-module on all orientations `ω` of `L` whose tangle linking number
`L.tangleLinkingNumber ω` equals `d`. -/
noncomputable def leeHomologyIsoOrientations (R : Type u) [CommRing R] [Invertible (2 : R)]
    (L : OrientedTangleDiagram 0 n) (d : ℤ) :
    leeHomology R L d ≅
      ModuleCat.of R
        ({ ω : L.toTangleDiagram.Orientation // L.tangleLinkingNumber ω = d } → R) := by
  let P := cob1LeePlanarAlgebra R
  let F := (leeTQFT R).mapHomologicalComplex (ComplexShape.up ℤ)
  let eHom : HomotopyEquiv (leeChainComplex R L) (F.obj (altColoredComplex P L)) :=
    (leeTQFT R).mapHomotopyEquiv (khovanovLeeHomotopyEquivAltColored P L)
  have h1 : leeHomology R L d ≅ (F.obj (altColoredComplex P L)).homology d :=
    eHom.toHomologyIso d
  have hd_next : (F.obj (altColoredComplex P L)).d d (d + 1) = 0 := by
    change (leeTQFT R).map ((altColoredComplex P L).d d (d + 1)) = 0 -- unfold F.d
    rw [altColoredComplex_d]
    exact (leeTQFT R).map_zero _ _
  have hd_prev : (F.obj (altColoredComplex P L)).d (d - 1) d = 0 := by
    change (leeTQFT R).map ((altColoredComplex P L).d (d - 1) d) = 0 -- unfold F.d
    rw [altColoredComplex_d]
    exact (leeTQFT R).map_zero _ _
  have h2 : (F.obj (altColoredComplex P L)).homology d ≅ (F.obj (altColoredComplex P L)).X d :=
    ((F.obj (altColoredComplex P L)).isoHomologyι d (d + 1)
        ((ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel d (d + 1) from rfl)) hd_next) ≪≫
      ((F.obj (altColoredComplex P L)).pOpcyclesIso (d - 1) d
        ((ComplexShape.up ℤ).prev_eq'
          (show (ComplexShape.up ℤ).Rel (d - 1) d from sub_add_cancel d 1)) hd_prev).symm
  let eIdx : { α : L.toTangleDiagram.AltColoredSmoothing // L.homologicalHeight α.state = d } ≃
      { ω : L.toTangleDiagram.Orientation // L.tangleLinkingNumber ω = d } :=
    { toFun := fun α =>
        ⟨L.toTangleDiagram.altColoredSmoothingEquivOrientation α.1, by
          have h51 := L.homologicalHeight_eq_tangleLinkingNumber
            (L.toTangleDiagram.altColoredSmoothingEquivOrientation α.1)
          rw [← L.toTangleDiagram.altColoredSmoothingEquivOrientation_symm_apply,
            L.toTangleDiagram.altColoredSmoothingEquivOrientation.symm_apply_apply α.1] at h51
          exact h51.symm.trans α.2⟩
      invFun := fun ω =>
        ⟨L.toTangleDiagram.altColoredSmoothingEquivOrientation.symm ω.1, by
          rw [L.toTangleDiagram.altColoredSmoothingEquivOrientation_symm_apply]
          exact (L.homologicalHeight_eq_tangleLinkingNumber ω.1).trans ω.2⟩
      left_inv := fun α => Subtype.ext
        (L.toTangleDiagram.altColoredSmoothingEquivOrientation.left_inv α.1)
      right_inv := fun ω => Subtype.ext
        (L.toTangleDiagram.altColoredSmoothingEquivOrientation.right_inv ω.1) }
  let eLin1 :
      (∀ α : (altColoredObj P L d).ι, leeKaroubiSubmodule R ((altColoredObj P L d).X α)) ≃ₗ[R]
      ((altColoredObj P L d).ι → R) :=
    LinearEquiv.piCongrRight fun α =>
      let eqSub :
          leeKaroubiSubmodule R ((altColoredObj P L d).X α) ≃ₗ[R]
          leeKaroubiSubmodule R
            (karoubiImage
              (Cob1.coloringProj (⟨L.toTangleDiagram.gluedSmoothing α.1.state⟩ : Cob1 R 0)
                (L.toTangleDiagram.altGlobalColoring α.1))
              (Cob1.coloringProj_idem _ _)) :=
        { toFun := fun x => ⟨x.val, by
            -- Unfold `leeKaroubiSubmodule` carrier on `karoubiImage`.
            change x.val ≫ Cob1.coloringProj ⟨L.toTangleDiagram.gluedSmoothing α.val.state⟩
              (L.toTangleDiagram.altGlobalColoring α.val) = x.val
            rw [← cob1LeePlanarAlgebra_coloringProj R]
            exact x.property⟩
          invFun := fun x => ⟨x.val, by
            change x.val ≫ ((altColoredObj P L d).X α).p = x.val -- unfold carrier
            have hp : ((altColoredObj P L d).X α).p =
                Cob1.coloringProj ⟨L.toTangleDiagram.gluedSmoothing α.val.state⟩
                  (L.toTangleDiagram.altGlobalColoring α.val) :=
              cob1LeePlanarAlgebra_coloringProj R _ _
            rw [hp]
            exact x.property⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      eqSub.trans
        (leeKaroubiSubmoduleColoringProjEquiv R
          ⟨L.toTangleDiagram.gluedSmoothing α.1.state⟩
          (L.toTangleDiagram.altGlobalColoring α.1))
  let eLin2 :
      ((altColoredObj P L d).ι → R) ≃ₗ[R]
      ({ ω : L.toTangleDiagram.Orientation // L.tangleLinkingNumber ω = d } → R) :=
    LinearEquiv.funCongrLeft R R eIdx.symm
  exact h1 ≪≫ h2 ≪≫ (eLin1.trans eLin2).toModuleIso

/-- Every orientation of an `n`-crossing link diagram has tangle linking number in `[-n, n]`. -/
theorem tangleLinkingNumber_mem_Icc (L : OrientedTangleDiagram 0 n)
    (ω : L.toTangleDiagram.Orientation) :
    L.tangleLinkingNumber ω ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
  rw [Finset.mem_Icc, L.tangleLinkingNumber_def]
  have hlo : ∑ _i : Fin n, (-1 : ℤ) ≤
      ∑ i : Fin n, if L.isMixedCrossing ω i then L.crossingSign i else 0 := by
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · rcases L.crossingSign_eq_one_or_neg_one i with h | h <;> omega
    · omega
  have hhi : ∑ i : Fin n, (if L.isMixedCrossing ω i then L.crossingSign i else 0) ≤
      ∑ _i : Fin n, (1 : ℤ) := by
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · rcases L.crossingSign_eq_one_or_neg_one i with h | h <;> omega
    · omega
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg,
    mul_one] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- Lee homology is strictly zero outside `[-n, n]` over any commutative ring `R` with `2`
invertible (not merely zero `finrank`). -/
theorem isZero_leeHomology_of_not_mem (R : Type u) [CommRing R] [Invertible (2 : R)]
    (L : OrientedTangleDiagram 0 n) {d : ℤ} (hd : d ∉ Finset.Icc (-(n : ℤ)) (n : ℤ)) :
    IsZero (leeHomology R L d) := by
  have hemp : IsEmpty { ω : L.toTangleDiagram.Orientation // L.tangleLinkingNumber ω = d } :=
    ⟨fun ⟨ω, hω⟩ => hd (hω ▸ tangleLinkingNumber_mem_Icc L ω)⟩
  have hsub : Subsingleton
      ({ ω : L.toTangleDiagram.Orientation // L.tangleLinkingNumber ω = d } → R) :=
    inferInstance
  have hzero : IsZero (ModuleCat.of R
      ({ ω : L.toTangleDiagram.Orientation // L.tangleLinkingNumber ω = d } → R)) :=
    ModuleCat.isZero_iff_subsingleton.mpr hsub
  exact hzero.of_iso (leeHomologyIsoOrientations R L d)

/-- Lee homology in every degree is a finitely generated `R`-module (and finite-dimensional over a
field). -/
noncomputable instance moduleFinite_leeHomology (R : Type u) [CommRing R] [Invertible (2 : R)]
    (L : OrientedTangleDiagram 0 n) (d : ℤ) :
    Module.Finite R (leeHomology R L d) := by
  classical
  have : Fintype L.toTangleDiagram.Orientation :=
    Fintype.ofEquiv _ L.toTangleDiagram.altColoredSmoothingEquivOrientation
  exact Module.Finite.equiv (leeHomologyIsoOrientations R L d).toLinearEquiv.symm

/-- Over any field `K` with `2` invertible, the dimension of the degree-`d` Lee homology equals
the number of orientations of `L` with tangle linking number `d`. -/
theorem finrank_leeHomology_eq_card_orientations (K : Type u) [Field K] [Invertible (2 : K)]
    (L : OrientedTangleDiagram 0 n) (d : ℤ) :
    Module.finrank K (leeHomology K L d) =
      Nat.card { ω : L.toTangleDiagram.Orientation // L.tangleLinkingNumber ω = d } := by
  classical
  have : Fintype L.toTangleDiagram.Orientation :=
    Fintype.ofEquiv _ L.toTangleDiagram.altColoredSmoothingEquivOrientation
  have heq := (leeHomologyIsoOrientations K L d).toLinearEquiv.finrank_eq
  rw [heq, Module.finrank_pi, Nat.card_eq_fintype_card]

/-- **Lee's `2^c`-Dimensional Degeneration Theorem**: for any closed `c`-component oriented link
diagram `L` (`c = L.toTangleDiagram.componentCount`) over any field `K` with `2` invertible, the
Lee homology vanishes outside `[-n, n]` and its total dimension equals `2 ^ c`. -/
theorem sum_finrank_leeHomology_eq_two_pow (K : Type u) [Field K] [Invertible (2 : K)]
    (L : OrientedTangleDiagram 0 n) :
    ∑ d ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), Module.finrank K (leeHomology K L d) =
      2 ^ L.toTangleDiagram.componentCount := by
  classical
  have : Fintype L.toTangleDiagram.Orientation :=
    Fintype.ofEquiv _ L.toTangleDiagram.altColoredSmoothingEquivOrientation
  simp_rw [finrank_leeHomology_eq_card_orientations, Nat.card_eq_fintype_card]
  have hcard :
      ∑ d ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        Fintype.card { ω : L.toTangleDiagram.Orientation // L.tangleLinkingNumber ω = d } =
      Fintype.card L.toTangleDiagram.Orientation := by
    simp_rw [Fintype.card_subtype]
    rw [← Finset.card_biUnion]
    · congr 1
      ext ω
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨L.tangleLinkingNumber ω, tangleLinkingNumber_mem_Icc L ω, rfl⟩
    · intro d₁ _ d₂ _ hne
      change _root_.Disjoint _ _ -- unfold Set.PairwiseDisjoint
      rw [Finset.disjoint_left]
      intro ω h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hne (h1.right.symm.trans h2.right)
  rw [hcard, ← Nat.card_eq_fintype_card, L.toTangleDiagram.card_orientation]

/-- Lee homology vanishes outside `[-n, n]` (`finrank = 0`). -/
theorem finrank_leeHomology_eq_zero_of_not_mem (K : Type u) [Field K] [Invertible (2 : K)]
    (L : OrientedTangleDiagram 0 n) {d : ℤ} (hd : d ∉ Finset.Icc (-(n : ℤ)) (n : ℤ)) :
    Module.finrank K (leeHomology K L d) = 0 := by
  rw [finrank_leeHomology_eq_card_orientations]
  have : IsEmpty { ω : L.toTangleDiagram.Orientation // L.tangleLinkingNumber ω = d } :=
    ⟨fun ⟨ω, hω⟩ => hd (hω ▸ tangleLinkingNumber_mem_Icc L ω)⟩
  exact Nat.card_eq_zero.mpr (Or.inl this)

/-- Unclipped total Lee homology dimension over all `d : ℤ` (`∑ᶠ d : ℤ, finrank = 2 ^ c`). -/
theorem finsum_finrank_leeHomology_eq_two_pow (K : Type u) [Field K] [Invertible (2 : K)]
    (L : OrientedTangleDiagram 0 n) :
    ∑ᶠ d : ℤ, Module.finrank K (leeHomology K L d) =
      2 ^ L.toTangleDiagram.componentCount := by
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.Icc (-(n : ℤ)) (n : ℤ))]
  · exact sum_finrank_leeHomology_eq_two_pow K L
  · intro d hd
    by_contra hnot
    exact hd (finrank_leeHomology_eq_zero_of_not_mem K L hnot)

end LeeDegeneration

end Papers.arxiv_math_0606542
