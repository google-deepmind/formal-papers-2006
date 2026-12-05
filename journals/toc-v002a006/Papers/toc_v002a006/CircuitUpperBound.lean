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
public import Papers.toc_v002a006.ExplicitPoly
public import Papers.toc_v002a006.IntervalPartitions

import Cslib.Computability.Circuit.Depth
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Depth Syntactic Multilinear Arithmetic Circuit (Corollary 5.2)

This module formalizes Section 5.2 (Corollary 5.2) of Ran Raz, *Separation of Multilinear Circuit
and Formula Size* (Theory of Computing 2(6):121–135, 2006, `doi:10.4086/toc.2006.v002a006`),
constructing a bottom-up syntactic multilinear fan-in-2 arithmetic circuit of polynomial size and
depth `O((log n)^2)` computing `razPolyFin m F`.

## Main results

* `Papers.toc_v002a006.corollary_5_2`: over any commutative semiring `F`, `razPolyFin m F` is
  computed by a syntactic multilinear (hence multilinear) arithmetic circuit of size
  `≤ 8 * (2 * m + 1) ^ 16` and depth `≤ 1088 * (log (2 * m)) ^ 2` (for `m ≥ 1`).
-/

public section

namespace Papers.toc_v002a006

open Cslib.Circuits MvPolynomial

/-- Bit-length `⌈log₂(n + 1)⌉`: `0 ↦ 0`, `n + 1 ↦ bitLen ((n + 1) / 2) + 1`. -/
private def bitLen : ℕ → ℕ
  | 0 => 0
  | n + 1 => bitLen ((n + 1) / 2) + 1

private theorem lt_two_pow_bitLen (n : ℕ) : n < 2 ^ bitLen n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [bitLen]
    | succ k =>
      rw [bitLen, pow_succ]
      have h := ih ((k + 1) / 2) (Nat.div_lt_self (Nat.succ_pos k) (by omega))
      omega

private theorem two_pow_bitLen_le (n : ℕ) (hn : 1 ≤ n) : 2 ^ bitLen n ≤ 2 * n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => omega
    | succ k =>
      rw [bitLen, pow_succ]
      by_cases hk : k = 0
      · subst hk; simp [bitLen]
      · have hpos : 1 ≤ (k + 1) / 2 := by omega
        have h := ih ((k + 1) / 2) (Nat.div_lt_self (Nat.succ_pos k) (by omega)) hpos
        omega

/-- Recursion-level counter for `L(t)` shrinking by `3/4` per step. -/
private def levelOf : ℕ → ℕ
  | 0 => 0
  | s + 1 => levelOf (3 * (s + 1) / 4) + 1
termination_by s => s
decreasing_by omega

private theorem levelOf_mono {a b : ℕ} (hab : a ≤ b) : levelOf a ≤ levelOf b := by
  induction b using Nat.strong_induction_on generalizing a with
  | _ b ih =>
    cases a with
    | zero => rw [levelOf]; exact Nat.zero_le _
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        rw [levelOf, levelOf]
        exact Nat.succ_le_succ (ih (3 * (b' + 1) / 4) (by omega) (by omega))

private theorem levelOf_lt_of_three_quarters {a b : ℕ} (hb : 0 < b) (h : 4 * a ≤ 3 * b) :
    levelOf a + 1 ≤ levelOf b := by
  cases b with
  | zero => omega
  | succ b' =>
    rw [levelOf]
    exact Nat.succ_le_succ (levelOf_mono (by omega))

private theorem four_thirds_pow_levelOf_le (s : ℕ) (hs : 1 ≤ s) :
    ((4 / 3 : ℝ) ^ levelOf s) ≤ 4 * (s : ℝ) := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    cases s with
    | zero => omega
    | succ s' =>
      rw [levelOf, pow_succ]
      by_cases h1 : s' = 0
      · subst h1; simp [levelOf]; norm_num
      · have hpos : 1 ≤ 3 * (s' + 1) / 4 := by omega
        have hih := ih (3 * (s' + 1) / 4) (by omega) hpos
        have hmul : 4 * (3 * (s' + 1) / 4) ≤ 3 * (s' + 1) := by omega
        have hmulR : (4 : ℝ) * ((3 * (s' + 1) / 4 : ℕ) : ℝ) ≤ 3 * ((s' + 1 : ℕ) : ℝ) := by
          exact_mod_cast hmul
        calc (4 / 3 : ℝ) ^ levelOf (3 * (s' + 1) / 4) * (4 / 3)
            ≤ (4 * ((3 * (s' + 1) / 4 : ℕ) : ℝ)) * (4 / 3) :=
              mul_le_mul_of_nonneg_right hih (by norm_num)
          _ ≤ 4 * ((s' + 1 : ℕ) : ℝ) := by linarith

/-- Cast a wire from a smaller straight-line program to a larger one. -/
private def castWire {N g₁ g₂ : ℕ} (h : g₁ ≤ g₂) : Wire N g₁ → Wire N g₂
  | .input i => .input i
  | .gate k => .gate (k.castLE h)

private theorem castWire_refl {N g : ℕ} (w : Wire N g) : castWire le_rfl w = w := by
  cases w with
  | input _ => rfl
  | gate k => rfl

private theorem castWire_trans {N g₁ g₂ g₃ : ℕ} (h₁ : g₁ ≤ g₂) (h₂ : g₂ ≤ g₃) (w : Wire N g₁) :
    castWire h₂ (castWire h₁ w) = castWire (h₁.trans h₂) w := by
  cases w with
  | input _ => rfl
  | gate k => rfl

private theorem castWire_succ {N g : ℕ} (w : Wire N g) :
    castWire (Nat.le_succ g) w = w.castSucc := by
  cases w with
  | input _ => rfl
  | gate k => rfl

/-- A syntactic multilinear straight-line arithmetic program over `Fin N`. -/
private structure SynProg (F : Type*) (N : ℕ) where
  size : ℕ
  prog : Program (arithSignature F) N size
  syn : ∀ k : Fin size,
    match prog.lines k with
    | ⟨.mul, wires⟩ => Disjoint (prog.wireSupport (wires 0)) (prog.wireSupport (wires 1))
    | _ => True

/-- Monotone extension relation preserving wire traces, supports, and depths. -/
private structure ProgExt {F : Type*} [CommSemiring F] {N : ℕ}
    (P₁ P₂ : SynProg F N) : Prop where
  le : P₁.size ≤ P₂.size
  trace_eq : ∀ w : Wire N P₁.size,
    P₂.prog.trace (arithInterpretationWith F C) X (castWire le w) =
      P₁.prog.trace (arithInterpretationWith F C) X w
  support_eq : ∀ w : Wire N P₁.size,
    P₂.prog.wireSupport (castWire le w) = P₁.prog.wireSupport w
  depth_eq : ∀ w : Wire N P₁.size,
    P₂.prog.wireDepths (castWire le w) = P₁.prog.wireDepths w

private theorem ProgExt.refl {F : Type*} [CommSemiring F] {N : ℕ} (P : SynProg F N) :
    ProgExt P P where
  le := le_rfl
  trace_eq w := by rw [castWire_refl]
  support_eq w := by rw [castWire_refl]
  depth_eq w := by rw [castWire_refl]

private theorem ProgExt.trans {F : Type*} [CommSemiring F] {N : ℕ}
    {P₁ P₂ P₃ : SynProg F N} (h₁ : ProgExt P₁ P₂) (h₂ : ProgExt P₂ P₃) :
    ProgExt P₁ P₃ where
  le := h₁.le.trans h₂.le
  trace_eq w := by rw [← castWire_trans h₁.le h₂.le, h₂.trace_eq, h₁.trace_eq]
  support_eq w := by rw [← castWire_trans h₁.le h₂.le, h₂.support_eq, h₁.support_eq]
  depth_eq w := by rw [← castWire_trans h₁.le h₂.le, h₂.depth_eq, h₁.depth_eq]

private theorem wireDepths_gate_castSucc {F : Type*} {N g : ℕ}
    (p : Program (arithSignature F) N g) (line : Line (arithSignature F) N g)
    (w : Wire N g) :
    (p.gate line).wireDepths w.castSucc = p.wireDepths w := by
  cases w with
  | input _ => rfl
  | gate k => simp [Program.wireDepths, Program.depths]

private theorem wireDepths_gate_last {F : Type*} {N g : ℕ}
    (p : Program (arithSignature F) N g) (line : Line (arithSignature F) N g) :
    (p.gate line).wireDepths (.gate (Fin.last g)) = line.depth p.wireDepths := by
  simp [Program.wireDepths, Program.depths]

/-- Append one syntactic-multilinear gate to `P : SynProg F N`. -/
private def SynProg.addGate {F : Type*} {N : ℕ} (P : SynProg F N)
    (line : Line (arithSignature F) N P.size)
    (hsyn : match line with
      | ⟨.mul, wires⟩ => Disjoint (P.prog.wireSupport (wires 0)) (P.prog.wireSupport (wires 1))
      | _ => True) :
    SynProg F N where
  size := P.size + 1
  prog := P.prog.gate line
  syn k := by
    refine Fin.lastCases ?_ (fun j => ?_) k
    · rw [Program.lines_gate_last]
      rcases line with ⟨op, wires⟩
      cases op with
      | const _ => trivial
      | add => trivial
      | mul =>
        dsimp only [Line.mapWires] at hsyn ⊢
        simpa only [Function.comp_apply, Wire.Renaming.castSucc_apply,
          Program.wireSupport_gate_castSucc] using hsyn
    · rw [Program.lines_gate_castSucc]
      have hj := P.syn j
      generalize P.prog.lines j = oldLine at hj ⊢
      rcases oldLine with ⟨op, wires⟩
      cases op with
      | const _ => trivial
      | add => trivial
      | mul =>
        dsimp only [Line.mapWires] at hj ⊢
        simpa only [Function.comp_apply, Wire.Renaming.castSucc_apply,
          Program.wireSupport_gate_castSucc] using hj

private theorem ProgExt.addGate {F : Type*} [CommSemiring F] {N : ℕ}
    (P : SynProg F N) (line : Line (arithSignature F) N P.size)
    (hsyn : match line with
      | ⟨.mul, wires⟩ => Disjoint (P.prog.wireSupport (wires 0)) (P.prog.wireSupport (wires 1))
      | _ => True) :
    ProgExt P (P.addGate line hsyn) where
  le := Nat.le_succ P.size
  trace_eq w := by
    change (P.prog.gate line).trace _ _ (castWire (Nat.le_succ P.size) w) = _
    rw [castWire_succ]
    exact Program.trace_gate_castSucc P.prog line _ _ w
  support_eq w := by
    change (P.prog.gate line).wireSupport (castWire (Nat.le_succ P.size) w) = _
    rw [castWire_succ]
    exact Program.wireSupport_gate_castSucc P.prog line w
  depth_eq w := by
    change (P.prog.gate line).wireDepths (castWire (Nat.le_succ P.size) w) = _
    rw [castWire_succ]
    exact wireDepths_gate_castSucc P.prog line w

/-- Add a constant gate `c`. -/
private def buildConst {F : Type*} {N : ℕ} (P : SynProg F N) (c : F) :
    (P' : SynProg F N) × Wire N P'.size :=
  let line : Line (arithSignature F) N P.size := ⟨.const c, Fin.elim0⟩
  ⟨P.addGate line trivial, .gate (Fin.last P.size)⟩

private theorem buildConst_spec {F : Type*} [CommSemiring F] {N : ℕ} (P : SynProg F N) (c : F) :
    let res := buildConst P c
    res.1.size = P.size + 1 ∧
    ProgExt P res.1 ∧
    res.1.prog.trace (arithInterpretationWith F C) X res.2 = C c ∧
    res.1.prog.wireSupport res.2 = ∅ ∧
    res.1.prog.wireDepths res.2 = 1 := by
  refine ⟨rfl, ProgExt.addGate P _ trivial, ?_, ?_, ?_⟩
  · change (P.prog.gate ⟨.const c, Fin.elim0⟩).eval (arithInterpretationWith F C) X
      (Fin.last P.size) = C c
    rw [Program.eval_gate_last]
    rfl
  · change (P.prog.gate ⟨.const c, Fin.elim0⟩).wireSupport (.gate (Fin.last P.size)) = ∅
    rw [Program.wireSupport_gate_last]
    ext x
    simp [Line.inputSupport]
  · change (P.prog.gate ⟨.const c, Fin.elim0⟩).wireDepths (.gate (Fin.last P.size)) = 1
    rw [wireDepths_gate_last]
    rfl

/-- Add an addition gate `w₀ + w₁`. -/
private def buildAdd {F : Type*} {N : ℕ} (P : SynProg F N)
    (w₀ w₁ : Wire N P.size) : (P' : SynProg F N) × Wire N P'.size :=
  let line : Line (arithSignature F) N P.size := ⟨.add, ![w₀, w₁]⟩
  ⟨P.addGate line trivial, .gate (Fin.last P.size)⟩

private theorem buildAdd_spec {F : Type*} [CommSemiring F] {N : ℕ} (P : SynProg F N)
    (w₀ w₁ : Wire N P.size) :
    let res := buildAdd P w₀ w₁
    res.1.size = P.size + 1 ∧
    ProgExt P res.1 ∧
    res.1.prog.trace (arithInterpretationWith F C) X res.2 =
      P.prog.trace (arithInterpretationWith F C) X w₀ +
        P.prog.trace (arithInterpretationWith F C) X w₁ ∧
    res.1.prog.wireSupport res.2 = P.prog.wireSupport w₀ ∪ P.prog.wireSupport w₁ ∧
    res.1.prog.wireDepths res.2 = max (P.prog.wireDepths w₀) (P.prog.wireDepths w₁) + 1 := by
  refine ⟨rfl, ProgExt.addGate P _ trivial, ?_, ?_, ?_⟩
  · change (P.prog.gate ⟨.add, ![w₀, w₁]⟩).eval (arithInterpretationWith F C) X
      (Fin.last P.size) = _
    rw [Program.eval_gate_last]
    rfl
  · change (P.prog.gate ⟨.add, ![w₀, w₁]⟩).wireSupport (.gate (Fin.last P.size)) = _
    rw [Program.wireSupport_gate_last]
    ext x
    simp only [Line.mem_inputSupport, Finset.mem_union, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  · change (P.prog.gate ⟨.add, ![w₀, w₁]⟩).wireDepths (.gate (Fin.last P.size)) = _
    rw [wireDepths_gate_last]
    simp [Line.depth, Fin.foldl_succ]

/-- Add a multiplication gate `w₀ * w₁` whose inputs have disjoint variable supports. -/
private def buildMul {F : Type*} {N : ℕ} (P : SynProg F N)
    (w₀ w₁ : Wire N P.size)
    (hdisj : Disjoint (P.prog.wireSupport w₀) (P.prog.wireSupport w₁)) :
    (P' : SynProg F N) × Wire N P'.size :=
  let line : Line (arithSignature F) N P.size := ⟨.mul, ![w₀, w₁]⟩
  ⟨P.addGate line hdisj, .gate (Fin.last P.size)⟩

private theorem buildMul_spec {F : Type*} [CommSemiring F] {N : ℕ} (P : SynProg F N)
    (w₀ w₁ : Wire N P.size)
    (hdisj : Disjoint (P.prog.wireSupport w₀) (P.prog.wireSupport w₁)) :
    let res := buildMul P w₀ w₁ hdisj
    res.1.size = P.size + 1 ∧
    ProgExt P res.1 ∧
    res.1.prog.trace (arithInterpretationWith F C) X res.2 =
      P.prog.trace (arithInterpretationWith F C) X w₀ *
        P.prog.trace (arithInterpretationWith F C) X w₁ ∧
    res.1.prog.wireSupport res.2 = P.prog.wireSupport w₀ ∪ P.prog.wireSupport w₁ ∧
    res.1.prog.wireDepths res.2 = max (P.prog.wireDepths w₀) (P.prog.wireDepths w₁) + 1 := by
  refine ⟨rfl, ProgExt.addGate P _ hdisj, ?_, ?_, ?_⟩
  · change (P.prog.gate ⟨.mul, ![w₀, w₁]⟩).eval (arithInterpretationWith F C) X
      (Fin.last P.size) = _
    rw [Program.eval_gate_last]
    rfl
  · change (P.prog.gate ⟨.mul, ![w₀, w₁]⟩).wireSupport (.gate (Fin.last P.size)) = _
    rw [Program.wireSupport_gate_last]
    ext x
    simp only [Line.mem_inputSupport, Finset.mem_union, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  · change (P.prog.gate ⟨.mul, ![w₀, w₁]⟩).wireDepths (.gate (Fin.last P.size)) = _
    rw [wireDepths_gate_last]
    simp [Line.depth, Fin.foldl_succ]

/-- Result bundle for constructing a balanced binary addition tree over a list of wires `ws`. -/
private structure SumResult (F : Type*) [CommSemiring F] (N : ℕ) (P : SynProg F N)
    (ws : List (Wire N P.size)) where
  prog : SynProg F N
  wire : Wire N prog.size
  ext : ProgExt P prog
  size_le : prog.size ≤ P.size + if ws = [] then 1 else ws.length - 1
  trace_eq : prog.prog.trace (arithInterpretationWith F C) X wire =
    (ws.map fun w => P.prog.trace (arithInterpretationWith F C) X w).sum
  support_sub : ∀ S : Finset (Fin N), (∀ w ∈ ws, P.prog.wireSupport w ⊆ S) →
    prog.prog.wireSupport wire ⊆ S
  depth_le : ∀ D b : ℕ, 1 ≤ D → (∀ w ∈ ws, P.prog.wireDepths w ≤ D) → ws.length ≤ 2 ^ b →
    prog.prog.wireDepths wire ≤ D + b

/-- Construct a balanced binary addition tree over `ws` with exact size, trace, support, and
logarithmic-depth proofs. -/
private noncomputable def buildBalancedSumAux {F : Type*} [CommSemiring F] {N : ℕ}
    (n : ℕ) : ∀ (P : SynProg F N) (ws : List (Wire N P.size)), ws.length ≤ n →
      SumResult F N P ws := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro P ws hlen
    cases ws with
    | nil =>
      let res := buildConst P 0
      obtain ⟨hsz, hext, htr, hsup, hdep⟩ := buildConst_spec P 0
      have hsz' : res.1.size = P.size + 1 := hsz
      exact
        { prog := res.1
          wire := res.2
          ext := hext
          size_le := by simp [hsz']
          trace_eq := by simpa using htr
          support_sub := fun S _ => by rw [hsup]; exact Finset.empty_subset S
          depth_le := fun D b hD _ _ => by rw [hdep]; omega }
    | cons w₀ tail =>
      cases tail with
      | nil =>
        exact
          { prog := P
            wire := w₀
            ext := ProgExt.refl P
            size_le := by simp
            trace_eq := by simp
            support_sub := fun S hS => hS w₀ (by simp)
            depth_le := fun D b _ hD _ => by
              have := hD w₀ (by simp); omega }
      | cons w₁ rest =>
        let all := w₀ :: w₁ :: rest
        have hall_le : all.length ≤ n := hlen
        have hall_ge : 2 ≤ all.length := by simp [all]
        let k := all.length / 2
        let left := all.take k
        let right := all.drop k
        have hleft_len : left.length = k := List.length_take_of_le (by omega)
        have hright_len : right.length = all.length - k := List.length_drop
        have hleft_lt : left.length < n := by omega
        have hright_lt : right.length < n := by omega
        have hleft_ne : left ≠ [] := by intro h; simp [h] at hleft_len; omega
        have hright_ne : right ≠ [] := by intro h; simp [h] at hright_len; omega
        let r₁ := ih left.length hleft_lt P left le_rfl
        let right' := right.map (castWire r₁.ext.le)
        have hright'_len : right'.length = right.length := List.length_map _
        have hright'_ne : right' ≠ [] := by intro h; simp [right', hright_ne] at h
        let r₂ := ih right'.length (by omega) r₁.prog right' le_rfl
        let u₁ := castWire r₂.ext.le r₁.wire
        let res := buildAdd r₂.prog u₁ r₂.wire
        obtain ⟨hsz, hext3, htr3, hsup3, hdep3⟩ := buildAdd_spec r₂.prog u₁ r₂.wire
        have hext12 : ProgExt P r₂.prog := r₁.ext.trans r₂.ext
        have hext123 : ProgExt P res.1 := hext12.trans hext3
        refine
          { prog := res.1
            wire := res.2
            ext := hext123
            size_le := ?_
            trace_eq := ?_
            support_sub := ?_
            depth_le := ?_ }
        · have h1 := r₁.size_le
          have h2 := r₂.size_le
          simp only [hleft_ne, hright'_ne, ↓reduceIte, hright'_len] at h1 h2
          have hall_ne : all ≠ [] := List.cons_ne_nil _ _
          simp only [show (w₀ :: w₁ :: rest = []) = False from eq_false hall_ne, ↓reduceIte]
          change res.1.size ≤ P.size + (all.length - 1)
          have hsz' : res.1.size = r₂.prog.size + 1 := hsz
          omega
        · rw [htr3, r₂.ext.trace_eq, r₁.trace_eq, r₂.trace_eq]
          have hr_map : (right'.map fun w => r₁.prog.prog.trace (arithInterpretationWith F C) X w) =
              right.map fun w => P.prog.trace (arithInterpretationWith F C) X w := by
            simp only [right', List.map_map]
            refine List.map_congr_left fun w _ => ?_
            exact r₁.ext.trace_eq w
          rw [hr_map, ← List.sum_append, ← List.map_append, List.take_append_drop]
        · intro S hS
          rw [hsup3, r₂.ext.support_eq]
          refine Finset.union_subset ?_ ?_
          · exact r₁.support_sub S fun w hw => hS w (List.mem_of_mem_take hw)
          · refine r₂.support_sub S fun w' hw' => ?_
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'
            rw [r₁.ext.support_eq]
            exact hS w (List.mem_of_mem_drop hw)
        · intro D b hD hwd hpow
          cases b with
          | zero => simp at hpow
          | succ b' =>
            have hpow' : all.length ≤ 2 * 2 ^ b' := by
              rw [pow_succ'] at hpow; exact hpow
            have hl_pow : left.length ≤ 2 ^ b' := by omega
            have hr_pow : right'.length ≤ 2 ^ b' := by omega
            have hd1 : r₁.prog.prog.wireDepths r₁.wire ≤ D + b' :=
              r₁.depth_le D b' hD (fun w hw => hwd w (List.mem_of_mem_take hw)) hl_pow
            have hd2 : r₂.prog.prog.wireDepths r₂.wire ≤ D + b' :=
              r₂.depth_le D b' hD (fun w' hw' => by
                obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'
                rw [r₁.ext.depth_eq]
                exact hwd w (List.mem_of_mem_drop hw)) hr_pow
            rw [hdep3, r₂.ext.depth_eq]
            omega

/-- Depth budget for balanced addition trees over `validTriples t`:
`bSum m = bitLen ((2 * m + 1) ^ 12)`. -/
private def bSum (m : ℕ) : ℕ := bitLen ((2 * m + 1) ^ 12)

/-- `t.validTriples.card < 2 ^ bSum m`. -/
private theorem card_validTriples_lt_two_pow_bSum {m : ℕ} (t : IntervalPair (2 * m)) :
    t.validTriples.card < 2 ^ bSum m := by
  have h1 : t.validTriples.card ≤
      Fintype.card (IntervalPair (2 * m) × IntervalPair (2 * m) × IntervalPair (2 * m)) :=
    Finset.card_le_univ _
  have h2 := IntervalPair.card_le (2 * m)
  simp only [Fintype.card_prod] at h1
  have h3 : Fintype.card (IntervalPair (2 * m)) *
      (Fintype.card (IntervalPair (2 * m)) * Fintype.card (IntervalPair (2 * m))) ≤
      (2 * m + 1) ^ 12 := by
    calc _ ≤ (2 * m + 1) ^ 4 * ((2 * m + 1) ^ 4 * (2 * m + 1) ^ 4) :=
          Nat.mul_le_mul h2 (Nat.mul_le_mul h2 h2)
      _ = (2 * m + 1) ^ 12 := by ring
  exact lt_of_le_of_lt (h1.trans h3) (lt_two_pow_bitLen _)

/-- Invariant stating that a wire table `W` correctly computes `razPolyPair m F t` for all `t`
satisfying predicate `Done t`, with syntactic supports in `allowedVars m t` and depth
`≤ 2 + levelOf t.scaledL * (2 + bSum m)`. -/
private def TableValid {F : Type*} [CommSemiring F] (m : ℕ) (P : SynProg F (numVars m))
    (W : IntervalPair (2 * m) → Wire (numVars m) P.size)
    (Done : IntervalPair (2 * m) → Prop) : Prop :=
  ∀ t : IntervalPair (2 * m), Done t →
    P.prog.trace (arithInterpretationWith F C) X (W t) =
      MvPolynomial.rename (totalVarEquiv m) (razPolyPair m F t) ∧
    P.prog.wireSupport (W t) ⊆ (allowedVars m t).image (totalVarEquiv m) ∧
    P.prog.wireDepths (W t) ≤ 2 + levelOf t.scaledL * (2 + bSum m)

private theorem TableValid.cast {F : Type*} [CommSemiring F] {m : ℕ}
    {P₁ P₂ : SynProg F (numVars m)} {W : IntervalPair (2 * m) → Wire (numVars m) P₁.size}
    {Done : IntervalPair (2 * m) → Prop}
    (hvalid : TableValid m P₁ W Done) (hext : ProgExt P₁ P₂) :
    TableValid m P₂ (fun t => castWire hext.le (W t)) Done := by
  intro t ht
  obtain ⟨htr, hsup, hdep⟩ := hvalid t ht
  exact ⟨by rw [hext.trace_eq, htr], by rw [hext.support_eq]; exact hsup,
    by rw [hext.depth_eq]; exact hdep⟩

/-- Build the 4-factor product wire `y_{t, q} * f_{q.1} * f_{q.2.1} * f_{q.2.2}` for one valid
triple `q ∈ t.validTriples`, using 3 multiplication gates and adding depth at most `2`. -/
private noncomputable def buildTripleTerm {F : Type*} [CommSemiring F] {m : ℕ}
    (P : SynProg F (numVars m)) (W : IntervalPair (2 * m) → Wire (numVars m) P.size)
    (t : IntervalPair (2 * m)) (h4 : 4 ≤ t.length)
    (q : IntervalPair (2 * m) × IntervalPair (2 * m) × IntervalPair (2 * m))
    (hq : q ∈ t.validTriples)
    (hvalid : TableValid m P W fun u => u.scaledL < t.scaledL) :
    { r : (P' : SynProg F (numVars m)) × Wire (numVars m) P'.size //
      r.1.size = P.size + 3 ∧
      ProgExt P r.1 ∧
      r.1.prog.trace (arithInterpretationWith F C) X r.2 =
        MvPolynomial.rename (totalVarEquiv m)
          (MvPolynomial.X (.inr (t, q)) *
            razPolyPair m F q.1 * razPolyPair m F q.2.1 * razPolyPair m F q.2.2) ∧
      r.1.prog.wireSupport r.2 ⊆ (allowedVars m t).image (totalVarEquiv m) ∧
      r.1.prog.wireDepths r.2 ≤ 2 + (levelOf t.scaledL - 1) * (2 + bSum m) + 2 } := by
  classical
  have hlt := validTriples_scaledL_lt h4 hq
  have hsub := validTriples_toFinset_subset hq
  have hdisj := validTriples_disjoint hq
  have htpos : 0 < t.scaledL := by
    have := IntervalPair.three_mul_length_le_scaledL t; omega
  have h34 := IntervalPair.validTriples_scaledL_le_three_quarters hq
  have hlev1 : levelOf q.1.scaledL ≤ levelOf t.scaledL - 1 := by
    have := levelOf_lt_of_three_quarters htpos h34.1; omega
  have hlev2 : levelOf q.2.1.scaledL ≤ levelOf t.scaledL - 1 := by
    have := levelOf_lt_of_three_quarters htpos h34.2.1; omega
  have hlev3 : levelOf q.2.2.scaledL ≤ levelOf t.scaledL - 1 := by
    have := levelOf_lt_of_three_quarters htpos h34.2.2; omega
  obtain ⟨htr1, hsup1, hdep1⟩ := hvalid q.1 hlt.1
  obtain ⟨htr2, hsup2, hdep2⟩ := hvalid q.2.1 hlt.2.1
  obtain ⟨htr3, hsup3, hdep3⟩ := hvalid q.2.2 hlt.2.2
  have himg_disj : ∀ {A B : Finset (Fin (2 * m) ⊕ AuxVar m)}, Disjoint A B →
      Disjoint (A.image (totalVarEquiv m)) (B.image (totalVarEquiv m)) := by
    intro A B hAB
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hx2
    exact Finset.disjoint_left.mp hAB ha ((totalVarEquiv m).injective hab ▸ hb)
  let wy : Wire (numVars m) P.size := .input (totalVarEquiv m (.inr (t, q)))
  have hdy1 : Disjoint (P.prog.wireSupport wy) (P.prog.wireSupport (W q.1)) := by
    refine Disjoint.mono_right hsup1 ?_
    rw [Program.wireSupport_input, Finset.disjoint_singleton_left]
    intro hmem
    obtain ⟨v, hv, hvEq⟩ := Finset.mem_image.mp hmem
    have hEq := (totalVarEquiv m).injective hvEq
    exact notMem_allowedVars_of_scaledL_lt hlt.1 q (hEq ▸ hv)
  let m1 := buildMul P wy (W q.1) hdy1
  obtain ⟨hsz1, hext1, htr_m1, hsup_m1, hdep_m1⟩ := buildMul_spec P wy (W q.1) hdy1
  have hd23 : Disjoint (m1.1.prog.wireSupport (castWire hext1.le (W q.2.1)))
      (m1.1.prog.wireSupport (castWire hext1.le (W q.2.2))) := by
    rw [hext1.support_eq, hext1.support_eq]
    exact (himg_disj (disjoint_allowedVars hdisj.2.1)).mono hsup2 hsup3
  let m2 := buildMul m1.1 (castWire hext1.le (W q.2.1)) (castWire hext1.le (W q.2.2)) hd23
  obtain ⟨hsz2, hext2, htr_m2, hsup_m2, hdep_m2⟩ :=
    buildMul_spec m1.1 (castWire hext1.le (W q.2.1)) (castWire hext1.le (W q.2.2)) hd23
  have hsup_m1_sub : m1.1.prog.wireSupport m1.2 ⊆
      ({totalVarEquiv m (.inr (t, q))} ∪ (allowedVars m q.1).image (totalVarEquiv m)) := by
    rw [hsup_m1, Program.wireSupport_input]
    exact Finset.union_subset_union_right hsup1
  have hsup_m2_sub : m2.1.prog.wireSupport m2.2 ⊆
      ((allowedVars m q.2.1).image (totalVarEquiv m) ∪
        (allowedVars m q.2.2).image (totalVarEquiv m)) := by
    rw [hsup_m2, hext1.support_eq, hext1.support_eq]
    exact Finset.union_subset_union hsup2 hsup3
  have hd_final : Disjoint (m2.1.prog.wireSupport (castWire hext2.le m1.2))
      (m2.1.prog.wireSupport m2.2) := by
    rw [hext2.support_eq]
    refine Disjoint.mono hsup_m1_sub hsup_m2_sub ?_
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨?_, ?_⟩, himg_disj (disjoint_allowedVars hdisj.1),
      himg_disj (disjoint_allowedVars hdisj.2.2)⟩
    · rw [Finset.disjoint_singleton_left]
      intro hmem
      obtain ⟨v, hv, hvEq⟩ := Finset.mem_image.mp hmem
      exact notMem_allowedVars_of_scaledL_lt hlt.2.1 q ((totalVarEquiv m).injective hvEq ▸ hv)
    · rw [Finset.disjoint_singleton_left]
      intro hmem
      obtain ⟨v, hv, hvEq⟩ := Finset.mem_image.mp hmem
      exact notMem_allowedVars_of_scaledL_lt hlt.2.2 q ((totalVarEquiv m).injective hvEq ▸ hv)
  let m3 := buildMul m2.1 (castWire hext2.le m1.2) m2.2 hd_final
  obtain ⟨hsz3, hext3, htr_m3, hsup_m3, hdep_m3⟩ :=
    buildMul_spec m2.1 (castWire hext2.le m1.2) m2.2 hd_final
  have hsz_tot : m3.1.size = P.size + 3 := by
    change (buildMul m2.1 (castWire hext2.le m1.2) m2.2 hd_final).1.size = P.size + 3
    rw [hsz3]
    change (buildMul m1.1 (castWire hext1.le (W q.2.1)) (castWire hext1.le (W q.2.2)) hd23).1.size +
      1 = P.size + 3
    rw [hsz2]
    change (buildMul P wy (W q.1) hdy1).1.size + 1 + 1 = P.size + 3
    rw [hsz1]
  refine ⟨m3, hsz_tot, (hext1.trans hext2).trans hext3, ?_, ?_, ?_⟩
  · rw [htr_m3, hext2.trace_eq, htr_m1, htr_m2, hext1.trace_eq, hext1.trace_eq,
      Program.trace_input, htr1, htr2, htr3]
    simp only [map_mul, MvPolynomial.rename_X, mul_assoc]
  · rw [hsup_m3, hext2.support_eq]
    have hy_sub : ({totalVarEquiv m (.inr (t, q))} : Finset (Fin (numVars m))) ⊆
        (allowedVars m t).image (totalVarEquiv m) := by
      rw [Finset.singleton_subset_iff]
      exact Finset.mem_image.mpr ⟨.inr (t, q), mem_allowedVars_self h4 q, rfl⟩
    have h1_sub : (allowedVars m q.1).image (totalVarEquiv m) ⊆
        (allowedVars m t).image (totalVarEquiv m) :=
      Finset.image_subset_image (allowedVars_subset hsub.1 (le_of_lt hlt.1))
    have h2_sub : (allowedVars m q.2.1).image (totalVarEquiv m) ⊆
        (allowedVars m t).image (totalVarEquiv m) :=
      Finset.image_subset_image (allowedVars_subset hsub.2.1 (le_of_lt hlt.2.1))
    have h3_sub : (allowedVars m q.2.2).image (totalVarEquiv m) ⊆
        (allowedVars m t).image (totalVarEquiv m) :=
      Finset.image_subset_image (allowedVars_subset hsub.2.2 (le_of_lt hlt.2.2))
    exact Finset.union_subset
      (hsup_m1_sub.trans (Finset.union_subset hy_sub h1_sub))
      (hsup_m2_sub.trans (Finset.union_subset h2_sub h3_sub))
  · have hD1 : P.prog.wireDepths (W q.1) ≤ 2 + (levelOf t.scaledL - 1) * (2 + bSum m) :=
      hdep1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hlev1) 2)
    have hD2 : P.prog.wireDepths (W q.2.1) ≤ 2 + (levelOf t.scaledL - 1) * (2 + bSum m) :=
      hdep2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hlev2) 2)
    have hD3 : P.prog.wireDepths (W q.2.2) ≤ 2 + (levelOf t.scaledL - 1) * (2 + bSum m) :=
      hdep3.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hlev3) 2)
    have hdy0 : P.prog.wireDepths wy = 0 := rfl
    rw [hdep_m3, hext2.depth_eq, hdep_m1, hdep_m2, hext1.depth_eq, hext1.depth_eq, hdy0]
    omega

/-- Build wires for a list `qs` of valid triples of `t`, returning the updated program and wire
list. -/
private noncomputable def buildTripleList {F : Type*} [CommSemiring F] {m : ℕ}
    (t : IntervalPair (2 * m)) (h4 : 4 ≤ t.length) :
    ∀ (qs : List (IntervalPair (2 * m) × IntervalPair (2 * m) × IntervalPair (2 * m)))
      (_hqs : ∀ q ∈ qs, q ∈ t.validTriples)
      (P : SynProg F (numVars m))
      (W : IntervalPair (2 * m) → Wire (numVars m) P.size)
      (_hvalid : TableValid m P W fun u => u.scaledL < t.scaledL),
      { r : (P' : SynProg F (numVars m)) × List (Wire (numVars m) P'.size) //
        r.1.size ≤ P.size + 3 * qs.length ∧
        ProgExt P r.1 ∧
        r.2.length = qs.length ∧
        (r.2.map fun w => r.1.prog.trace (arithInterpretationWith F C) X w).sum =
          (qs.map fun q => MvPolynomial.rename (totalVarEquiv m)
            (MvPolynomial.X (.inr (t, q)) *
              razPolyPair m F q.1 * razPolyPair m F q.2.1 * razPolyPair m F q.2.2)).sum ∧
        (∀ w ∈ r.2, r.1.prog.wireSupport w ⊆ (allowedVars m t).image (totalVarEquiv m)) ∧
        (∀ w ∈ r.2, r.1.prog.wireDepths w ≤ 2 + (levelOf t.scaledL - 1) * (2 + bSum m) + 2) }
  | [], _, P, _, _ =>
      ⟨⟨P, []⟩, by simp, ProgExt.refl P, rfl, by simp, (fun _ h => by cases h),
        (fun _ h => by cases h)⟩
  | q :: qs, hqs, P, W, hvalid => by
      have hq : q ∈ t.validTriples := hqs q (by simp)
      have hqs' : ∀ q' ∈ qs, q' ∈ t.validTriples := fun q' h => hqs q' (by simp [h])
      let one := buildTripleTerm P W t h4 q hq hvalid
      obtain ⟨hsz1, hext1, htr1, hsup1, hdep1⟩ := one.2
      let W1 := fun u => castWire hext1.le (W u)
      have hvalid1 : TableValid m one.1.1 W1 fun u => u.scaledL < t.scaledL :=
        hvalid.cast hext1
      let rest := buildTripleList t h4 qs hqs' one.1.1 W1 hvalid1
      obtain ⟨hsz2, hext2, hlen2, htr2, hsup2, hdep2⟩ := rest.2
      let w0 := castWire hext2.le one.1.2
      refine ⟨⟨rest.1.1, w0 :: rest.1.2⟩, ?_, hext1.trans hext2, by simp [hlen2], ?_, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · simp only [List.map_cons, List.sum_cons, w0, hext2.trace_eq, htr1, htr2]
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hmem
        · rw [hext2.support_eq]; exact hsup1
        · exact hsup2 w hmem
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hmem
        · rw [hext2.depth_eq]; exact hdep1
        · exact hdep2 w hmem

/-- Helper: summing a function over `s.toList` equals `∑ x ∈ s, f x`. -/
private theorem list_map_sum_toList {α M : Type*} [AddCommMonoid M] (s : Finset α) (f : α → M) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

/-- Build a single wire computing `razPolyPair m F t` assuming all pairs with strictly smaller
`scaledL` are already present in `W`. -/
private noncomputable def buildPair {F : Type*} [CommSemiring F] {m : ℕ}
    (P : SynProg F (numVars m)) (W : IntervalPair (2 * m) → Wire (numVars m) P.size)
    (t : IntervalPair (2 * m))
    (hvalid : TableValid m P W fun u => u.scaledL < t.scaledL) :
    { r : (P' : SynProg F (numVars m)) × Wire (numVars m) P'.size //
      r.1.size ≤ P.size + 4 * t.validTriples.card + 3 ∧
      ProgExt P r.1 ∧
      r.1.prog.trace (arithInterpretationWith F C) X r.2 =
        MvPolynomial.rename (totalVarEquiv m) (razPolyPair m F t) ∧
      r.1.prog.wireSupport r.2 ⊆ (allowedVars m t).image (totalVarEquiv m) ∧
      r.1.prog.wireDepths r.2 ≤ 2 + levelOf t.scaledL * (2 + bSum m) } := by
  let _ : Decidable (Even t.length) := Classical.propDecidable _
  by_cases he : Even t.length
  · by_cases h0 : t.length = 0
    · let res := buildConst P 1
      obtain ⟨hsz, hext, htr, hsup, hdep⟩ := buildConst_spec P 1
      have hsz' : res.1.size = P.size + 1 := hsz
      refine ⟨res, by omega, hext, ?_, ?_, ?_⟩
      · rw [htr, razPolyPair_of_length_zero h0, map_one, map_one]
      · rw [hsup]; exact Finset.empty_subset _
      · rw [hdep]; omega
    · by_cases h2 : t.length = 2
      · have hcard2 : t.toFinset.card = 2 := by rw [← IntervalPair.length_eq_card, h2]
        have hex : ∃ a b : Fin (2 * m), a ≠ b ∧ t.toFinset = {a, b} :=
          Finset.card_eq_two.mp hcard2
        let a := Classical.choose hex
        let b := Classical.choose (Classical.choose_spec hex)
        have hab_spec : a ≠ b ∧ t.toFinset = {a, b} :=
          Classical.choose_spec (Classical.choose_spec hex)
        let r1 := buildConst P 1
        obtain ⟨hsz1, hext1, htr1, hsup1, hdep1⟩ := buildConst_spec P 1
        let wa : Wire (numVars m) r1.1.size := .input (totalVarEquiv m (.inl a))
        let wb : Wire (numVars m) r1.1.size := .input (totalVarEquiv m (.inl b))
        have hdab : Disjoint (r1.1.prog.wireSupport wa) (r1.1.prog.wireSupport wb) := by
          rw [Program.wireSupport_input, Program.wireSupport_input, Finset.disjoint_singleton]
          intro hEq
          exact hab_spec.1 (Sum.inl.inj ((totalVarEquiv m).injective hEq))
        let r2 := buildMul r1.1 wa wb hdab
        obtain ⟨hsz2, hext2, htr2, hsup2, hdep2⟩ := buildMul_spec r1.1 wa wb hdab
        let r3 := buildAdd r2.1 (castWire hext2.le r1.2) r2.2
        obtain ⟨hsz3, hext3, htr3, hsup3, hdep3⟩ :=
          buildAdd_spec r2.1 (castWire hext2.le r1.2) r2.2
        have hsz1' : r1.1.size = P.size + 1 := hsz1
        have hsz2' : r2.1.size = r1.1.size + 1 := hsz2
        have hsz3' : r3.1.size = r2.1.size + 1 := hsz3
        refine ⟨r3, by omega, (hext1.trans hext2).trans hext3, ?_, ?_, ?_⟩
        · rw [htr3, hext2.trace_eq, htr1, htr2, Program.trace_input, Program.trace_input,
            razPolyPair_of_length_two h2, hab_spec.2, Finset.prod_pair hab_spec.1]
          simp [map_add, map_mul, map_one]
        · rw [hsup3, hext2.support_eq, hsup1, Finset.empty_union, hsup2,
            Program.wireSupport_input, Program.wireSupport_input]
          intro x hx
          simp only [Finset.mem_union, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · refine Finset.mem_image.mpr ⟨.inl a, ?_, rfl⟩
            simp [mem_allowedVars_inl, hab_spec.2]
          · refine Finset.mem_image.mpr ⟨.inl b, ?_, rfl⟩
            simp [mem_allowedVars_inl, hab_spec.2]
        · have hda : r1.1.prog.wireDepths wa = 0 := rfl
          have hdb : r1.1.prog.wireDepths wb = 0 := rfl
          rw [hdep3, hext2.depth_eq, hdep1, hdep2, hda, hdb]
          omega
      · have h4 : 4 ≤ t.length := by obtain ⟨k, hk⟩ := he; omega
        have htpos : 0 < t.scaledL := by
          have := IntervalPair.three_mul_length_le_scaledL t; omega
        have hlev_pos : 1 ≤ levelOf t.scaledL := by
          cases hst : t.scaledL with
          | zero => omega
          | succ s' => rw [levelOf]; omega
        let qs := t.validTriples.toList
        have hqs_mem : ∀ q ∈ qs, q ∈ t.validTriples := fun q h => Finset.mem_toList.mp h
        rcases buildTripleList t h4 qs hqs_mem P W hvalid with
          ⟨⟨P_tl, ws_tl⟩, hsz_tl, hext_tl, hlen_tl, htr_tl, hsup_tl, hdep_tl⟩
        dsimp only at hsz_tl hext_tl hlen_tl htr_tl hsup_tl hdep_tl
        rcases buildBalancedSumAux ws_tl.length P_tl ws_tl le_rfl with
          ⟨P_sr, w_sr, hext_sr, hsz_sr, htr_sr, hsup_sr, hdep_sr⟩
        refine ⟨⟨P_sr, w_sr⟩, ?_, hext_tl.trans hext_sr, ?_, ?_, ?_⟩
        · dsimp only
          have hqlen : qs.length = t.validTriples.card := Finset.length_toList _
          split_ifs at hsz_sr <;> omega
        · dsimp only
          rw [htr_sr, htr_tl, razPolyPair_of_four_le he h4, map_sum, ← list_map_sum_toList]
        · dsimp only
          exact hsup_sr _ hsup_tl
        · dsimp only
          have hcard_pow : ws_tl.length ≤ 2 ^ bSum m := by
            rw [hlen_tl, Finset.length_toList]
            exact le_of_lt (card_validTriples_lt_two_pow_bSum t)
          have hdep_res := hdep_sr (2 + (levelOf t.scaledL - 1) * (2 + bSum m) + 2)
            (bSum m) (by omega) hdep_tl hcard_pow
          have hstep : 2 + (levelOf t.scaledL - 1) * (2 + bSum m) + 2 + bSum m =
              2 + levelOf t.scaledL * (2 + bSum m) := by
            have : levelOf t.scaledL = (levelOf t.scaledL - 1) + 1 := by omega
            conv_rhs => rw [this]
            ring
          exact hdep_res.trans (le_of_eq hstep)
  · let res := buildConst P 0
    obtain ⟨hsz, hext, htr, hsup, hdep⟩ := buildConst_spec P 0
    have hsz' : res.1.size = P.size + 1 := hsz
    refine ⟨res, by omega, hext, ?_, ?_, ?_⟩
    · rw [htr, razPolyPair_of_not_even he, map_zero, map_zero]
    · rw [hsup]; exact Finset.empty_subset _
    · rw [hdep]; omega

/-- Process a nodup list `ts` of interval pairs all at layer `scaledL = S`, adding their wires to
the table. -/
private noncomputable def buildLayerList {F : Type*} [CommSemiring F] {m : ℕ} (S : ℕ) :
    ∀ (ts : List (IntervalPair (2 * m)))
      (_hS : ∀ t ∈ ts, t.scaledL = S)
      (P : SynProg F (numVars m))
      (W : IntervalPair (2 * m) → Wire (numVars m) P.size)
      (Done : IntervalPair (2 * m) → Prop)
      (_hprev : ∀ u, u.scaledL < S → Done u)
      (_hvalid : TableValid m P W Done),
      { r : (P' : SynProg F (numVars m)) × (IntervalPair (2 * m) → Wire (numVars m) P'.size) //
        r.1.size ≤ P.size + (ts.map fun t => 4 * t.validTriples.card + 3).sum ∧
        ProgExt P r.1 ∧
        TableValid m r.1 r.2 fun u => Done u ∨ u ∈ ts }
  | [], _, P, W, _, _, hvalid =>
      ⟨⟨P, W⟩, by simp, ProgExt.refl P, fun u hu =>
        hvalid u (hu.elim id fun h => by cases h)⟩
  | t :: ts, hS, P, W, Done, hprev, hvalid => by
      classical
      have htS : t.scaledL = S := hS t (by simp)
      have htsS : ∀ u ∈ ts, u.scaledL = S := fun u h => hS u (by simp [h])
      have hvalid_lt : TableValid m P W fun u => u.scaledL < t.scaledL :=
        fun u hu => hvalid u (hprev u (htS ▸ hu))
      let res := buildPair P W t hvalid_lt
      obtain ⟨hsz1, hext1, htr1, hsup1, hdep1⟩ := res.2
      let W1 : IntervalPair (2 * m) → Wire (numVars m) res.1.1.size :=
        fun u => if u = t then res.1.2 else castWire hext1.le (W u)
      have hvalid1 : TableValid m res.1.1 W1 fun u => Done u ∨ u = t := by
        intro u hu
        by_cases hut : u = t
        · subst hut
          simpa [W1] using ⟨htr1, hsup1, hdep1⟩
        · have huD : Done u := hu.resolve_right hut
          have hcast := hvalid.cast hext1 u huD
          simpa [W1, hut] using hcast
      let rest := buildLayerList S ts htsS res.1.1 W1 (fun u => Done u ∨ u = t)
        (fun u hu => Or.inl (hprev u hu)) hvalid1
      obtain ⟨hsz2, hext2, hvalid2⟩ := rest.2
      refine ⟨rest.1, ?_, hext1.trans hext2, ?_⟩
      · simp only [List.map_cons, List.sum_cons]; omega
      · intro u hu
        refine hvalid2 u ?_
        rcases hu with hD | hmem
        · exact Or.inl (Or.inl hD)
        · rcases List.mem_cons.mp hmem with rfl | htail
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr htail

/-- Build a syntactic multilinear program computing `razPolyPair m F t` for all `t` with
`t.scaledL ≤ S`. -/
private noncomputable def buildUpTo {F : Type*} [CommSemiring F] (m : ℕ) :
    ∀ S : ℕ,
      { r : (P : SynProg F (numVars m)) × (IntervalPair (2 * m) → Wire (numVars m) P.size) //
        r.1.size ≤ 1 + ∑ t ∈ Finset.univ.filter (fun t : IntervalPair (2 * m) => t.scaledL ≤ S),
          (4 * t.validTriples.card + 3) ∧
        TableValid m r.1 r.2 fun t => t.scaledL ≤ S }
  | 0 => by
      let P0 : SynProg F (numVars m) := ⟨0, .empty, fun k => k.elim0⟩
      let init := buildConst P0 0
      obtain ⟨hsz0, _, _, _, _⟩ := buildConst_spec P0 0
      let layer := Finset.univ.filter fun t : IntervalPair (2 * m) => t.scaledL = 0
      let res := buildLayerList 0 layer.toList
        (fun t ht => (Finset.mem_filter.mp (Finset.mem_toList.mp ht)).2)
        init.1 (fun _ => init.2) (fun _ => False) (fun _ h => by omega) (fun _ h => False.elim h)
      obtain ⟨hsz, _, hvalid⟩ := res.2
      refine ⟨res.1, ?_, ?_⟩
      · have hsum := list_map_sum_toList layer (fun t => 4 * t.validTriples.card + 3)
        have hfilt : Finset.univ.filter (fun t : IntervalPair (2 * m) => t.scaledL ≤ 0) =
          layer := by
          ext t; simp [layer]
        rw [hfilt, ← hsum]
        have hP0 : init.1.size = 1 := by simpa [P0] using hsz0
        omega
      · intro t ht
        refine hvalid t (Or.inr (Finset.mem_toList.mpr ?_))
        simp [layer]; omega
  | S + 1 => by
      let prev := buildUpTo (F := F) m S
      obtain ⟨hsz_prev, hvalid_prev⟩ := prev.2
      let layer := Finset.univ.filter fun t : IntervalPair (2 * m) => t.scaledL = S + 1
      let res := buildLayerList (S + 1) layer.toList
        (fun t ht => (Finset.mem_filter.mp (Finset.mem_toList.mp ht)).2)
        prev.1.1 prev.1.2 (fun u => u.scaledL ≤ S) (fun _ h => by omega) hvalid_prev
      obtain ⟨hsz, _, hvalid⟩ := res.2
      refine ⟨res.1, ?_, ?_⟩
      · have hsum := list_map_sum_toList layer (fun t => 4 * t.validTriples.card + 3)
        have hdisj : Disjoint
            (Finset.univ.filter fun t : IntervalPair (2 * m) => t.scaledL ≤ S) layer := by
          rw [Finset.disjoint_left]
          intro t h1 h2
          simp only [layer, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          omega
        have hun : Finset.univ.filter (fun t : IntervalPair (2 * m) => t.scaledL ≤ S + 1) =
            (Finset.univ.filter fun t : IntervalPair (2 * m) => t.scaledL ≤ S) ∪ layer := by
          ext t
          simp only [layer, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        rw [hun, Finset.sum_union hdisj, ← hsum]
        omega
      · intro t ht
        refine hvalid t ?_
        by_cases hle : t.scaledL ≤ S
        · exact Or.inl hle
        · refine Or.inr (Finset.mem_toList.mpr ?_)
          simp only [layer, Finset.mem_filter, Finset.mem_univ, true_and]
          omega

/-- Sum of `t.validTriples.card` over all `t : IntervalPair (2 * m)` is at most `numAuxVars m`. -/
private theorem sum_card_validTriples_le_numAuxVars (m : ℕ) :
    ∑ t : IntervalPair (2 * m), t.validTriples.card ≤ numAuxVars m := by
  classical
  let s : Finset (AuxVar m) :=
    Finset.univ.biUnion fun t : IntervalPair (2 * m) => t.validTriples.image (fun q => (t, q))
  have hcard : s.card = ∑ t : IntervalPair (2 * m), t.validTriples.card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun t _ => ?_
      exact Finset.card_image_of_injective _ fun q₁ q₂ h => (Prod.mk.inj h).2
    · intro t₁ _ t₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ha1
      obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp ha2
      exact hne (Prod.mk.inj hEq).1.symm
  rw [← hcard]
  exact Finset.card_le_univ s

/-- Logarithmic depth bound: for `m ≥ 1`,
`2 + levelOf (IntervalPair.full (2 * m)).scaledL * (2 + bSum m) ≤ 1088 * (log (2 * m)) ^ 2`. -/
private theorem depth_bound_log_sq {m : ℕ} (hm : 1 ≤ m) :
    ((2 + levelOf (IntervalPair.full (2 * m)).scaledL * (2 + bSum m) : ℕ) : ℝ) ≤
      1088 * (Real.log (2 * m : ℕ)) ^ 2 := by
  have h2m_ge2 : (2 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * m)
  have hlog2_lo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
      have he : Real.exp 1 < 4 := by have := Real.exp_one_lt_d9; linarith only [this]
      nlinarith only [hsq, he, Real.exp_pos (1 / 2 : ℝ)]
    have := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 * m : ℕ) :=
    hlog2_lo.trans (Real.log_le_log (by norm_num) h2m_ge2)
  have hlog43_lo : (1 / 4 : ℝ) ≤ Real.log (4 / 3 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 4 by norm_num)
    have h2 : Real.log (4 / 3 : ℝ) = -Real.log (3 / 4 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    linarith only [h1, h2]
  have hlev_le : (levelOf (IntervalPair.full (2 * m)).scaledL : ℝ) ≤
      20 * Real.log (2 * m : ℕ) := by
    have hs_pos : 1 ≤ (IntervalPair.full (2 * m)).scaledL := by
      have h3 := IntervalPair.three_mul_length_le_scaledL (IntervalPair.full (2 * m))
      rw [IntervalPair.length_full] at h3
      omega
    have h4s_le : 4 * (IntervalPair.full (2 * m)).scaledL ≤ (2 * m) ^ 5 := by
      have hle := IntervalPair.scaledL_le (IntervalPair.full (2 * m))
      rw [IntervalPair.length_full] at hle
      have h2m_pow : 16 * (2 * m) ≤ (2 * m) ^ 5 := by
        have h1 : 16 ≤ (2 * m) ^ 4 := by
          have : 2 ^ 4 ≤ (2 * m) ^ 4 := Nat.pow_le_pow_left (by omega) 4
          norm_num at this; exact this
        calc 16 * (2 * m) ≤ (2 * m) ^ 4 * (2 * m) := Nat.mul_le_mul_right _ h1
          _ = (2 * m) ^ 5 := by ring
      omega
    have hpow := four_thirds_pow_levelOf_le (IntervalPair.full (2 * m)).scaledL hs_pos
    have h4s_leR : (4 * ((IntervalPair.full (2 * m)).scaledL : ℝ)) ≤
        ((2 * m : ℕ) : ℝ) ^ (5 : ℕ) := by
      have hcast : ((4 * (IntervalPair.full (2 * m)).scaledL : ℕ) : ℝ) ≤
          (((2 * m) ^ 5 : ℕ) : ℝ) := Nat.cast_le.mpr h4s_le
      simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using hcast
    have hlog := Real.log_le_log (by positivity) (hpow.trans h4s_leR)
    rw [Real.log_pow, Real.log_pow] at hlog
    have hlev_nn : (0 : ℝ) ≤ levelOf (IntervalPair.full (2 * m)).scaledL := Nat.cast_nonneg _
    nlinarith only [hlog, hlog43_lo, hlev_nn]
  have hbSum_le : (bSum m : ℝ) ≤ 50 * Real.log (2 * m : ℕ) := by
    have h1 : 1 ≤ (2 * m + 1) ^ 12 := Nat.one_le_pow 12 _ (by omega)
    have hpow := two_pow_bitLen_le ((2 * m + 1) ^ 12) h1
    have h2n_le : 2 * (2 * m + 1) ^ 12 ≤ (2 * m) ^ 25 := by
      have hbase : 2 * m + 1 ≤ (2 * m) ^ 2 := by nlinarith only [hm]
      calc 2 * (2 * m + 1) ^ 12
          ≤ (2 * m) * ((2 * m) ^ 2) ^ 12 :=
            Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hbase 12)
        _ = (2 * m) ^ 25 := by ring
    have hpowR : (2 : ℝ) ^ bSum m ≤ ((2 * m : ℕ) : ℝ) ^ (25 : ℕ) := by
      have hcast : ((2 ^ bSum m : ℕ) : ℝ) ≤ (((2 * m) ^ 25 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (hpow.trans h2n_le)
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast
    have hlog := Real.log_le_log (by positivity) hpowR
    rw [Real.log_pow, Real.log_pow] at hlog
    simp only [Nat.cast_ofNat] at hlog
    have hb_nn : (0 : ℝ) ≤ bSum m := Nat.cast_nonneg _
    nlinarith only [hlog, hlog2_lo, hb_nn]
  have hcast_lhs : ((2 + levelOf (IntervalPair.full (2 * m)).scaledL * (2 + bSum m) : ℕ) : ℝ) =
      2 + (levelOf (IntervalPair.full (2 * m)).scaledL : ℝ) * (2 + (bSum m : ℝ)) := by
    push_cast; rfl
  rw [hcast_lhs]
  have h1 : (levelOf (IntervalPair.full (2 * m)).scaledL : ℝ) * (2 + (bSum m : ℝ)) ≤
      (20 * Real.log (2 * m : ℕ)) * (54 * Real.log (2 * m : ℕ)) := by
    have hnn2 : 0 ≤ 2 + (bSum m : ℝ) := by positivity
    exact mul_le_mul hlev_le (by linarith only [hbSum_le, hlog_ge]) hnn2 (by positivity)
  nlinarith only [h1, hlog_ge]

/-- **Corollary 5.2**: For every `m : ℕ` and every commutative semiring `F`, there exists a
syntactic multilinear (hence semantically multilinear) arithmetic circuit `c` over `F` computing
`razPolyFin m F` with `c.size ≤ 8 * (2 * m + 1) ^ 16`, depth `≤ 2` when `m = 0`, and
`c.depth ≤ 1088 * (log (2 * m)) ^ 2` when `1 ≤ m`. -/
theorem corollary_5_2 {F : Type*} [CommSemiring F] (m : ℕ) :
    ∃ c : Circuit (arithSignature F) (numVars m) 1,
      CircuitIsSyntacticMultilinear c ∧
      CircuitIsMultilinear c ∧
      c.polynomial 0 = razPolyFin m F ∧
      c.size ≤ 8 * (2 * m + 1) ^ 16 ∧
      (m = 0 → c.depth ≤ 2) ∧
      (1 ≤ m → (c.depth : ℝ) ≤ 1088 * (Real.log (2 * m : ℕ)) ^ 2) := by
  classical
  let res := buildUpTo (F := F) m (8 * m)
  obtain ⟨hsz, hvalid⟩ := res.2
  have hfull_le : (IntervalPair.full (2 * m)).scaledL ≤ 8 * m := by
    have h1 := IntervalPair.scaledL_le (IntervalPair.full (2 * m))
    rw [IntervalPair.length_full] at h1
    omega
  obtain ⟨htr, _, hdep⟩ := hvalid (IntervalPair.full (2 * m)) hfull_le
  let c : Circuit (arithSignature F) (numVars m) 1 :=
    { size := res.1.1.size
      program := res.1.1.prog
      outputs := fun _ => res.1.2 (IntervalPair.full (2 * m)) }
  have hsyn : CircuitIsSyntacticMultilinear c := by
    intro k
    have hk := res.1.1.syn k
    dsimp only [c]
    generalize res.1.1.prog.lines k = line at hk ⊢
    rcases line with ⟨op, wires⟩
    cases op <;> exact hk
  have hcdep : c.depth = res.1.1.prog.wireDepths (res.1.2 (IntervalPair.full (2 * m))) :=
    le_antisymm (c.depth_le_iff.mpr fun _ => le_rfl) (c.outputDepths_le_depth 0)
  refine ⟨c, hsyn, hsyn.isMultilinear, ?_, ?_, ?_, ?_⟩
  · change c.program.trace (arithInterpretationWith F C) X
      (res.1.2 (IntervalPair.full (2 * m))) = razPolyFin m F
    exact htr
  · have hsum_le :
        ∑ t ∈ Finset.univ.filter (fun t : IntervalPair (2 * m) => t.scaledL ≤ 8 * m),
            (4 * t.validTriples.card + 3) ≤
          ∑ t : IntervalPair (2 * m), (4 * t.validTriples.card + 3) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hsum_eq : ∑ t : IntervalPair (2 * m), (4 * t.validTriples.card + 3) =
        4 * (∑ t : IntervalPair (2 * m), t.validTriples.card) +
          3 * Fintype.card (IntervalPair (2 * m)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, mul_comm (Fintype.card _)]
    have haux := sum_card_validTriples_le_numAuxVars m
    have hip := card_intervalPair_le_numAuxVars m
    have hbound := numAuxVars_le m
    have hpow_ge : 1 ≤ (2 * m + 1) ^ 16 := Nat.one_le_pow 16 _ (by omega)
    change res.1.1.size ≤ 8 * (2 * m + 1) ^ 16
    omega
  · intro hm0
    subst hm0
    rw [hcdep]
    have hsc0 : (IntervalPair.full 0).scaledL = 0 := by
      have h1 := IntervalPair.scaledL_le (IntervalPair.full 0)
      rw [IntervalPair.length_full] at h1; omega
    rw [hsc0, levelOf] at hdep
    simpa using hdep
  · intro hm
    rw [hcdep]
    exact (Nat.cast_le.mpr hdep).trans (depth_bound_log_sq hm)

end Papers.toc_v002a006
