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

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_math_0606542.ElementaryAlgebra
public import Papers.arxiv_math_0606542.Karoubi
public import Papers.arxiv_math_0606542.PlanarMatchings
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic
public import TauCeti.KnotTheory.PDCode.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases

/-!
# The Lee Cobordism Category `Cob_1(2k)` and Local Relations

This module formalizes the concrete planar-smoothing `{r, g}`-eigenbasis model `Cob1 R k` of
Bar-Natan's dotted cobordism category `Cob_1(2k)` modulo the four Lee local relations over any
commutative ring `R` in which `2` is invertible (verified in `PlanarAlgebra.lean` as an instance
of the abstract `LeePlanarAlgebra R` interface):

- Objects (`Cob1 R k`): planar smoothings `BoundarySmoothing k` with `2 * k` boundary points
  (carrying fixed-point-free cyclically non-crossing involutions `IsNonCrossing` on `Fin (2 * k)`)
  and `circles` closed circles.
- Morphisms (`S₁ ⟶ S₂`): elements of the free `R`-module on colourings of the closed 1-manifold
  `S₁ ∪_{2k} S₂` (the dotted-disk basis in the `{r, g}` eigenbasis of `A_1 = R[b]/(b^2 - 1)`).
- Composition is certified associative and unital via a faithful symmetric matrix embedding
  `toSymMatrix` into `Matrix` over `QuadExt R = R[u, v]/(u^2 - 2, v^2 + 2)`, using the
  permutation-sign parity law `Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount`.
- All four Lee local relations are proved:
  1. `sphere_eq_zero`: sphere without dots `= 0`.
  2. `dottedSphere_eq_one`: sphere with one dot `= 1`.
  3. `dotCircle_comp_dotCircle`: two dots `= 1`.
  4. `neck_cutting_circle`: cylinder `= (cap ≫ dot_cup) + (dot_cap ≫ cup)`.
- Dot endomorphisms (`dotBoundary`, `dotCircleAt`), colouring projections (`coloringProj`), and
  single-crossing saddles (`saddle`) are constructed, proving dot-sliding
  (`dotBoundary_comp_saddle`) and Footnote 3's double-saddle neck-cutting identity
  (`saddle_neck_cutting`), from which `LeePlanarAlgebra.lean` derives monochromatic saddle
  invertibility (`monoSaddleIso`) and mixed-saddle vanishing (`saddle_sandwiched_eq_zero`).
-/

public section

namespace Papers.arxiv_math_0606542

open CategoryTheory CategoryTheory.Idempotents Equiv Equiv.Perm TauCeti TauCeti.PDCode

/-- A planar smoothing with `2 * k` boundary points: a fixed-point-free non-crossing involution
`matching` on `Fin (2 * k)` together with `circles` closed circles. -/
@[ext]
structure BoundarySmoothing (k : ℕ) where
  /-- Involution pairing boundary points into arcs. -/
  matching : Perm (Fin (2 * k))
  /-- `matching` is an involution. -/
  matching_inv : ∀ b, matching (matching b) = b
  /-- `matching` has no fixed points. -/
  matching_ne : ∀ b, matching b ≠ b
  /-- `matching` is planar (cyclically non-crossing). -/
  matching_noncrossing : IsNonCrossing matching
  /-- Number of closed circles in the smoothing. -/
  circles : ℕ

namespace BoundarySmoothing

variable {k : ℕ} (S : BoundarySmoothing k)

@[simp]
theorem matching_matching (b : Fin (2 * k)) : S.matching (S.matching b) = b :=
  S.matching_inv b

/-- Every arc of a planar (non-crossing) smoothing connects an even boundary point to an odd
boundary point. -/
theorem matching_parity (b : Fin (2 * k)) :
    boundaryParity (S.matching b) = !boundaryParity b :=
  boundaryParity_of_isNonCrossing S.matching_inv S.matching_ne S.matching_noncrossing b

/-- A boundary colouring `bc : Fin (2 * k) → Color` is compatible with `S` when the two endpoints
of every arc of `S` carry the same colour. -/
@[expose] def CompatBoundary (bc : Fin (2 * k) → Color) : Prop :=
  ∀ b, bc (S.matching b) = bc b

instance (bc : Fin (2 * k) → Color) : Decidable (S.CompatBoundary bc) :=
  Fintype.decidableForallFintype

/-- A colouring of all components of `S` (arcs and closed circles) restricting to a fixed
boundary colouring `bc`. -/
@[ext]
structure ColoringAt (bc : Fin (2 * k) → Color) where
  /-- Compatibility of the fixed boundary colouring `bc` with the arc matching of `S`. -/
  hbd : S.CompatBoundary bc
  /-- Colour assigned to each closed circle of `S`. -/
  circ : Fin S.circles → Color

instance (bc : Fin (2 * k) → Color) : DecidableEq (S.ColoringAt bc) :=
  fun x y => decidable_of_iff (x.circ = y.circ)
    ⟨fun h => ColoringAt.ext h, fun h => congrArg ColoringAt.circ h⟩

instance (bc : Fin (2 * k) → Color) : Fintype (S.ColoringAt bc) :=
  if h : S.CompatBoundary bc then
    Fintype.ofEquiv (Fin S.circles → Color)
      { toFun := fun c => ⟨h, c⟩
        invFun := fun x => x.circ
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  else
    { elems := ∅
      complete := fun x => absurd x.hbd h }

/-- A full colouring of `S`: a compatible boundary colouring together with colours for the
closed circles. -/
@[ext]
structure Coloring where
  /-- Colour assigned to each boundary point of `S`. -/
  bd : Fin (2 * k) → Color
  /-- Compatibility of `bd` with the arc matching of `S`. -/
  hbd : S.CompatBoundary bd
  /-- Colour assigned to each closed circle of `S`. -/
  circ : Fin S.circles → Color

instance : DecidableEq S.Coloring :=
  fun x y => decidable_of_iff (x.bd = y.bd ∧ x.circ = y.circ)
    ⟨fun ⟨h1, h2⟩ => Coloring.ext h1 h2,
     fun h => ⟨congrArg Coloring.bd h, congrArg Coloring.circ h⟩⟩

instance : Fintype S.Coloring :=
  Fintype.ofEquiv
    (Σ _ : { bc : Fin (2 * k) → Color // S.CompatBoundary bc }, Fin S.circles → Color)
    { toFun := fun ⟨⟨bd, hbd⟩, circ⟩ => ⟨bd, hbd, circ⟩
      invFun := fun c => ⟨⟨c.bd, c.hbd⟩, c.circ⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- A compatible pair of colourings of `(S₁, S₂)`: a boundary colouring compatible with both
`S₁` and `S₂`, plus circle colourings for `S₁` and `S₂`. This indexes the dotted-disk eigenbasis
of `Hom_{Cob_1}(S₁, S₂)`. -/
@[ext]
structure CompatibleColoring (S₁ S₂ : BoundarySmoothing k) where
  /-- Common boundary colouring of `S₁` and `S₂`. -/
  bd : Fin (2 * k) → Color
  /-- Compatibility of `bd` with the arc matching of `S₁`. -/
  hbd₁ : S₁.CompatBoundary bd
  /-- Compatibility of `bd` with the arc matching of `S₂`. -/
  hbd₂ : S₂.CompatBoundary bd
  /-- Colour assigned to each closed circle of `S₁`. -/
  circ₁ : Fin S₁.circles → Color
  /-- Colour assigned to each closed circle of `S₂`. -/
  circ₂ : Fin S₂.circles → Color

/-- Number of closed circles of `S` coloured `κ`. -/
def circCount (c : Fin S.circles → Color) (κ : Color) : ℕ :=
  (Finset.univ.filter fun i : Fin S.circles => c i = κ).card

theorem circCount_def (c : Fin S.circles → Color) (κ : Color) :
    S.circCount c κ = (Finset.univ.filter fun i : Fin S.circles => c i = κ).card := by rfl

end BoundarySmoothing

/-! ### Even boundary points, loop permutation, and symmetric exponents -/

/-- Even boundary points of `Fin (2 * k)` coloured `κ` under `bc`. -/
abbrev EvenPt (k : ℕ) (bc : Fin (2 * k) → Color) (κ : Color) : Type :=
  { b : Fin (2 * k) // boundaryParity b = false ∧ bc b = κ }

/-- The arc-loop permutation `S₂.matching ∘ S₁.matching` restricted to `EvenPt k bc κ`. -/
def loopPerm {k : ℕ} (S₁ S₂ : BoundarySmoothing k) (bc : Fin (2 * k) → Color)
    (hbd₁ : S₁.CompatBoundary bc) (hbd₂ : S₂.CompatBoundary bc) (κ : Color) :
    Perm (EvenPt k bc κ) where
  toFun x :=
    ⟨S₂.matching (S₁.matching x.val),
      ⟨by rw [S₂.matching_parity, S₁.matching_parity, x.property.left]; rfl,
       by rw [hbd₂, hbd₁, x.property.right]⟩⟩
  invFun x :=
    ⟨S₁.matching (S₂.matching x.val),
      ⟨by rw [S₁.matching_parity, S₂.matching_parity, x.property.left]; rfl,
       by rw [hbd₁, hbd₂, x.property.right]⟩⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp

@[simp]
theorem loopPerm_apply {k : ℕ} (S₁ S₂ : BoundarySmoothing k) (bc : Fin (2 * k) → Color)
    (hbd₁ : S₁.CompatBoundary bc) (hbd₂ : S₂.CompatBoundary bc) (κ : Color)
    (x : EvenPt k bc κ) :
    (loopPerm S₁ S₂ bc hbd₁ hbd₂ κ x).val = S₂.matching (S₁.matching x.val) := by rfl

@[simp]
theorem loopPerm_self {k : ℕ} (S : BoundarySmoothing k) (bc : Fin (2 * k) → Color)
    (hbd : S.CompatBoundary bc) (κ : Color) :
    loopPerm S S bc hbd hbd κ = 1 := by
  ext x
  simp [loopPerm]

theorem loopPerm_comp {k : ℕ} (S₁ S₂ S₃ : BoundarySmoothing k) (bc : Fin (2 * k) → Color)
    (hbd₁ : S₁.CompatBoundary bc) (hbd₂ : S₂.CompatBoundary bc) (hbd₃ : S₃.CompatBoundary bc)
    (κ : Color) :
    loopPerm S₁ S₃ bc hbd₁ hbd₃ κ =
      loopPerm S₂ S₃ bc hbd₂ hbd₃ κ * loopPerm S₁ S₂ bc hbd₁ hbd₂ κ := by
  ext x
  simp [loopPerm]

/-- The symmetric `α_κ`-exponent for a compatible colouring pair `(c₁, c₂)` of `(S₁, S₂)`:
`k_κ - c_κ(S₁ ∪ S₂) - o_κ(S₁) - o_κ(S₂)`. -/
noncomputable def symExp {k : ℕ} (S₁ S₂ : BoundarySmoothing k) (bc : Fin (2 * k) → Color)
    (hbd₁ : S₁.CompatBoundary bc) (hbd₂ : S₂.CompatBoundary bc)
    (c₁ : Fin S₁.circles → Color) (c₂ : Fin S₂.circles → Color) (κ : Color) : ℤ :=
  (Fintype.card (EvenPt k bc κ) : ℤ) -
    (orbitCount (loopPerm S₁ S₂ bc hbd₁ hbd₂ κ) : ℤ) -
    (S₁.circCount c₁ κ : ℤ) -
    (S₂.circCount c₂ κ : ℤ)

theorem symExp_def {k : ℕ} (S₁ S₂ : BoundarySmoothing k) (bc : Fin (2 * k) → Color)
    (hbd₁ : S₁.CompatBoundary bc) (hbd₂ : S₂.CompatBoundary bc)
    (c₁ : Fin S₁.circles → Color) (c₂ : Fin S₂.circles → Color) (κ : Color) :
    symExp S₁ S₂ bc hbd₁ hbd₂ c₁ c₂ κ =
      (Fintype.card (EvenPt k bc κ) : ℤ) -
        (orbitCount (loopPerm S₁ S₂ bc hbd₁ hbd₂ κ) : ℤ) -
        (S₁.circCount c₁ κ : ℤ) -
        (S₂.circCount c₂ κ : ℤ) := by rfl

theorem symExp_self {k : ℕ} (S : BoundarySmoothing k) (bc : Fin (2 * k) → Color)
    (hbd : S.CompatBoundary bc) (c : Fin S.circles → Color) (κ : Color) :
    symExp S S bc hbd hbd c c κ = -(2 * (S.circCount c κ : ℤ)) := by
  unfold symExp
  rw [loopPerm_self, orbitCount_one, Nat.card_eq_fintype_card]
  omega

/-- Parity lemma: for any three compatible smoothings `S₁, S₂, S₃`, the sum of exponents
`symExp(S₁, S₂) + symExp(S₂, S₃) - symExp(S₁, S₃)` is even. -/
theorem even_symExp_comp {k : ℕ} (S₁ S₂ S₃ : BoundarySmoothing k) (bc : Fin (2 * k) → Color)
    (hbd₁ : S₁.CompatBoundary bc) (hbd₂ : S₂.CompatBoundary bc) (hbd₃ : S₃.CompatBoundary bc)
    (c₁ : Fin S₁.circles → Color) (c₂ : Fin S₂.circles → Color) (c₃ : Fin S₃.circles → Color)
    (κ : Color) :
    Even (symExp S₁ S₂ bc hbd₁ hbd₂ c₁ c₂ κ +
      symExp S₂ S₃ bc hbd₂ hbd₃ c₂ c₃ κ -
      symExp S₁ S₃ bc hbd₁ hbd₃ c₁ c₃ κ) := by
  let σ₁₂ := loopPerm S₁ S₂ bc hbd₁ hbd₂ κ
  let σ₂₃ := loopPerm S₂ S₃ bc hbd₂ hbd₃ κ
  let σ₁₃ := loopPerm S₁ S₃ bc hbd₁ hbd₃ κ
  have hmul : σ₁₃ = σ₂₃ * σ₁₂ := loopPerm_comp S₁ S₂ S₃ bc hbd₁ hbd₂ hbd₃ κ
  have hsign : Equiv.Perm.sign σ₁₃ = Equiv.Perm.sign σ₂₃ * Equiv.Perm.sign σ₁₂ := by
    rw [hmul, map_mul]
  rw [Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount,
    Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount,
    Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount, ← pow_add] at hsign
  have hpar : Even ((Fintype.card (EvenPt k bc κ) - orbitCount σ₁₃) +
      ((Fintype.card (EvenPt k bc κ) - orbitCount σ₂₃) +
        (Fintype.card (EvenPt k bc κ) - orbitCount σ₁₂))) := by
    have hval : ((-1 : ℤ) ^ (Fintype.card (EvenPt k bc κ) - orbitCount σ₁₃)) =
        ((-1 : ℤ) ^ ((Fintype.card (EvenPt k bc κ) - orbitCount σ₂₃) +
          (Fintype.card (EvenPt k bc κ) - orbitCount σ₁₂))) := by
      have := congrArg Units.val hsign
      simpa using this
    have haux : ∀ a b : ℕ, ((-1 : ℤ) ^ a = (-1 : ℤ) ^ b) → a % 2 = b % 2 := by
      intro a b hab
      have ha' := neg_one_pow_eq_pow_mod_two (R := ℤ) (n := a)
      have hb' := neg_one_pow_eq_pow_mod_two (R := ℤ) (n := b)
      rw [ha', hb'] at hab
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb
      · omega
      · rw [ha, hb] at hab; norm_num at hab
      · rw [ha, hb] at hab; norm_num at hab
      · omega
    have hmod := haux _ _ hval
    rw [Nat.even_iff]
    omega
  have hle12 : orbitCount σ₁₂ ≤ Fintype.card (EvenPt k bc κ) := by
    simpa [Nat.card_eq_fintype_card] using Equiv.Perm.orbitCount_le_card σ₁₂
  have hle23 : orbitCount σ₂₃ ≤ Fintype.card (EvenPt k bc κ) := by
    simpa [Nat.card_eq_fintype_card] using Equiv.Perm.orbitCount_le_card σ₂₃
  have hle13 : orbitCount σ₁₃ ≤ Fintype.card (EvenPt k bc κ) := by
    simpa [Nat.card_eq_fintype_card] using Equiv.Perm.orbitCount_le_card σ₁₃
  rcases hpar with ⟨t, ht⟩
  refine ⟨(t : ℤ) - (Fintype.card (EvenPt k bc κ) : ℤ) + (orbitCount σ₁₃ : ℤ) -
      (S₂.circCount c₂ κ : ℤ), ?_⟩
  unfold symExp
  dsimp only [σ₁₂, σ₂₃, σ₁₃] at ht hle12 hle23 hle13 ⊢
  omega

/-- Half-exponent in the composition formula of `Cob1 R k`. -/
noncomputable def compHalfExp {k : ℕ} (S₁ S₂ S₃ : BoundarySmoothing k) (bc : Fin (2 * k) → Color)
    (hbd₁ : S₁.CompatBoundary bc) (hbd₂ : S₂.CompatBoundary bc) (hbd₃ : S₃.CompatBoundary bc)
    (c₁ : Fin S₁.circles → Color) (c₂ : Fin S₂.circles → Color) (c₃ : Fin S₃.circles → Color)
    (κ : Color) : ℤ :=
  (symExp S₁ S₂ bc hbd₁ hbd₂ c₁ c₂ κ +
    symExp S₂ S₃ bc hbd₂ hbd₃ c₂ c₃ κ -
    symExp S₁ S₃ bc hbd₁ hbd₃ c₁ c₃ κ) / 2

theorem two_mul_compHalfExp {k : ℕ} (S₁ S₂ S₃ : BoundarySmoothing k) (bc : Fin (2 * k) → Color)
    (hbd₁ : S₁.CompatBoundary bc) (hbd₂ : S₂.CompatBoundary bc) (hbd₃ : S₃.CompatBoundary bc)
    (c₁ : Fin S₁.circles → Color) (c₂ : Fin S₂.circles → Color) (c₃ : Fin S₃.circles → Color)
    (κ : Color) :
    2 * compHalfExp S₁ S₂ S₃ bc hbd₁ hbd₂ hbd₃ c₁ c₂ c₃ κ =
      symExp S₁ S₂ bc hbd₁ hbd₂ c₁ c₂ κ +
      symExp S₂ S₃ bc hbd₂ hbd₃ c₂ c₃ κ -
      symExp S₁ S₃ bc hbd₁ hbd₃ c₁ c₃ κ := by
  rcases even_symExp_comp S₁ S₂ S₃ bc hbd₁ hbd₂ hbd₃ c₁ c₂ c₃ κ with ⟨m, hm⟩
  unfold compHalfExp
  omega

/-! ### The Lee Cobordism Category `Cob1 R k` -/

/-- Objects of the Lee cobordism category `Cob_1(2k)` over a commutative ring `R` (with `2`
invertible): planar smoothings with `2 * k` boundary points and a finite number of closed
circles. -/
@[ext]
structure Cob1 (R : Type*) (k : ℕ) where
  /-- Underlying combinatorial planar smoothing with `2 * k` boundary points. -/
  smoothing : BoundarySmoothing k

namespace Cob1

variable {R : Type*} [CommRing R] [Invertible (2 : R)] {k : ℕ}

/-- A morphism in `Cob1 R k` from `S₁` to `S₂` is an `R`-linear combination of dotted-disk
colouring basis elements indexed by `BoundarySmoothing.CompatibleColoring`. -/
@[ext]
structure Hom (S₁ S₂ : Cob1 R k) where
  /-- Scalar coefficient of each dotted-disk colouring basis morphism. -/
  coeff : BoundarySmoothing.CompatibleColoring S₁.smoothing S₂.smoothing → R

/-- The faithful symmetric matrix representation of a morphism `f : Hom S₁ S₂` over `QuadExt R`,
indexed by boundary colourings `bc : Fin (2 * k) → Color`. -/
noncomputable def toSymMatrix {S₁ S₂ : Cob1 R k} (f : Hom S₁ S₂)
    (bc : Fin (2 * k) → Color) :
    Matrix (S₁.smoothing.ColoringAt bc) (S₂.smoothing.ColoringAt bc) (QuadExt R) :=
  fun c₁ c₂ =>
    QuadExt.ofBaseHom (f.coeff ⟨bc, c₁.hbd, c₂.hbd, c₁.circ, c₂.circ⟩) *
      ((QuadExt.alphaUnit (R := R) .red ^
          symExp S₁.smoothing S₂.smoothing bc c₁.hbd c₂.hbd c₁.circ c₂.circ .red :
            (QuadExt R)ˣ) : QuadExt R) *
      ((QuadExt.alphaUnit (R := R) .green ^
          symExp S₁.smoothing S₂.smoothing bc c₁.hbd c₂.hbd c₁.circ c₂.circ .green :
            (QuadExt R)ˣ) : QuadExt R)

theorem toSymMatrix_apply {S₁ S₂ : Cob1 R k} (f : Hom S₁ S₂) (bc : Fin (2 * k) → Color)
    (c₁ : S₁.smoothing.ColoringAt bc) (c₂ : S₂.smoothing.ColoringAt bc) :
    toSymMatrix f bc c₁ c₂ =
      QuadExt.ofBaseHom (f.coeff ⟨bc, c₁.hbd, c₂.hbd, c₁.circ, c₂.circ⟩) *
      ((QuadExt.alphaUnit (R := R) .red ^
          symExp S₁.smoothing S₂.smoothing bc c₁.hbd c₂.hbd c₁.circ c₂.circ .red :
            (QuadExt R)ˣ) : QuadExt R) *
      ((QuadExt.alphaUnit (R := R) .green ^
          symExp S₁.smoothing S₂.smoothing bc c₁.hbd c₂.hbd c₁.circ c₂.circ .green :
            (QuadExt R)ˣ) : QuadExt R) := by rfl

/-- `toSymMatrix` is injective on morphisms of `Cob1 R k`. -/
theorem toSymMatrix_injective {S₁ S₂ : Cob1 R k} :
    Function.Injective (toSymMatrix (R := R) (S₁ := S₁) (S₂ := S₂)) := by
  intro f g h
  ext p
  have h1 := congrFun (congrFun (congrFun h p.bd) ⟨p.hbd₁, p.circ₁⟩) ⟨p.hbd₂, p.circ₂⟩
  simp only [toSymMatrix] at h1
  let ur : (QuadExt R)ˣ :=
    QuadExt.alphaUnit (R := R) .red ^
      symExp S₁.smoothing S₂.smoothing p.bd p.hbd₁ p.hbd₂ p.circ₁ p.circ₂ .red
  let ug : (QuadExt R)ˣ :=
    QuadExt.alphaUnit (R := R) .green ^
      symExp S₁.smoothing S₂.smoothing p.bd p.hbd₁ p.hbd₂ p.circ₁ p.circ₂ .green
  have h2 : ((ur * ug : (QuadExt R)ˣ) : QuadExt R) * QuadExt.ofBaseHom (f.coeff p) =
      ((ur * ug : (QuadExt R)ˣ) : QuadExt R) * QuadExt.ofBaseHom (g.coeff p) := by
    simpa [ur, ug, mul_assoc, mul_comm] using h1
  have h3 := (ur * ug).mul_right_inj.mp h2
  exact QuadExt.ofBaseHom_injective h3

/-- Identity morphism in `Cob1 R k` (vertical curtains on arcs and cylinders on circles). -/
noncomputable def idHom (S : Cob1 R k) : Hom S S where
  coeff p :=
    if p.circ₁ = p.circ₂ then
      ((Color.red.lambdaUnit (R := R) ^
        (S.smoothing.circCount p.circ₁ .red : ℤ) : Rˣ) : R) *
      ((Color.green.lambdaUnit (R := R) ^
        (S.smoothing.circCount p.circ₁ .green : ℤ) : Rˣ) : R)
    else 0

/-- Composition of morphisms in `Cob1 R k`. -/
noncomputable def compHom {S₁ S₂ S₃ : Cob1 R k} (f : Hom S₁ S₂) (g : Hom S₂ S₃) : Hom S₁ S₃ where
  coeff p :=
    if hbd₂ : S₂.smoothing.CompatBoundary p.bd then
      ∑ c₂ : Fin S₂.smoothing.circles → Color,
        f.coeff ⟨p.bd, p.hbd₁, hbd₂, p.circ₁, c₂⟩ *
        g.coeff ⟨p.bd, hbd₂, p.hbd₂, c₂, p.circ₂⟩ *
        ((Color.red.lambdaUnit (R := R) ^
          compHalfExp S₁.smoothing S₂.smoothing S₃.smoothing
            p.bd p.hbd₁ hbd₂ p.hbd₂ p.circ₁ c₂ p.circ₂ .red : Rˣ) : R) *
        ((Color.green.lambdaUnit (R := R) ^
          compHalfExp S₁.smoothing S₂.smoothing S₃.smoothing
            p.bd p.hbd₁ hbd₂ p.hbd₂ p.circ₁ c₂ p.circ₂ .green : Rˣ) : R)
    else 0

theorem toSymMatrix_id (S : Cob1 R k) (bc : Fin (2 * k) → Color) :
    toSymMatrix (idHom S) bc = (1 : Matrix (S.smoothing.ColoringAt bc) _ (QuadExt R)) := by
  funext c₁ c₂
  dsimp [toSymMatrix, idHom, Matrix.one_apply]
  by_cases h : c₁.circ = c₂.circ
  · have heq : c₁ = c₂ := BoundarySmoothing.ColoringAt.ext h
    subst heq
    simp only [↓reduceIte, symExp_self]
    rw [map_mul, ← QuadExt.alphaUnit_zpow_two_mul, ← QuadExt.alphaUnit_zpow_two_mul]
    have hmul_r :
        ((QuadExt.alphaUnit (R := R) .red ^
            (2 * (S.smoothing.circCount c₁.circ .red : ℤ)) : (QuadExt R)ˣ) : QuadExt R) *
        ((QuadExt.alphaUnit (R := R) .red ^
            (-(2 * (S.smoothing.circCount c₁.circ .red : ℤ))) : (QuadExt R)ˣ) : QuadExt R) = 1 := by
      rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
    have hmul_g :
        ((QuadExt.alphaUnit (R := R) .green ^
            (2 * (S.smoothing.circCount c₁.circ .green : ℤ)) : (QuadExt R)ˣ) : QuadExt R) *
        ((QuadExt.alphaUnit (R := R) .green ^
            (-(2 * (S.smoothing.circCount c₁.circ .green : ℤ))) :
              (QuadExt R)ˣ) : QuadExt R) = 1 := by
      rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
    calc _ =
        (((QuadExt.alphaUnit (R := R) .red ^
            (2 * (S.smoothing.circCount c₁.circ .red : ℤ)) : (QuadExt R)ˣ) : QuadExt R) *
          ((QuadExt.alphaUnit (R := R) .red ^
            (-(2 * (S.smoothing.circCount c₁.circ .red : ℤ))) : (QuadExt R)ˣ) : QuadExt R)) *
        (((QuadExt.alphaUnit (R := R) .green ^
            (2 * (S.smoothing.circCount c₁.circ .green : ℤ)) : (QuadExt R)ˣ) : QuadExt R) *
          ((QuadExt.alphaUnit (R := R) .green ^
            (-(2 * (S.smoothing.circCount c₁.circ .green : ℤ))) : (QuadExt R)ˣ) : QuadExt R)) := by
          ring
      _ = 1 * 1 := by rw [hmul_r, hmul_g]
      _ = 1 := mul_one 1
  · have hne : c₁ ≠ c₂ := fun heq => h (congrArg BoundarySmoothing.ColoringAt.circ heq)
    simp [h, hne]

theorem toSymMatrix_comp {S₁ S₂ S₃ : Cob1 R k} (f : Hom S₁ S₂) (g : Hom S₂ S₃)
    (bc : Fin (2 * k) → Color) :
    toSymMatrix (compHom f g) bc = toSymMatrix f bc * toSymMatrix g bc := by
  funext c₁ c₃
  rw [Matrix.mul_apply]
  dsimp [toSymMatrix, compHom]
  by_cases hbd₂ : S₂.smoothing.CompatBoundary bc
  · simp only [dite_eq_left hbd₂, map_sum, Finset.sum_mul]
    let e : (Fin S₂.smoothing.circles → Color) ≃ S₂.smoothing.ColoringAt bc :=
      { toFun := fun c₂ => ⟨hbd₂, c₂⟩
        invFun := fun x => x.circ
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun c₂ _ => ?_
    dsimp [e]
    simp only [map_mul, ← QuadExt.alphaUnit_zpow_two_mul, two_mul_compHalfExp]
    have hr :
        ((QuadExt.alphaUnit (R := R) .red ^
            (symExp S₁.smoothing S₂.smoothing bc c₁.hbd hbd₂ c₁.circ c₂ .red +
              symExp S₂.smoothing S₃.smoothing bc hbd₂ c₃.hbd c₂ c₃.circ .red -
              symExp S₁.smoothing S₃.smoothing bc c₁.hbd c₃.hbd c₁.circ c₃.circ .red) :
            (QuadExt R)ˣ) : QuadExt R) *
        ((QuadExt.alphaUnit (R := R) .red ^
            symExp S₁.smoothing S₃.smoothing bc c₁.hbd c₃.hbd c₁.circ c₃.circ .red :
            (QuadExt R)ˣ) : QuadExt R) =
        ((QuadExt.alphaUnit (R := R) .red ^
            symExp S₁.smoothing S₂.smoothing bc c₁.hbd hbd₂ c₁.circ c₂ .red :
            (QuadExt R)ˣ) : QuadExt R) *
        ((QuadExt.alphaUnit (R := R) .red ^
            symExp S₂.smoothing S₃.smoothing bc hbd₂ c₃.hbd c₂ c₃.circ .red :
            (QuadExt R)ˣ) : QuadExt R) := by
      rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add, sub_add_cancel]
    have hg :
        ((QuadExt.alphaUnit (R := R) .green ^
            (symExp S₁.smoothing S₂.smoothing bc c₁.hbd hbd₂ c₁.circ c₂ .green +
              symExp S₂.smoothing S₃.smoothing bc hbd₂ c₃.hbd c₂ c₃.circ .green -
              symExp S₁.smoothing S₃.smoothing bc c₁.hbd c₃.hbd c₁.circ c₃.circ .green) :
            (QuadExt R)ˣ) : QuadExt R) *
        ((QuadExt.alphaUnit (R := R) .green ^
            symExp S₁.smoothing S₃.smoothing bc c₁.hbd c₃.hbd c₁.circ c₃.circ .green :
            (QuadExt R)ˣ) : QuadExt R) =
        ((QuadExt.alphaUnit (R := R) .green ^
            symExp S₁.smoothing S₂.smoothing bc c₁.hbd hbd₂ c₁.circ c₂ .green :
            (QuadExt R)ˣ) : QuadExt R) *
        ((QuadExt.alphaUnit (R := R) .green ^
            symExp S₂.smoothing S₃.smoothing bc hbd₂ c₃.hbd c₂ c₃.circ .green :
            (QuadExt R)ˣ) : QuadExt R) := by
      rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add, sub_add_cancel]
    calc _ =
        QuadExt.ofBaseHom (f.coeff ⟨bc, c₁.hbd, hbd₂, c₁.circ, c₂⟩) *
        QuadExt.ofBaseHom (g.coeff ⟨bc, hbd₂, c₃.hbd, c₂, c₃.circ⟩) *
        (((QuadExt.alphaUnit (R := R) .red ^
            (symExp S₁.smoothing S₂.smoothing bc c₁.hbd hbd₂ c₁.circ c₂ .red +
              symExp S₂.smoothing S₃.smoothing bc hbd₂ c₃.hbd c₂ c₃.circ .red -
              symExp S₁.smoothing S₃.smoothing bc c₁.hbd c₃.hbd c₁.circ c₃.circ .red) :
            (QuadExt R)ˣ) : QuadExt R) *
          ((QuadExt.alphaUnit (R := R) .red ^
            symExp S₁.smoothing S₃.smoothing bc c₁.hbd c₃.hbd c₁.circ c₃.circ .red :
            (QuadExt R)ˣ) : QuadExt R)) *
        (((QuadExt.alphaUnit (R := R) .green ^
            (symExp S₁.smoothing S₂.smoothing bc c₁.hbd hbd₂ c₁.circ c₂ .green +
              symExp S₂.smoothing S₃.smoothing bc hbd₂ c₃.hbd c₂ c₃.circ .green -
              symExp S₁.smoothing S₃.smoothing bc c₁.hbd c₃.hbd c₁.circ c₃.circ .green) :
            (QuadExt R)ˣ) : QuadExt R) *
          ((QuadExt.alphaUnit (R := R) .green ^
            symExp S₁.smoothing S₃.smoothing bc c₁.hbd c₃.hbd c₁.circ c₃.circ .green :
            (QuadExt R)ˣ) : QuadExt R)) := by ring
      _ = _ := by rw [hr, hg]; ring
  · simp only [dite_eq_right hbd₂, map_zero, zero_mul]
    symm
    refine Finset.sum_eq_zero fun (x : S₂.smoothing.ColoringAt bc) _ => absurd x.hbd hbd₂

noncomputable instance : Category (Cob1 R k) where
  Hom := Hom
  id := idHom
  comp := compHom
  id_comp f := toSymMatrix_injective <| by
    funext bc
    rw [toSymMatrix_comp, toSymMatrix_id, Matrix.one_mul]
  comp_id f := toSymMatrix_injective <| by
    funext bc
    rw [toSymMatrix_comp, toSymMatrix_id, Matrix.mul_one]
  assoc f g h := toSymMatrix_injective <| by
    funext bc
    rw [toSymMatrix_comp, toSymMatrix_comp, toSymMatrix_comp, toSymMatrix_comp, Matrix.mul_assoc]

@[ext]
theorem hom_ext {S₁ S₂ : Cob1 R k} {f g : S₁ ⟶ S₂}
    (h : ∀ p, f.coeff p = g.coeff p) : f = g :=
  Hom.ext (funext h)

@[simp]
theorem toSymMatrix_id_hom (S : Cob1 R k) (bc : Fin (2 * k) → Color) :
    toSymMatrix (𝟙 S) bc = (1 : Matrix (S.smoothing.ColoringAt bc) _ (QuadExt R)) :=
  toSymMatrix_id S bc

@[simp]
theorem toSymMatrix_comp_hom {S₁ S₂ S₃ : Cob1 R k} (f : S₁ ⟶ S₂) (g : S₂ ⟶ S₃)
    (bc : Fin (2 * k) → Color) :
    toSymMatrix (f ≫ g) bc = toSymMatrix f bc * toSymMatrix g bc :=
  toSymMatrix_comp f g bc

/-! ### Preadditive and `R`-linear structure on `Cob1 R k` -/

instance (S₁ S₂ : Cob1 R k) : Zero (S₁ ⟶ S₂) := ⟨⟨fun _ => 0⟩⟩
instance (S₁ S₂ : Cob1 R k) : Add (S₁ ⟶ S₂) := ⟨fun f g => ⟨fun p => f.coeff p + g.coeff p⟩⟩
instance (S₁ S₂ : Cob1 R k) : Neg (S₁ ⟶ S₂) := ⟨fun f => ⟨fun p => -f.coeff p⟩⟩
instance (S₁ S₂ : Cob1 R k) : Sub (S₁ ⟶ S₂) := ⟨fun f g => ⟨fun p => f.coeff p - g.coeff p⟩⟩
instance (S₁ S₂ : Cob1 R k) : SMul R (S₁ ⟶ S₂) := ⟨fun r f => ⟨fun p => r * f.coeff p⟩⟩

@[simp] theorem zero_coeff {S₁ S₂ : Cob1 R k} (p) : (0 : S₁ ⟶ S₂).coeff p = 0 := by rfl
@[simp] theorem add_coeff {S₁ S₂ : Cob1 R k} (f g : S₁ ⟶ S₂) (p) :
    (f + g).coeff p = f.coeff p + g.coeff p := by rfl
@[simp] theorem neg_coeff {S₁ S₂ : Cob1 R k} (f : S₁ ⟶ S₂) (p) :
    (-f).coeff p = -f.coeff p := by rfl
@[simp] theorem sub_coeff {S₁ S₂ : Cob1 R k} (f g : S₁ ⟶ S₂) (p) :
    (f - g).coeff p = f.coeff p - g.coeff p := by rfl
@[simp] theorem smul_coeff {S₁ S₂ : Cob1 R k} (r : R) (f : S₁ ⟶ S₂) (p) :
    (r • f).coeff p = r * f.coeff p := by rfl

instance (S₁ S₂ : Cob1 R k) : AddCommGroup (S₁ ⟶ S₂) where
  add_assoc _ _ _ := by ext; simp [add_assoc]
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  add_comm _ _ := by ext; simp [add_comm]
  neg_add_cancel _ := by ext; simp
  sub_eq_add_neg _ _ := by ext; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance (S₁ S₂ : Cob1 R k) : Module R (S₁ ⟶ S₂) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_assoc]
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp [mul_add]
  add_smul _ _ _ := by ext; simp [add_mul]
  zero_smul _ := by ext; simp

theorem toSymMatrix_zero {S₁ S₂ : Cob1 R k} (bc : Fin (2 * k) → Color) :
    toSymMatrix (0 : S₁ ⟶ S₂) bc = 0 := by
  funext c₁ c₂
  simp [toSymMatrix]

theorem toSymMatrix_add {S₁ S₂ : Cob1 R k} (f g : S₁ ⟶ S₂) (bc : Fin (2 * k) → Color) :
    toSymMatrix (f + g) bc = toSymMatrix f bc + toSymMatrix g bc := by
  funext c₁ c₂
  simp only [toSymMatrix, add_coeff, map_add, Matrix.add_apply]
  ring

theorem toSymMatrix_neg {S₁ S₂ : Cob1 R k} (f : S₁ ⟶ S₂) (bc : Fin (2 * k) → Color) :
    toSymMatrix (-f) bc = -toSymMatrix f bc := by
  funext c₁ c₂
  simp only [toSymMatrix, neg_coeff, map_neg, Matrix.neg_apply]
  ring

theorem toSymMatrix_sub {S₁ S₂ : Cob1 R k} (f g : S₁ ⟶ S₂) (bc : Fin (2 * k) → Color) :
    toSymMatrix (f - g) bc = toSymMatrix f bc - toSymMatrix g bc := by
  funext c₁ c₂
  simp only [toSymMatrix, sub_coeff, map_sub, Matrix.sub_apply]
  ring

theorem toSymMatrix_smul {S₁ S₂ : Cob1 R k} (r : R) (f : S₁ ⟶ S₂) (bc : Fin (2 * k) → Color) :
    toSymMatrix (r • f) bc = QuadExt.ofBaseHom r • toSymMatrix f bc := by
  funext c₁ c₂
  simp only [toSymMatrix, smul_coeff, map_mul, Matrix.smul_apply, smul_eq_mul]
  ring

noncomputable instance : Preadditive (Cob1 R k) where
  add_comp _ _ _ f f' g := toSymMatrix_injective <| by
    funext bc
    simp only [toSymMatrix_comp_hom, toSymMatrix_add, Matrix.add_mul]
  comp_add _ _ _ f g g' := toSymMatrix_injective <| by
    funext bc
    simp only [toSymMatrix_comp_hom, toSymMatrix_add, Matrix.mul_add]

noncomputable instance : Linear R (Cob1 R k) where
  smul_comp _ _ _ r f g := toSymMatrix_injective <| by
    funext bc
    simp only [toSymMatrix_comp_hom, toSymMatrix_smul, Matrix.smul_mul]
  comp_smul _ _ _ f r g := toSymMatrix_injective <| by
    funext bc
    simp only [toSymMatrix_comp_hom, toSymMatrix_smul, Matrix.mul_smul]

/-! ### Diagonal Colouring Projections and Dots -/

/-- A diagonal endomorphism of `S : Cob1 R k` acting by scalar `w c` on each colouring `c` of `S`
in the symmetric matrix representation. -/
noncomputable def diagEnd (S : Cob1 R k) (w : S.smoothing.Coloring → R) : S ⟶ S where
  coeff p :=
    if p.circ₁ = p.circ₂ then
      w ⟨p.bd, p.hbd₁, p.circ₁⟩ *
      ((Color.red.lambdaUnit (R := R) ^
        (S.smoothing.circCount p.circ₁ .red : ℤ) : Rˣ) : R) *
      ((Color.green.lambdaUnit (R := R) ^
        (S.smoothing.circCount p.circ₁ .green : ℤ) : Rˣ) : R)
    else 0

theorem toSymMatrix_diagEnd (S : Cob1 R k) (w : S.smoothing.Coloring → R)
    (bc : Fin (2 * k) → Color) (c₁ c₂ : S.smoothing.ColoringAt bc) :
    toSymMatrix (diagEnd S w) bc c₁ c₂ =
      if c₁ = c₂ then QuadExt.ofBaseHom (w ⟨bc, c₁.hbd, c₁.circ⟩) else 0 := by
  have hid := congrFun (congrFun (toSymMatrix_id S bc) c₁) c₂
  dsimp [toSymMatrix, idHom, Matrix.one_apply] at hid
  dsimp [toSymMatrix, diagEnd]
  by_cases h : c₁.circ = c₂.circ
  · have heq : c₁ = c₂ := BoundarySmoothing.ColoringAt.ext h
    subst heq
    simp only [↓reduceIte] at hid ⊢
    calc _ = QuadExt.ofBaseHom (w ⟨bc, c₁.hbd, c₁.circ⟩) *
        (QuadExt.ofBaseHom
          (((Color.red.lambdaUnit (R := R) ^
              (S.smoothing.circCount c₁.circ .red : ℤ) : Rˣ) : R) *
           ((Color.green.lambdaUnit (R := R) ^
              (S.smoothing.circCount c₁.circ .green : ℤ) : Rˣ) : R)) *
          ((QuadExt.alphaUnit (R := R) .red ^
              symExp S.smoothing S.smoothing bc c₁.hbd c₁.hbd c₁.circ c₁.circ .red :
                (QuadExt R)ˣ) : QuadExt R) *
          ((QuadExt.alphaUnit (R := R) .green ^
              symExp S.smoothing S.smoothing bc c₁.hbd c₁.hbd c₁.circ c₁.circ .green :
                (QuadExt R)ˣ) : QuadExt R)) := by simp [mul_assoc]
      _ = QuadExt.ofBaseHom (w ⟨bc, c₁.hbd, c₁.circ⟩) * 1 := by rw [hid]
      _ = QuadExt.ofBaseHom (w ⟨bc, c₁.hbd, c₁.circ⟩) := mul_one _
  · have hne : c₁ ≠ c₂ := fun heq => h (congrArg BoundarySmoothing.ColoringAt.circ heq)
    simp [h, hne]

/-- The rank-1 idempotent projection onto a single colouring `c : S.smoothing.Coloring`. -/
noncomputable def coloringProj (S : Cob1 R k) (c : S.smoothing.Coloring) : S ⟶ S :=
  diagEnd S (fun c' => if c' = c then 1 else 0)

theorem coloringProj_eq_diagEnd (S : Cob1 R k) (c : S.smoothing.Coloring) :
    coloringProj S c = diagEnd S (fun c' => if c' = c then 1 else 0) := by rfl

theorem toSymMatrix_coloringProj (S : Cob1 R k) (c : S.smoothing.Coloring)
    (bc : Fin (2 * k) → Color) (c₁ c₂ : S.smoothing.ColoringAt bc) :
    toSymMatrix (coloringProj S c) bc c₁ c₂ =
      if c₁ = c₂ ∧ (⟨bc, c₁.hbd, c₁.circ⟩ : S.smoothing.Coloring) = c then 1 else 0 := by
  by_cases heq : c₁ = c₂
  · subst heq
    rw [coloringProj, toSymMatrix_diagEnd]
    simp only [↓reduceIte, true_and]
    split_ifs <;> simp
  · rw [coloringProj, toSymMatrix_diagEnd]
    simp [heq]

theorem coloringProj_idem (S : Cob1 R k) (c : S.smoothing.Coloring) :
    IsProjection (coloringProj S c) := by
  apply toSymMatrix_injective
  funext bc c₁ c₂
  rw [toSymMatrix_comp_hom, Matrix.mul_apply]
  rw [Finset.sum_eq_single c₁]
  · simp only [coloringProj, toSymMatrix_diagEnd]
    by_cases h : c₁ = c₂
    · subst h
      by_cases hc : (⟨bc, c₁.hbd, c₁.circ⟩ : S.smoothing.Coloring) = c <;> simp [hc]
    · simp [h]
  · intro x _ hx
    rw [coloringProj, toSymMatrix_diagEnd]
    simp [hx.symm]
  · intro h
    exact absurd (Finset.mem_univ c₁) h

theorem coloringProj_mul_ne (S : Cob1 R k) {c c' : S.smoothing.Coloring} (hne : c ≠ c') :
    coloringProj S c ≫ coloringProj S c' = 0 := by
  apply toSymMatrix_injective
  funext bc c₁ c₂
  rw [toSymMatrix_comp_hom, toSymMatrix_zero, Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only [coloringProj, toSymMatrix_diagEnd]
  by_cases h1 : c₁ = x
  · subst h1
    by_cases h2 : c₁ = c₂
    · subst h2
      by_cases hc : (⟨bc, c₁.hbd, c₁.circ⟩ : S.smoothing.Coloring) = c
      · simp [hc, hne]
      · simp [hc]
    · simp [h2]
  · simp [h1]

theorem sum_coloringProj (S : Cob1 R k) :
    ∑ c : S.smoothing.Coloring, coloringProj S c = 𝟙 S := by
  apply toSymMatrix_injective
  funext bc c₁ c₂
  have hsum : ∀ (s : Finset S.smoothing.Coloring),
      toSymMatrix (S₁ := S) (S₂ := S) (show S ⟶ S from ∑ c ∈ s, coloringProj S c) bc c₁ c₂ =
        ∑ c ∈ s, toSymMatrix (S₁ := S) (S₂ := S) (coloringProj S c) bc c₁ c₂ := by
    intro s
    classical
    induction s using Finset.induction with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty, toSymMatrix_zero]; rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hadd := congrFun (congrFun (toSymMatrix_add (coloringProj S a)
        (∑ c ∈ s, coloringProj S c) bc) c₁) c₂
      exact hadd.trans (congrArg (toSymMatrix (coloringProj S a) bc c₁ c₂ + ·) ih)
  rw [hsum, toSymMatrix_id_hom, Matrix.one_apply]
  simp only [coloringProj, toSymMatrix_diagEnd]
  by_cases h : c₁ = c₂
  · subst h
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single (⟨bc, c₁.hbd, c₁.circ⟩ : S.smoothing.Coloring)]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp [h]

/-- Placing a dot (`bullet`) on the arc incident to boundary point `b : Fin (2 * k)`. -/
noncomputable def dotBoundary (S : Cob1 R k) (b : Fin (2 * k)) : S ⟶ S :=
  diagEnd S (fun c => (c.bd b).sign)

theorem dotBoundary_eq_diagEnd (S : Cob1 R k) (b : Fin (2 * k)) :
    dotBoundary S b = diagEnd S (fun c => (c.bd b).sign) := by rfl

/-- Placing a dot (`bullet`) on closed circle `i : Fin S.smoothing.circles`. -/
noncomputable def dotCircleAt (S : Cob1 R k) (i : Fin S.smoothing.circles) : S ⟶ S :=
  diagEnd S (fun c => (c.circ i).sign)

theorem dotCircleAt_eq_diagEnd (S : Cob1 R k) (i : Fin S.smoothing.circles) :
    dotCircleAt S i = diagEnd S (fun c => (c.circ i).sign) := by rfl

theorem dotBoundary_comp_self (S : Cob1 R k) (b : Fin (2 * k)) :
    dotBoundary S b ≫ dotBoundary S b = 𝟙 S := by
  apply toSymMatrix_injective
  funext bc c₁ c₂
  rw [toSymMatrix_comp_hom, toSymMatrix_id_hom, Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single c₁]
  · simp only [dotBoundary, toSymMatrix_diagEnd, ↓reduceIte]
    by_cases h : c₁ = c₂
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, ← map_mul, Color.sign_mul_sign, map_one]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  · intro x _ hx; simp [dotBoundary, toSymMatrix_diagEnd, hx.symm]
  · intro h; exact absurd (Finset.mem_univ c₁) h

theorem dotCircleAt_comp_self (S : Cob1 R k) (i : Fin S.smoothing.circles) :
    dotCircleAt S i ≫ dotCircleAt S i = 𝟙 S := by
  apply toSymMatrix_injective
  funext bc c₁ c₂
  rw [toSymMatrix_comp_hom, toSymMatrix_id_hom, Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single c₁]
  · simp only [dotCircleAt, toSymMatrix_diagEnd, ↓reduceIte]
    by_cases h : c₁ = c₂
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, ← map_mul, Color.sign_mul_sign, map_one]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  · intro x _ hx; simp [dotCircleAt, toSymMatrix_diagEnd, hx.symm]
  · intro h; exact absurd (Finset.mem_univ c₁) h

theorem dotBoundary_matching (S : Cob1 R k) (b : Fin (2 * k)) :
    dotBoundary S (S.smoothing.matching b) = dotBoundary S b := by
  apply toSymMatrix_injective
  funext bc c₁ c₂
  simp only [dotBoundary, toSymMatrix_diagEnd]
  split_ifs with h
  · rw [c₁.hbd b]
  · rfl

theorem diagEnd_comm (S : Cob1 R k) (f g : S.smoothing.Coloring → R) :
    diagEnd S f ≫ diagEnd S g = diagEnd S g ≫ diagEnd S f := by
  apply toSymMatrix_injective
  funext bc c₁ c₂
  rw [toSymMatrix_comp_hom, toSymMatrix_comp_hom, Matrix.mul_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single c₁, Finset.sum_eq_single c₁]
  · simp only [toSymMatrix_diagEnd, ↓reduceIte]
    split_ifs <;> ring
  · intro x _ hx; simp [toSymMatrix_diagEnd, hx.symm]
  · intro h; exact absurd (Finset.mem_univ c₁) h
  · intro x _ hx; simp [toSymMatrix_diagEnd, hx.symm]
  · intro h; exact absurd (Finset.mem_univ c₁) h

theorem dotBoundary_comm (S : Cob1 R k) (b₁ b₂ : Fin (2 * k)) :
    dotBoundary S b₁ ≫ dotBoundary S b₂ = dotBoundary S b₂ ≫ dotBoundary S b₁ :=
  diagEnd_comm S _ _

theorem dotCircleAt_comm (S : Cob1 R k) (i₁ i₂ : Fin S.smoothing.circles) :
    dotCircleAt S i₁ ≫ dotCircleAt S i₂ = dotCircleAt S i₂ ≫ dotCircleAt S i₁ :=
  diagEnd_comm S _ _

theorem dotBoundary_dotCircleAt_comm (S : Cob1 R k) (b : Fin (2 * k))
    (i : Fin S.smoothing.circles) :
    dotBoundary S b ≫ dotCircleAt S i = dotCircleAt S i ≫ dotBoundary S b :=
  diagEnd_comm S _ _

/-! ### The Four Lee Local Relations -/

/-- The empty smoothing (`0` boundary points, `0` circles). -/
abbrev emptySmoothing : BoundarySmoothing 0 :=
  ⟨1, fun b => Fin.elim0 b, fun b => Fin.elim0 b,
    (isNonCrossing_iff _).mpr (fun a _ _ _ _ _ _ => Fin.elim0 a), 0⟩

/-- A single closed circle (`0` boundary points, `1` circle). -/
abbrev circleSmoothing : BoundarySmoothing 0 :=
  ⟨1, fun b => Fin.elim0 b, fun b => Fin.elim0 b,
    (isNonCrossing_iff _).mpr (fun a _ _ _ _ _ _ => Fin.elim0 a), 1⟩

/-- The empty smoothing object in `Cob1 R 0`. -/
abbrev emptyObj : Cob1 R 0 :=
  ⟨emptySmoothing⟩

/-- A single closed circle object in `Cob1 R 0`. -/
abbrev circleObj : Cob1 R 0 :=
  ⟨circleSmoothing⟩

/-- The cup cobordism `∅ → ○` (birth of a circle). -/
def cup : emptyObj (R := R) ⟶ circleObj := ⟨fun _ => 1⟩

/-- The cap cobordism `○ → ∅` (death of a circle). -/
def cap : circleObj (R := R) ⟶ emptyObj := ⟨fun _ => 1⟩

/-- The dotted cylinder on a single closed circle `○ → ○`. -/
noncomputable def dotCircle : circleObj (R := R) ⟶ circleObj :=
  dotCircleAt circleObj (0 : Fin 1)

/-- The closed sphere `cap ∘ cup : ∅ → ∅`. -/
noncomputable def sphere : emptyObj (R := R) ⟶ emptyObj :=
  cup ≫ cap

/-- The dotted sphere `cap ∘ dot ∘ cup : ∅ → ∅`. -/
noncomputable def dottedSphere : emptyObj (R := R) ⟶ emptyObj :=
  cup ≫ dotCircle ≫ cap

private theorem symExp_cup (bc : Fin 0 → Color) (hbd : emptySmoothing.CompatBoundary bc)
    (c₁ : Fin 0 → Color) (c₂ : Fin 1 → Color) (κ : Color) :
    symExp emptySmoothing circleSmoothing bc hbd hbd c₁ c₂ κ =
      if c₂ 0 = κ then -1 else 0 := by
  unfold symExp
  have he : IsEmpty (EvenPt 0 bc κ) := ⟨fun x => Fin.elim0 x.val⟩
  have hcard : Fintype.card (EvenPt 0 bc κ) = 0 := Fintype.card_eq_zero
  have horb : orbitCount (loopPerm emptySmoothing circleSmoothing bc hbd hbd κ) = 0 := by
    rw [orbitCount_def]
    have : IsEmpty (Quotient (SameCycle.setoid
        (loopPerm emptySmoothing circleSmoothing bc hbd hbd κ))) :=
      ⟨fun q => Quotient.inductionOn q fun x => he.false x⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)
  have hc1 : emptySmoothing.circCount c₁ κ = 0 := by
    simp [BoundarySmoothing.circCount]
  have hc2 : circleSmoothing.circCount c₂ κ = if c₂ 0 = κ then 1 else 0 := by
    simp only [BoundarySmoothing.circCount, Finset.univ_unique, Fin.default_eq_zero]
    split_ifs with h
    · simp [Finset.filter_singleton, h]
    · simp [Finset.filter_singleton, h]
  rw [hcard, horb, hc1, hc2]
  split_ifs <;> omega

private theorem symExp_cap (bc : Fin 0 → Color) (hbd : circleSmoothing.CompatBoundary bc)
    (c₁ : Fin 1 → Color) (c₂ : Fin 0 → Color) (κ : Color) :
    symExp circleSmoothing emptySmoothing bc hbd hbd c₁ c₂ κ =
      if c₁ 0 = κ then -1 else 0 := by
  unfold symExp
  have he : IsEmpty (EvenPt 0 bc κ) := ⟨fun x => Fin.elim0 x.val⟩
  have hcard : Fintype.card (EvenPt 0 bc κ) = 0 := Fintype.card_eq_zero
  have horb : orbitCount (loopPerm circleSmoothing emptySmoothing bc hbd hbd κ) = 0 := by
    rw [orbitCount_def]
    have : IsEmpty (Quotient (SameCycle.setoid
        (loopPerm circleSmoothing emptySmoothing bc hbd hbd κ))) :=
      ⟨fun q => Quotient.inductionOn q fun x => he.false x⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)
  have hc2 : emptySmoothing.circCount c₂ κ = 0 := by
    simp [BoundarySmoothing.circCount]
  have hc1 : circleSmoothing.circCount c₁ κ = if c₁ 0 = κ then 1 else 0 := by
    simp only [BoundarySmoothing.circCount, Finset.univ_unique, Fin.default_eq_zero]
    split_ifs with h
    · simp [Finset.filter_singleton, h]
    · simp [Finset.filter_singleton, h]
  rw [hcard, horb, hc1, hc2]
  split_ifs <;> omega

private theorem toSymMatrix_cup_apply (bc : Fin 0 → Color)
    (c₁ : emptySmoothing.ColoringAt bc)
    (c₂ : circleSmoothing.ColoringAt bc) :
    toSymMatrix (cup (R := R)) bc c₁ c₂ =
      ((QuadExt.alphaUnit (R := R) (c₂.circ 0) ^ (-1 : ℤ) : (QuadExt R)ˣ) : QuadExt R) := by
  dsimp [toSymMatrix, cup]
  rw [symExp_cup, symExp_cup, map_one, one_mul]
  cases hc : c₂.circ 0 <;> simp

private theorem toSymMatrix_cap_apply (bc : Fin 0 → Color)
    (c₁ : circleSmoothing.ColoringAt bc)
    (c₂ : emptySmoothing.ColoringAt bc) :
    toSymMatrix (cap (R := R)) bc c₁ c₂ =
      ((QuadExt.alphaUnit (R := R) (c₁.circ 0) ^ (-1 : ℤ) : (QuadExt R)ˣ) : QuadExt R) := by
  dsimp [toSymMatrix, cap]
  rw [symExp_cap, symExp_cap, map_one, one_mul]
  cases hc : c₁.circ 0 <;> simp

private theorem alphaUnit_zpow_neg_two (c : Color) :
    ((QuadExt.alphaUnit (R := R) c ^ (-2 : ℤ) : (QuadExt R)ˣ) : QuadExt R) =
      QuadExt.ofBaseHom (⅟2 * c.sign) := by
  have h := QuadExt.alphaUnit_zpow_two_mul (R := R) c (-1)
  have h2 : (2 : ℤ) * (-1 : ℤ) = -2 := by omega
  rw [h2] at h
  rw [h, zpow_neg_one, Color.lambdaUnit_inv_val]

/-- Lee relation (1): a sphere with no dots equals `0`. -/
theorem sphere_eq_zero : sphere (R := R) = 0 := by
  apply toSymMatrix_injective
  funext bc c₁ c₂
  rw [sphere, toSymMatrix_comp_hom, toSymMatrix_zero, Matrix.mul_apply, Matrix.zero_apply]
  let e : Color ≃ circleObj (R := R).smoothing.ColoringAt bc :=
    { toFun := fun κ => ⟨fun b => Fin.elim0 b, fun _ => κ⟩
      invFun := fun x => x.circ 0
      left_inv := fun _ => rfl
      right_inv := fun x => by
        ext i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi; rfl }
  rw [← Equiv.sum_comp e]
  have huniv : (Finset.univ : Finset Color) = {.red, .green} := rfl
  rw [huniv, Finset.sum_pair (by decide : Color.red ≠ Color.green)]
  dsimp [e]
  rw [toSymMatrix_cup_apply, toSymMatrix_cap_apply, toSymMatrix_cup_apply, toSymMatrix_cap_apply]
  rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
  have h1 : (-1 : ℤ) + (-1 : ℤ) = -2 := by omega
  rw [h1, alphaUnit_zpow_neg_two, alphaUnit_zpow_neg_two, ← map_add]
  simp

/-- Lee relation (2): a sphere with one dot equals `1` (the identity on `∅`). -/
theorem dottedSphere_eq_one : dottedSphere (R := R) = 𝟙 emptyObj := by
  apply toSymMatrix_injective
  funext bc c₁ c₂
  have heq : c₁ = c₂ := by ext i; exact Fin.elim0 i
  subst heq
  rw [dottedSphere, toSymMatrix_comp_hom, toSymMatrix_comp_hom, toSymMatrix_id_hom,
    Matrix.one_apply_eq]
  rw [Matrix.mul_apply]
  let e : Color ≃ circleObj (R := R).smoothing.ColoringAt bc :=
    { toFun := fun κ => ⟨fun b => Fin.elim0 b, fun _ => κ⟩
      invFun := fun x => x.circ 0
      left_inv := fun _ => rfl
      right_inv := fun x => by
        ext i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi; rfl }
  rw [← Equiv.sum_comp e]
  have huniv : (Finset.univ : Finset Color) = {.red, .green} := rfl
  rw [huniv, Finset.sum_pair (by decide : Color.red ≠ Color.green)]
  have hstep : ∀ κ : Color,
      (toSymMatrix (dotCircle (R := R)) bc * toSymMatrix (cap (R := R)) bc) (e κ) c₁ =
        QuadExt.ofBaseHom (κ.sign) *
          ((QuadExt.alphaUnit (R := R) κ ^ (-1 : ℤ) : (QuadExt R)ˣ) : QuadExt R) := by
    intro κ
    rw [Matrix.mul_apply, Finset.sum_eq_single (e κ)]
    · rw [dotCircle, dotCircleAt, toSymMatrix_diagEnd, ite_eq_left rfl, toSymMatrix_cap_apply]
      rfl
    · intro x _ hx
      rw [dotCircle, dotCircleAt, toSymMatrix_diagEnd, ite_eq_right hx.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hstep .red, hstep .green, toSymMatrix_cup_apply, toSymMatrix_cup_apply]
  dsimp [e]
  have hmul : ∀ κ : Color,
      ((QuadExt.alphaUnit (R := R) κ ^ (-1 : ℤ) : (QuadExt R)ˣ) : QuadExt R) *
        (QuadExt.ofBaseHom κ.sign *
          ((QuadExt.alphaUnit (R := R) κ ^ (-1 : ℤ) : (QuadExt R)ˣ) : QuadExt R)) =
        QuadExt.ofBaseHom (⅟2) := by
    intro κ
    calc _ = QuadExt.ofBaseHom κ.sign *
          (((QuadExt.alphaUnit (R := R) κ ^ (-1 : ℤ) : (QuadExt R)ˣ) : QuadExt R) *
            ((QuadExt.alphaUnit (R := R) κ ^ (-1 : ℤ) : (QuadExt R)ˣ) : QuadExt R)) := by ring
      _ = QuadExt.ofBaseHom κ.sign * QuadExt.ofBaseHom (⅟2 * κ.sign) := by
          rw [← Units.val_mul, ← zpow_add]
          have h1 : (-1 : ℤ) + (-1 : ℤ) = -2 := by omega
          rw [h1, alphaUnit_zpow_neg_two]
      _ = QuadExt.ofBaseHom (⅟2) := by
          rw [← map_mul]
          congr 1
          calc (κ.sign : R) * (⅟2 * κ.sign) = (⅟2 : R) * (κ.sign * κ.sign) := by ring
            _ = ⅟2 := by rw [Color.sign_mul_sign, mul_one]
  rw [hmul .red, hmul .green, ← map_add]
  have h2 : (⅟2 : R) + ⅟2 = 1 := by
    calc (⅟2 : R) + ⅟2 = 2 * ⅟2 := (two_mul _).symm
      _ = 1 := mul_invOf_self 2
  rw [h2, map_one]

/-- Lee relation (3): two dots on the same component equal `1`. -/
theorem dotCircle_comp_dotCircle : dotCircle (R := R) ≫ dotCircle = 𝟙 circleObj :=
  dotCircleAt_comp_self circleObj 0

/-- Lee relation (4): the neck-cutting relation on a cylinder:
`𝟙_○ = (cap ≫ cup ≫ dot) + (dot ≫ cap ≫ cup)`. -/
theorem neck_cutting_circle :
    (cap (R := R) ≫ cup ≫ dotCircle) + (dotCircle ≫ cap ≫ cup) = 𝟙 circleObj := by
  apply toSymMatrix_injective
  funext bc c₁ c₂
  rw [toSymMatrix_add, Matrix.add_apply, toSymMatrix_id_hom, Matrix.one_apply]
  have hcapcup : ∀ a b : circleObj (R := R).smoothing.ColoringAt bc,
      (toSymMatrix (cap (R := R)) bc * toSymMatrix (cup (R := R)) bc) a b =
        ((QuadExt.alphaUnit (R := R) (a.circ 0) ^ (-1 : ℤ) : (QuadExt R)ˣ) : QuadExt R) *
        ((QuadExt.alphaUnit (R := R) (b.circ 0) ^ (-1 : ℤ) : (QuadExt R)ˣ) : QuadExt R) := by
    intro a b
    rw [Matrix.mul_apply]
    let e0 : emptyObj (R := R).smoothing.ColoringAt bc :=
      ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    rw [Finset.sum_eq_single e0]
    · rw [toSymMatrix_cap_apply, toSymMatrix_cup_apply]
    · intro x _ hx
      exfalso
      apply hx
      ext i
      exact Fin.elim0 i
    · intro h; exact absurd (Finset.mem_univ e0) h
  have hleft :
      toSymMatrix (cap (R := R) ≫ cup ≫ dotCircle) bc c₁ c₂ =
        (toSymMatrix (cap (R := R)) bc * toSymMatrix (cup (R := R)) bc) c₁ c₂ *
          QuadExt.ofBaseHom (c₂.circ 0).sign := by
    rw [← Category.assoc, toSymMatrix_comp_hom, toSymMatrix_comp_hom, Matrix.mul_apply]
    rw [Finset.sum_eq_single c₂]
    · rw [dotCircle, dotCircleAt, toSymMatrix_diagEnd, ite_eq_left rfl]
    · intro x _ hx
      rw [dotCircle, dotCircleAt, toSymMatrix_diagEnd, ite_eq_right hx, mul_zero]
    · intro h; exact absurd (Finset.mem_univ c₂) h
  have hright :
      toSymMatrix (dotCircle (R := R) ≫ cap ≫ cup) bc c₁ c₂ =
        QuadExt.ofBaseHom (c₁.circ 0).sign *
          (toSymMatrix (cap (R := R)) bc * toSymMatrix (cup (R := R)) bc) c₁ c₂ := by
    rw [toSymMatrix_comp_hom, toSymMatrix_comp_hom, Matrix.mul_apply]
    rw [Finset.sum_eq_single c₁]
    · rw [dotCircle, dotCircleAt, toSymMatrix_diagEnd, ite_eq_left rfl]
    · intro x _ hx
      rw [dotCircle, dotCircleAt, toSymMatrix_diagEnd, ite_eq_right hx.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ c₁) h
  rw [hleft, hright, hcapcup]
  by_cases h : c₁ = c₂
  · subst h
    simp only [↓reduceIte]
    have hmul :
        ((QuadExt.alphaUnit (R := R) (c₁.circ 0) ^ (-1 : ℤ) : (QuadExt R)ˣ) : QuadExt R) *
        ((QuadExt.alphaUnit (R := R) (c₁.circ 0) ^ (-1 : ℤ) : (QuadExt R)ˣ) : QuadExt R) =
        QuadExt.ofBaseHom (⅟2 * (c₁.circ 0).sign) := by
      rw [← Units.val_mul, ← zpow_add]
      have h1 : (-1 : ℤ) + (-1 : ℤ) = -2 := by omega
      rw [h1, alphaUnit_zpow_neg_two]
    rw [hmul, ← map_mul, ← map_mul, ← map_add]
    have hring : ((⅟2 : R) * (c₁.circ 0).sign) * (c₁.circ 0).sign +
        (c₁.circ 0).sign * ((⅟2 : R) * (c₁.circ 0).sign) = 1 := by
      calc ((⅟2 : R) * (c₁.circ 0).sign) * (c₁.circ 0).sign +
            (c₁.circ 0).sign * ((⅟2 : R) * (c₁.circ 0).sign)
          = (2 * (⅟2 : R)) * ((c₁.circ 0).sign * (c₁.circ 0).sign) := by ring
        _ = 1 := by rw [mul_invOf_self, Color.sign_mul_sign, mul_one]
    rw [hring, map_one]
  · simp only [ite_eq_right h]
    have hne : c₁.circ 0 ≠ c₂.circ 0 := by
      intro heq
      apply h
      ext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi; exact heq
    cases hc1 : c₁.circ 0 <;> cases hc2 : c₂.circ 0 <;> simp_all

/-! ### Single-Crossing Smoothings, Saddles, and Red-Green Invertibility -/

/-- The local smoothing of a crossing with `4` boundary points (`k = 2`), given by
`slotSmoothing b` (`false` pairs `0-3, 1-2`; `true` pairs `0-1, 2-3`) and `0` closed circles. -/
abbrev crossingSmoothing (b : Bool) : BoundarySmoothing 2 where
  matching := slotSmoothing b
  matching_inv s := slotSmoothing_apply_apply b s
  matching_ne s := by
    cases b <;> fin_cases s <;> simp [Equiv.swap_apply_def]
  matching_noncrossing := by
    rw [isNonCrossing_iff]
    cases b
    · intro a b' c d h1 h2 h3
      fin_cases a <;> fin_cases b' <;> fin_cases c <;> fin_cases d <;>
        simp_all [Equiv.swap_apply_def]
    · intro a b' c d h1 h2 h3
      fin_cases a <;> fin_cases b' <;> fin_cases c <;> fin_cases d <;>
        simp_all [Equiv.swap_apply_def]
  circles := 0

/-- The two local smoothing objects in `Cob1 R 2`. -/
abbrev crossingObj (b : Bool) : Cob1 R 2 :=
  ⟨crossingSmoothing b⟩

/-- The saddle cobordism between the two local smoothings of a crossing (`b` to `!b`).
Since `smoothing_b ∪ smoothing_{!b}` is a single loop, the saddle is the unique disk cobordism
carrying coefficient `1` on both all-red and all-green boundary colourings. -/
def saddle (b : Bool) : crossingObj (R := R) b ⟶ crossingObj (!b) :=
  ⟨fun _ => 1⟩

/-- The constant-colour colouring of `crossingSmoothing b` where both arcs have colour `κ`. -/
def monoColoring (b : Bool) (κ : Color) : (crossingSmoothing b).Coloring where
  bd := fun _ => κ
  hbd := fun _ => rfl
  circ := fun i => Fin.elim0 i

@[simp]
theorem monoColoring_bd (b : Bool) (κ : Color) (s : Fin 4) :
    (monoColoring b κ).bd s = κ := by rfl

/-- The alternating colouring of `crossingSmoothing b` where the arc containing slot `0` has
colour `κ` and the opposite arc (containing slot `2`) has colour `κ.flip`. -/
def altColoring (b : Bool) (κ : Color) : (crossingSmoothing b).Coloring where
  bd s := if s = 0 ∨ s = slotSmoothing b 0 then κ else κ.flip
  hbd s := by
    cases b <;> fin_cases s <;> simp [Equiv.swap_apply_def]
  circ i := Fin.elim0 i

@[simp]
theorem altColoring_bd (b : Bool) (κ : Color) (s : Fin 4) :
    (altColoring b κ).bd s = if s = 0 ∨ s = slotSmoothing b 0 then κ else κ.flip := by rfl

theorem toSymMatrix_saddle_apply (b : Bool) (bc : Fin 4 → Color)
    (c₁ : (crossingSmoothing b).ColoringAt bc)
    (c₂ : (crossingSmoothing (!b)).ColoringAt bc) :
    toSymMatrix (saddle (R := R) b) bc c₁ c₂ =
      ((QuadExt.alphaUnit (R := R) (bc 0) ^ (1 : ℤ) : (QuadExt R)ˣ) : QuadExt R) := by
  -- Since `bc` is constant on both `slotSmoothing b` and `slotSmoothing (!b)`, `bc` is constant!
  have hconst : ∀ s : Fin 4, bc s = bc 0 := by
    have h0 : bc (slotSmoothing b 0) = bc 0 := c₁.hbd 0
    have h1 : bc (slotSmoothing (!b) 0) = bc 0 := c₂.hbd 0
    have h2 : bc (slotSmoothing b (slotSmoothing (!b) 0)) = bc (slotSmoothing (!b) 0) :=
      c₁.hbd (slotSmoothing (!b) 0)
    cases b
    · have h0' : bc 3 = bc 0 := by simpa [Equiv.swap_apply_def] using h0
      have h1' : bc 1 = bc 0 := by simpa [Equiv.swap_apply_def] using h1
      have h2' : bc 2 = bc 1 := by simpa [Equiv.swap_apply_def] using h2
      intro s; fin_cases s <;> simp_all
    · have h0' : bc 1 = bc 0 := by simpa [Equiv.swap_apply_def] using h0
      have h1' : bc 3 = bc 0 := by simpa [Equiv.swap_apply_def] using h1
      have h2' : bc 2 = bc 3 := by simpa [Equiv.swap_apply_def] using h2
      intro s; fin_cases s <;> simp_all
  -- Compute `symExp` for `bc 0` (2 even pts, 1 orbit, 0 circles => exp = 1) and `(bc 0).flip` (0).
  have hexp_same : symExp (crossingSmoothing b) (crossingSmoothing (!b)) bc
      c₁.hbd c₂.hbd c₁.circ c₂.circ (bc 0) = 1 := by
    unfold symExp
    have hc1 : (crossingSmoothing b).circCount c₁.circ (bc 0) = 0 := by
      simp [BoundarySmoothing.circCount, crossingSmoothing]
    have hc2 : (crossingSmoothing (!b)).circCount c₂.circ (bc 0) = 0 := by
      simp [BoundarySmoothing.circCount, crossingSmoothing]
    let e : Fin 2 ≃ EvenPt 2 bc (bc 0) :=
      { toFun := fun i =>
          if i = 0 then ⟨0, by decide, rfl⟩ else ⟨2, by decide, hconst 2⟩
        invFun := fun x => if x.val = 0 then 0 else 1
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun ⟨x, hx1, _⟩ => by
          fin_cases x
          · rfl
          · exact absurd hx1 (by decide)
          · rfl
          · exact absurd hx1 (by decide) }
    have hcard : Fintype.card (EvenPt 2 bc (bc 0)) = 2 := by
      rw [← Fintype.card_congr e, Fintype.card_fin]
    have : Nonempty (EvenPt 2 bc (bc 0)) := ⟨e 0⟩
    have horb : orbitCount
        (loopPerm (crossingSmoothing b) (crossingSmoothing (!b)) bc c₁.hbd c₂.hbd (bc 0)) = 1 := by
      apply orbitCount_eq_one_of_forall_sameCycle
      intro x y
      have h02 : (loopPerm (crossingSmoothing b) (crossingSmoothing (!b)) bc c₁.hbd c₂.hbd (bc 0))
          (e 0) = e 1 := by
        ext; cases b <;> simp [loopPerm, e, Equiv.swap_apply_def]
      have h20 : (loopPerm (crossingSmoothing b) (crossingSmoothing (!b)) bc c₁.hbd c₂.hbd (bc 0))
          (e 1) = e 0 := by
        ext; cases b <;> simp [loopPerm, e, Equiv.swap_apply_def]
      obtain ⟨i, rfl⟩ := e.surjective x
      obtain ⟨j, rfl⟩ := e.surjective y
      fin_cases i <;> fin_cases j
      · exact SameCycle.refl _ _
      · exact ⟨1, by simpa using h02⟩
      · exact ⟨1, by simpa using h20⟩
      · exact SameCycle.refl _ _
    rw [hcard, horb, hc1, hc2]
    omega
  have hexp_other : symExp (crossingSmoothing b) (crossingSmoothing (!b)) bc
      c₁.hbd c₂.hbd c₁.circ c₂.circ (bc 0).flip = 0 := by
    unfold symExp
    have hc1 : (crossingSmoothing b).circCount c₁.circ (bc 0).flip = 0 := by
      simp [BoundarySmoothing.circCount]
    have hc2 : (crossingSmoothing (!b)).circCount c₂.circ (bc 0).flip = 0 := by
      simp [BoundarySmoothing.circCount]
    have hemp : IsEmpty (EvenPt 2 bc (bc 0).flip) :=
      ⟨fun ⟨x, _, hx⟩ => Color.flip_ne (bc 0) (hx.symm.trans (hconst x))⟩
    have hcard : Fintype.card (EvenPt 2 bc (bc 0).flip) = 0 := Fintype.card_eq_zero
    have horb : orbitCount
        (loopPerm (crossingSmoothing b) (crossingSmoothing (!b)) bc c₁.hbd c₂.hbd
          (bc 0).flip) = 0 := by
      rw [orbitCount_def]
      have : IsEmpty (Quotient (SameCycle.setoid
          (loopPerm (crossingSmoothing b) (crossingSmoothing (!b)) bc c₁.hbd c₂.hbd
            (bc 0).flip))) :=
        ⟨fun q => Quotient.inductionOn q fun x => hemp.false x⟩
      exact Nat.card_eq_zero.mpr (Or.inl inferInstance)
    rw [hcard, horb, hc1, hc2]
    omega
  dsimp [toSymMatrix, saddle]
  rw [map_one, one_mul]
  cases hbc0 : bc 0
  · rw [hbc0] at hexp_same hexp_other
    simp only [Color.flip_red] at hexp_other
    rw [hexp_same, hexp_other, zpow_zero, Units.val_one, mul_one]
  · rw [hbc0] at hexp_same hexp_other
    simp only [Color.flip_green] at hexp_other
    rw [hexp_same, hexp_other, zpow_zero, Units.val_one, one_mul]

/-- Dots slide across a saddle cobordism in `Cob1 R 2`. -/
theorem dotBoundary_comp_saddle (b : Bool) (s : Fin 4) :
    dotBoundary (crossingObj (R := R) b) s ≫ saddle b =
      saddle b ≫ dotBoundary (crossingObj (!b)) s := by
  apply toSymMatrix_injective
  funext bc c₁ c₂
  rw [toSymMatrix_comp_hom, toSymMatrix_comp_hom, Matrix.mul_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single c₁, Finset.sum_eq_single c₂]
  · simp only [dotBoundary, toSymMatrix_diagEnd, ↓reduceIte]
    ring
  · intro x _ hx; simp [dotBoundary, toSymMatrix_diagEnd, hx]
  · intro h; exact absurd (Finset.mem_univ c₂) h
  · intro x _ hx; simp [dotBoundary, toSymMatrix_diagEnd, hx.symm]
  · intro h; exact absurd (Finset.mem_univ c₁) h

/-- Neck-cutting on a double saddle (Footnote 3 of Bar-Natan and Morrison): composing the two
saddles `b → !b → b` equals the sum of a dot on strand `0` and a dot on strand `2`. -/
theorem saddle_neck_cutting (b : Bool) :
    saddle (R := R) b ≫ saddle (!b) ≫ eqToHom (congrArg (crossingObj (R := R)) (Bool.not_not b)) =
      dotBoundary (crossingObj b) 0 + dotBoundary (crossingObj b) 2 := by
  apply toSymMatrix_injective
  funext bc c₁ c₂
  have h12 : c₁ = c₂ := by ext i; exact Fin.elim0 i
  subst h12
  rw [toSymMatrix_comp_hom, toSymMatrix_comp_hom, toSymMatrix_add, Matrix.add_apply]
  have heq_hom : ∀ (b' : Bool) (hbb : b' = b) (x : (crossingSmoothing b').ColoringAt bc),
      toSymMatrix (eqToHom (congrArg (crossingObj (R := R)) hbb)) bc x c₁ = 1 := by
    intro b' hbb x
    subst hbb
    rw [eqToHom_refl, toSymMatrix_id_hom, Matrix.one_apply]
    have hx : x = c₁ := by ext i; exact Fin.elim0 i
    simp [hx]
  by_cases hcompat : (crossingSmoothing (!b)).CompatBoundary bc
  · have hconst : ∀ s : Fin 4, bc s = bc 0 := by
      have h0 : bc (slotSmoothing b 0) = bc 0 := c₁.hbd 0
      have h1 : bc (slotSmoothing (!b) 0) = bc 0 := hcompat 0
      have h2 : bc (slotSmoothing b (slotSmoothing (!b) 0)) = bc (slotSmoothing (!b) 0) :=
        c₁.hbd (slotSmoothing (!b) 0)
      cases b
      · have h0' : bc 3 = bc 0 := by simpa [Equiv.swap_apply_def] using h0
        have h1' : bc 1 = bc 0 := by simpa [Equiv.swap_apply_def] using h1
        have h2' : bc 2 = bc 1 := by simpa [Equiv.swap_apply_def] using h2
        intro s; fin_cases s <;> simp_all
      · have h0' : bc 1 = bc 0 := by simpa [Equiv.swap_apply_def] using h0
        have h1' : bc 3 = bc 0 := by simpa [Equiv.swap_apply_def] using h1
        have h2' : bc 2 = bc 3 := by simpa [Equiv.swap_apply_def] using h2
        intro s; fin_cases s <;> simp_all
    let mid : (crossingSmoothing (!b)).ColoringAt bc := ⟨hcompat, fun i => Fin.elim0 i⟩
    let c1' : (crossingSmoothing (!!b)).ColoringAt bc :=
      ⟨by simpa only [Bool.not_not] using c₁.hbd, fun i => Fin.elim0 i⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single mid]
    · rw [Matrix.mul_apply, Finset.sum_eq_single c1']
      · rw [toSymMatrix_saddle_apply, toSymMatrix_saddle_apply, heq_hom (!!b) (Bool.not_not b) c1',
          mul_one, ← Units.val_mul, ← zpow_add]
        have h2 : (1 : ℤ) + 1 = 2 * 1 := by omega
        rw [h2, QuadExt.alphaUnit_zpow_two_mul, zpow_one, Color.lambdaUnit_val]
        simp only [dotBoundary, toSymMatrix_diagEnd, ↓reduceIte, hconst 2, ← map_add]
        congr 1
        cases bc 0 <;> simp <;> ring
      · intro z _ hz; exfalso; exact hz (by ext i; exact Fin.elim0 i)
      · intro h; exact absurd (Finset.mem_univ c1') h
    · intro z _ hz; exfalso; exact hz (by ext i; exact Fin.elim0 i)
    · intro h; exact absurd (Finset.mem_univ mid) h
  · have hemp : IsEmpty ((crossingSmoothing (!b)).ColoringAt bc) :=
      ⟨fun x => hcompat x.hbd⟩
    rw [Matrix.mul_apply, Finset.sum_eq_zero (fun z _ => (hemp.false z).elim)]
    have h02 : bc 2 = (bc 0).flip := by
      have h0 := c₁.hbd 0
      have h2 := c₁.hbd 2
      cases hb : b <;> rw [hb] at h0 h2 hcompat
      · cases hc0 : bc 0 <;> cases hc2 : bc 2
        · exfalso; apply hcompat; intro s
          have h1 : bc 1 = .red := by
            simpa [hb, Equiv.swap_apply_def, hc2] using (c₁.hbd 1).symm
          have h3 : bc 3 = .red := by
            simpa [hb, Equiv.swap_apply_def, hc0] using (c₁.hbd 3).symm
          fin_cases s <;> simp [Equiv.swap_apply_def, hc0, h1, hc2, h3]
        · simp
        · simp
        · exfalso; apply hcompat; intro s
          have h1 : bc 1 = .green := by
            simpa [hb, Equiv.swap_apply_def, hc2] using (c₁.hbd 1).symm
          have h3 : bc 3 = .green := by
            simpa [hb, Equiv.swap_apply_def, hc0] using (c₁.hbd 3).symm
          fin_cases s <;> simp [Equiv.swap_apply_def, hc0, h1, hc2, h3]
      · cases hc0 : bc 0 <;> cases hc2 : bc 2
        · exfalso; apply hcompat; intro s
          have h1 : bc 1 = .red := by
            simpa [hb, Equiv.swap_apply_def, hc0] using (c₁.hbd 1).symm
          have h3 : bc 3 = .red := by
            simpa [hb, Equiv.swap_apply_def, hc2] using (c₁.hbd 3).symm
          fin_cases s <;> simp [Equiv.swap_apply_def, hc0, h1, hc2, h3]
        · simp
        · simp
        · exfalso; apply hcompat; intro s
          have h1 : bc 1 = .green := by
            simpa [hb, Equiv.swap_apply_def, hc0] using (c₁.hbd 1).symm
          have h3 : bc 3 = .green := by
            simpa [hb, Equiv.swap_apply_def, hc2] using (c₁.hbd 3).symm
          fin_cases s <;> simp [Equiv.swap_apply_def, hc0, h1, hc2, h3]
    simp only [dotBoundary, toSymMatrix_diagEnd, ↓reduceIte, h02, ← map_add]
    cases bc 0 <;> simp

/-- Classification of the four colourings of `crossingSmoothing b`: two monochromatic
(`monoColoring b .red`, `monoColoring b .green`) and two alternating
(`altColoring b .red`, `altColoring b .green`). -/
def crossingColoringEquiv (b : Bool) :
    (Color ⊕ Color) ≃ (crossingSmoothing b).Coloring where
  toFun
    | .inl κ => monoColoring b κ
    | .inr κ => altColoring b κ
  invFun c :=
    if c.bd 0 = c.bd 2 then .inl (c.bd 0) else .inr (c.bd 0)
  left_inv x := by
    rcases x with κ | κ
    · simp [monoColoring]
    · cases b <;> cases κ <;> simp [altColoring, Equiv.swap_apply_def]
  right_inv c := by
    have h0 := c.hbd 0
    have h2 := c.hbd 2
    by_cases h02 : c.bd 0 = c.bd 2
    · simp only [ite_eq_left h02]
      ext s
      · cases b
        · have h0' : c.bd 3 = c.bd 0 := by
            simpa [crossingSmoothing, Equiv.swap_apply_def] using h0
          have h2' : c.bd 1 = c.bd 2 := by
            simpa [crossingSmoothing, Equiv.swap_apply_def] using h2
          fin_cases s <;> simp_all [monoColoring]
        · have h0' : c.bd 1 = c.bd 0 := by
            simpa [crossingSmoothing, Equiv.swap_apply_def] using h0
          have h2' : c.bd 3 = c.bd 2 := by
            simpa [crossingSmoothing, Equiv.swap_apply_def] using h2
          fin_cases s <;> simp_all [monoColoring]
      · exact Fin.elim0 s
    · simp only [ite_eq_right h02]
      have hflip : c.bd 2 = (c.bd 0).flip := by
        cases hc0 : c.bd 0 <;> cases hc2 : c.bd 2 <;> simp_all
      ext s
      · cases b
        · have h0' : c.bd 3 = c.bd 0 := by
            simpa [crossingSmoothing, Equiv.swap_apply_def] using h0
          have h2' : c.bd 1 = c.bd 2 := by
            simpa [crossingSmoothing, Equiv.swap_apply_def] using h2
          fin_cases s <;> simp_all [altColoring, Equiv.swap_apply_def]
        · have h0' : c.bd 1 = c.bd 0 := by
            simpa [crossingSmoothing, Equiv.swap_apply_def] using h0
          have h2' : c.bd 3 = c.bd 2 := by
            simpa [crossingSmoothing, Equiv.swap_apply_def] using h2
          fin_cases s <;> simp_all [altColoring, Equiv.swap_apply_def]
      · exact Fin.elim0 s

end Cob1

end Papers.arxiv_math_0606542
