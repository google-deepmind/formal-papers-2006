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

public import Mathlib.Algebra.Group.Invertible.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Ring

/-!
# Section 4: Elementary Algebra, Colors, and Quadratic Extension Helper

This module formalizes:

- **Lemma 4.1** (`lem:ElementaryAlgebra`): In any ring `R` where `2` is invertible, for an
  involution `b : R` (`b * b = 1`), the elements `r = ⅟2 * (1 + b)` and `g = ⅟2 * (1 - b)`
  satisfy:
  1. `r * r = r` and `g * g = g` (`redProj_idem`, `greenProj_idem`),
  2. `r + g = 1` (`redProj_add_greenProj`),
  3. `r * g = 0` and `g * r = 0` (`redProj_mul_greenProj`, `greenProj_mul_redProj`),
  4. `b * r = r`, `r * b = r`, `b * g = -g`, `g * b = -g` (`mul_redProj`, `mul_greenProj`, etc.).
- **`Color`**: the two-element color type (`red` and `green`) with negation and sign (`±1`).
- **`QuadExt R`**: the rank-4 free commutative `R`-algebra `R[u, v] / (u^2 - 2, v^2 + 2)` used
  as the codomain of the faithful symmetric matrix embedding of `Cob1`.
-/

public section

namespace Papers.arxiv_math_0606542

section ElementaryAlgebra

variable {R : Type*} [Ring R] [Invertible (2 : R)]

/-- The red eigenprojection `r = (1 + b) / 2` associated to an involution `b`. -/
def redProj (b : R) : R :=
  ⅟2 * (1 + b)

theorem redProj_def (b : R) : redProj b = ⅟2 * (1 + b) := by rfl

/-- The green eigenprojection `g = (1 - b) / 2` associated to an involution `b`. -/
def greenProj (b : R) : R :=
  ⅟2 * (1 - b)

theorem greenProj_def (b : R) : greenProj b = ⅟2 * (1 - b) := by rfl

private theorem invOf_two_mul_two : (⅟2 : R) * 2 = 1 :=
  invOf_mul_self 2

private theorem two_mul_invOf_two : (2 : R) * ⅟2 = 1 :=
  mul_invOf_self 2

private theorem invOf_two_add_invOf_two : (⅟2 : R) + ⅟2 = 1 := by
  calc (⅟2 : R) + ⅟2 = 2 * ⅟2 := (two_mul (⅟2 : R)).symm
    _ = 1 := two_mul_invOf_two

private theorem invOf_two_comm (x : R) : (⅟2 : R) * x = x * ⅟2 := by
  have h : (2 : R) * (⅟2 * x) = (2 : R) * (x * ⅟2) := by
    calc (2 : R) * (⅟2 * x) = ((2 : R) * ⅟2) * x := (mul_assoc _ _ _).symm
      _ = x := by rw [two_mul_invOf_two, one_mul]
      _ = x * ((2 : R) * ⅟2) := by rw [two_mul_invOf_two, mul_one]
      _ = (x * 2) * ⅟2 := (mul_assoc _ _ _).symm
      _ = (2 * x) * ⅟2 := by rw [mul_two, two_mul]
      _ = 2 * (x * ⅟2) := mul_assoc _ _ _
  calc (⅟2 : R) * x = (⅟2 * 2) * (⅟2 * x) := by rw [invOf_two_mul_two, one_mul]
    _ = ⅟2 * (2 * (⅟2 * x)) := mul_assoc _ _ _
    _ = ⅟2 * (2 * (x * ⅟2)) := by rw [h]
    _ = (⅟2 * 2) * (x * ⅟2) := (mul_assoc _ _ _).symm
    _ = x * ⅟2 := by rw [invOf_two_mul_two, one_mul]

/-- Lemma 4.1(2): `r + g = 1`. -/
theorem redProj_add_greenProj (b : R) : redProj b + greenProj b = 1 := by
  simp only [redProj, greenProj, ← mul_add, add_add_sub_cancel, one_add_one_eq_two,
    invOf_two_mul_two]

/-- Lemma 4.1(4a): `b * r = r`. -/
theorem mul_redProj {b : R} (hb : b * b = 1) : b * redProj b = redProj b := by
  calc b * redProj b = (b * ⅟2) * (1 + b) := (mul_assoc _ _ _).symm
    _ = (⅟2 * b) * (1 + b) := by rw [invOf_two_comm b]
    _ = ⅟2 * (b * (1 + b)) := mul_assoc _ _ _
    _ = ⅟2 * (1 + b) := by rw [mul_add, mul_one, hb, add_comm]

/-- Lemma 4.1(4a'): `r * b = r`. -/
theorem redProj_mul {b : R} (hb : b * b = 1) : redProj b * b = redProj b := by
  simp only [redProj, mul_assoc, add_mul, one_mul, hb, add_comm]

/-- Lemma 4.1(4b): `b * g = -g`. -/
theorem mul_greenProj {b : R} (hb : b * b = 1) : b * greenProj b = -greenProj b := by
  calc b * greenProj b = (b * ⅟2) * (1 - b) := (mul_assoc _ _ _).symm
    _ = (⅟2 * b) * (1 - b) := by rw [invOf_two_comm b]
    _ = ⅟2 * (b * (1 - b)) := mul_assoc _ _ _
    _ = ⅟2 * -(1 - b) := by rw [mul_sub, mul_one, hb, neg_sub]
    _ = -greenProj b := mul_neg _ _

/-- Lemma 4.1(4b'): `g * b = -g`. -/
theorem greenProj_mul {b : R} (hb : b * b = 1) : greenProj b * b = -greenProj b := by
  simp only [greenProj, mul_assoc, sub_mul, one_mul, hb, ← mul_neg, neg_sub]

/-- Lemma 4.1(1a): `r * r = r`. -/
theorem redProj_idem {b : R} (hb : b * b = 1) : redProj b * redProj b = redProj b := by
  calc redProj b * redProj b
      = ⅟2 * (1 + b) * redProj b := rfl
    _ = ⅟2 * ((1 + b) * redProj b) := mul_assoc _ _ _
    _ = ⅟2 * (redProj b + b * redProj b) := by rw [add_mul, one_mul]
    _ = ⅟2 * (2 * redProj b) := by rw [mul_redProj hb, two_mul]
    _ = (⅟2 * 2) * redProj b := (mul_assoc _ _ _).symm
    _ = redProj b := by rw [invOf_two_mul_two, one_mul]

/-- Lemma 4.1(1b): `g * g = g`. -/
theorem greenProj_idem {b : R} (hb : b * b = 1) : greenProj b * greenProj b = greenProj b := by
  calc greenProj b * greenProj b
      = ⅟2 * (1 - b) * greenProj b := rfl
    _ = ⅟2 * ((1 - b) * greenProj b) := mul_assoc _ _ _
    _ = ⅟2 * (greenProj b - b * greenProj b) := by rw [sub_mul, one_mul]
    _ = ⅟2 * (2 * greenProj b) := by rw [mul_greenProj hb, sub_neg_eq_add, two_mul]
    _ = (⅟2 * 2) * greenProj b := (mul_assoc _ _ _).symm
    _ = greenProj b := by rw [invOf_two_mul_two, one_mul]

/-- Lemma 4.1(3a): `r * g = 0`. -/
theorem redProj_mul_greenProj {b : R} (hb : b * b = 1) : redProj b * greenProj b = 0 := by
  calc redProj b * greenProj b
      = ⅟2 * ((1 + b) * greenProj b) := by simp only [redProj, mul_assoc]
    _ = ⅟2 * (greenProj b + b * greenProj b) := by rw [add_mul, one_mul]
    _ = ⅟2 * 0 := by rw [mul_greenProj hb, add_neg_cancel]
    _ = 0 := mul_zero _

/-- Lemma 4.1(3b): `g * r = 0`. -/
theorem greenProj_mul_redProj {b : R} (hb : b * b = 1) : greenProj b * redProj b = 0 := by
  calc greenProj b * redProj b
      = ⅟2 * ((1 - b) * redProj b) := by simp only [greenProj, mul_assoc]
    _ = ⅟2 * (redProj b - b * redProj b) := by rw [sub_mul, one_mul]
    _ = ⅟2 * 0 := by rw [mul_redProj hb, sub_self]
    _ = 0 := mul_zero _

/-- Combined statement of Lemma 4.1 (`lem:ElementaryAlgebra`). -/
theorem elementary_algebra {b : R} (hb : b * b = 1) :
    (redProj b * redProj b = redProj b ∧ greenProj b * greenProj b = greenProj b) ∧
    (redProj b + greenProj b = 1) ∧
    (redProj b * greenProj b = 0 ∧ greenProj b * redProj b = 0) ∧
    (b * redProj b = redProj b ∧ b * greenProj b = -greenProj b) :=
  ⟨⟨redProj_idem hb, greenProj_idem hb⟩,
   redProj_add_greenProj b,
   ⟨redProj_mul_greenProj hb, greenProj_mul_redProj hb⟩,
   ⟨mul_redProj hb, mul_greenProj hb⟩⟩

end ElementaryAlgebra

/-! ### The two-color type `Color` (red and green) -/

/-- The two colors `red` and `green` used throughout Bar-Natan and Morrison. -/
inductive Color : Type
  | red
  | green
  deriving DecidableEq, Repr

namespace Color

instance : Fintype Color where
  elems := {.red, .green}
  complete c := by cases c <;> simp

@[simp]
theorem card : Fintype.card Color = 2 := rfl

/-- Swap `red` and `green`. -/
def flip : Color → Color
  | .red => .green
  | .green => .red

@[simp] theorem flip_red : flip .red = .green := by rfl
@[simp] theorem flip_green : flip .green = .red := by rfl
@[simp] theorem flip_flip (c : Color) : c.flip.flip = c := by cases c <;> rfl
theorem flip_ne (c : Color) : c.flip ≠ c := by cases c <;> decide

theorem flip_injective : Function.Injective flip :=
  Function.LeftInverse.injective flip_flip

/-- Equivalence between `Bool` and `Color` (`true ↦ red`, `false ↦ green`). -/
def equivBool : Color ≃ Bool where
  toFun | .red => true | .green => false
  invFun | true => .red | false => .green
  left_inv c := by cases c <;> rfl
  right_inv b := by cases b <;> rfl

/-- The sign `+1` for `red` and `-1` for `green` (eigenvalue of the dot `b`). -/
def sign {R : Type*} [Ring R] : Color → R
  | .red => 1
  | .green => -1

@[simp] theorem sign_red {R : Type*} [Ring R] : (Color.red.sign : R) = 1 := by rfl
@[simp] theorem sign_green {R : Type*} [Ring R] : (Color.green.sign : R) = -1 := by rfl
@[simp] theorem sign_mul_sign {R : Type*} [Ring R] (c : Color) :
    (c.sign : R) * c.sign = 1 := by cases c <;> simp

/-- The Lee Frobenius eigenvalue `λ(red) = 2`, `λ(green) = -2`. -/
def lambda {R : Type*} [Ring R] (c : Color) : R :=
  2 * c.sign

@[simp] theorem lambda_red {R : Type*} [Ring R] : (Color.red.lambda : R) = 2 := by
  simp [lambda]

@[simp] theorem lambda_green {R : Type*} [Ring R] : (Color.green.lambda : R) = -2 := by
  simp [lambda]

/-- When `2` is invertible in `R`, `λ(c) = ±2` is a unit with inverse `⅟2 * sign c`. -/
def lambdaUnit {R : Type*} [Ring R] [Invertible (2 : R)] (c : Color) : Rˣ where
  val := c.lambda
  inv := ⅟2 * c.sign
  val_inv := by
    cases c <;> simp [lambda]
  inv_val := by
    cases c <;> simp [lambda]

@[simp]
theorem lambdaUnit_val {R : Type*} [Ring R] [Invertible (2 : R)] (c : Color) :
    (c.lambdaUnit (R := R) : R) = c.lambda := by rfl

@[simp]
theorem lambdaUnit_inv_val {R : Type*} [Ring R] [Invertible (2 : R)] (c : Color) :
    (((c.lambdaUnit (R := R))⁻¹ : Rˣ) : R) = ⅟2 * c.sign := by rfl

end Color

/-! ### The rank-4 quadratic extension `QuadExt R = R[u, v]/(u^2 - 2, v^2 + 2)` -/

/-- Elements of `R[u, v] / (u^2 - 2, v^2 + 2)` represented by 4 coordinates
`a + b*u + c*v + d*u*v`. Used internally for the faithful symmetric matrix representation
of `Cob1 R k`. -/
@[ext]
structure QuadExt (R : Type*) where
  /-- Constant coefficient (`1`-component). -/
  a : R
  /-- Coefficient of `u` (where `u^2 = 2`). -/
  b : R
  /-- Coefficient of `v` (where `v^2 = -2`). -/
  c : R
  /-- Coefficient of `u * v`. -/
  d : R

namespace QuadExt

variable {R : Type*} [CommRing R]

/-- Canonical ring inclusion `R → QuadExt R`. -/
def ofBase (r : R) : QuadExt R := ⟨r, 0, 0, 0⟩

/-- The square root `u` of `2`. -/
def u : QuadExt R := ⟨0, 1, 0, 0⟩

/-- The square root `v` of `-2`. -/
def v : QuadExt R := ⟨0, 0, 1, 0⟩

instance : Zero (QuadExt R) := ⟨⟨0, 0, 0, 0⟩⟩
instance : One (QuadExt R) := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add (QuadExt R) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩⟩
instance : Neg (QuadExt R) := ⟨fun x => ⟨-x.a, -x.b, -x.c, -x.d⟩⟩
instance : Sub (QuadExt R) := ⟨fun x y => ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩⟩
instance : Mul (QuadExt R) :=
  ⟨fun x y =>
    ⟨x.a * y.a + 2 * x.b * y.b - 2 * x.c * y.c - 4 * x.d * y.d,
     x.a * y.b + x.b * y.a - 2 * x.c * y.d - 2 * x.d * y.c,
     x.a * y.c + x.c * y.a + 2 * x.b * y.d + 2 * x.d * y.b,
     x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b⟩⟩

@[simp] theorem zero_a : (0 : QuadExt R).a = 0 := by rfl
@[simp] theorem zero_b : (0 : QuadExt R).b = 0 := by rfl
@[simp] theorem zero_c : (0 : QuadExt R).c = 0 := by rfl
@[simp] theorem zero_d : (0 : QuadExt R).d = 0 := by rfl
@[simp] theorem one_a : (1 : QuadExt R).a = 1 := by rfl
@[simp] theorem one_b : (1 : QuadExt R).b = 0 := by rfl
@[simp] theorem one_c : (1 : QuadExt R).c = 0 := by rfl
@[simp] theorem one_d : (1 : QuadExt R).d = 0 := by rfl
@[simp] theorem add_a (x y : QuadExt R) : (x + y).a = x.a + y.a := by rfl
@[simp] theorem add_b (x y : QuadExt R) : (x + y).b = x.b + y.b := by rfl
@[simp] theorem add_c (x y : QuadExt R) : (x + y).c = x.c + y.c := by rfl
@[simp] theorem add_d (x y : QuadExt R) : (x + y).d = x.d + y.d := by rfl
@[simp] theorem neg_a (x : QuadExt R) : (-x).a = -x.a := by rfl
@[simp] theorem neg_b (x : QuadExt R) : (-x).b = -x.b := by rfl
@[simp] theorem neg_c (x : QuadExt R) : (-x).c = -x.c := by rfl
@[simp] theorem neg_d (x : QuadExt R) : (-x).d = -x.d := by rfl
@[simp] theorem sub_a (x y : QuadExt R) : (x - y).a = x.a - y.a := by rfl
@[simp] theorem sub_b (x y : QuadExt R) : (x - y).b = x.b - y.b := by rfl
@[simp] theorem sub_c (x y : QuadExt R) : (x - y).c = x.c - y.c := by rfl
@[simp] theorem sub_d (x y : QuadExt R) : (x - y).d = x.d - y.d := by rfl
@[simp] theorem mul_a (x y : QuadExt R) :
    (x * y).a = x.a * y.a + 2 * x.b * y.b - 2 * x.c * y.c - 4 * x.d * y.d := by rfl
@[simp] theorem mul_b (x y : QuadExt R) :
    (x * y).b = x.a * y.b + x.b * y.a - 2 * x.c * y.d - 2 * x.d * y.c := by rfl
@[simp] theorem mul_c (x y : QuadExt R) :
    (x * y).c = x.a * y.c + x.c * y.a + 2 * x.b * y.d + 2 * x.d * y.b := by rfl
@[simp] theorem mul_d (x y : QuadExt R) :
    (x * y).d = x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b := by rfl
@[simp] theorem ofBase_a (r : R) : (ofBase r).a = r := by rfl
@[simp] theorem ofBase_b (r : R) : (ofBase r).b = 0 := by rfl
@[simp] theorem ofBase_c (r : R) : (ofBase r).c = 0 := by rfl
@[simp] theorem ofBase_d (r : R) : (ofBase r).d = 0 := by rfl
@[simp] theorem u_a : (u : QuadExt R).a = 0 := by rfl
@[simp] theorem u_b : (u : QuadExt R).b = 1 := by rfl
@[simp] theorem u_c : (u : QuadExt R).c = 0 := by rfl
@[simp] theorem u_d : (u : QuadExt R).d = 0 := by rfl
@[simp] theorem v_a : (v : QuadExt R).a = 0 := by rfl
@[simp] theorem v_b : (v : QuadExt R).b = 0 := by rfl
@[simp] theorem v_c : (v : QuadExt R).c = 1 := by rfl
@[simp] theorem v_d : (v : QuadExt R).d = 0 := by rfl

instance : CommRing (QuadExt R) where
  add_assoc x y z := by
    ext <;> simp only [add_a, add_b, add_c, add_d] <;> ring
  zero_add x := by
    ext <;> simp only [add_a, add_b, add_c, add_d, zero_a, zero_b, zero_c, zero_d] <;> ring
  add_zero x := by
    ext <;> simp only [add_a, add_b, add_c, add_d, zero_a, zero_b, zero_c, zero_d] <;> ring
  add_comm x y := by
    ext <;> simp only [add_a, add_b, add_c, add_d] <;> ring
  neg_add_cancel x := by
    ext <;> simp only [add_a, add_b, add_c, add_d, neg_a, neg_b, neg_c, neg_d,
      zero_a, zero_b, zero_c, zero_d] <;> ring
  sub_eq_add_neg x y := by
    ext <;> simp only [sub_a, sub_b, sub_c, sub_d, add_a, add_b, add_c, add_d,
      neg_a, neg_b, neg_c, neg_d] <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc x y z := by
    ext <;> simp only [mul_a, mul_b, mul_c, mul_d] <;> ring
  one_mul x := by
    ext <;> simp only [mul_a, mul_b, mul_c, mul_d, one_a, one_b, one_c, one_d] <;> ring
  mul_one x := by
    ext <;> simp only [mul_a, mul_b, mul_c, mul_d, one_a, one_b, one_c, one_d] <;> ring
  left_distrib x y z := by
    ext <;> simp only [mul_a, mul_b, mul_c, mul_d, add_a, add_b, add_c, add_d] <;> ring
  right_distrib x y z := by
    ext <;> simp only [mul_a, mul_b, mul_c, mul_d, add_a, add_b, add_c, add_d] <;> ring
  zero_mul x := by
    ext <;> simp only [mul_a, mul_b, mul_c, mul_d, zero_a, zero_b, zero_c, zero_d] <;> ring
  mul_zero x := by
    ext <;> simp only [mul_a, mul_b, mul_c, mul_d, zero_a, zero_b, zero_c, zero_d] <;> ring
  mul_comm x y := by
    ext <;> simp only [mul_a, mul_b, mul_c, mul_d] <;> ring

/-- The canonical ring homomorphism `R →+* QuadExt R`. -/
def ofBaseHom : R →+* QuadExt R where
  toFun := ofBase
  map_one' := rfl
  map_mul' x y := by ext <;> simp
  map_zero' := rfl
  map_add' x y := by ext <;> simp

theorem ofBaseHom_apply (r : R) : ofBaseHom r = ofBase r := by rfl

theorem ofBaseHom_injective : Function.Injective (ofBaseHom (R := R)) := by
  intro x y h
  exact congrArg QuadExt.a h

theorem u_mul_u : (u : QuadExt R) * u = ofBaseHom 2 := by
  ext <;> simp [ofBaseHom_apply]

theorem v_mul_v : (v : QuadExt R) * v = ofBaseHom (-2) := by
  ext <;> simp [ofBaseHom_apply]

/-- The unit `α(red) = u` (with `u^2 = 2`) and `α(green) = v` (with `v^2 = -2`) in `QuadExt R`. -/
def alphaUnit [Invertible (2 : R)] : Color → (QuadExt R)ˣ
  | .red =>
    { val := u
      inv := ofBaseHom (⅟2) * u
      val_inv := by
        rw [mul_comm u, mul_assoc, u_mul_u, ← map_mul, invOf_mul_self, map_one]
      inv_val := by
        rw [mul_assoc, u_mul_u, ← map_mul, invOf_mul_self, map_one] }
  | .green =>
    { val := v
      inv := ofBaseHom (-⅟2) * v
      val_inv := by
        rw [mul_comm v, mul_assoc, v_mul_v, ← map_mul, neg_mul_neg, invOf_mul_self, map_one]
      inv_val := by
        rw [mul_assoc, v_mul_v, ← map_mul, neg_mul_neg, invOf_mul_self, map_one] }

theorem alphaUnit_sq [Invertible (2 : R)] (c : Color) :
    alphaUnit (R := R) c ^ (2 : ℤ) = Units.map ofBaseHom.toMonoidHom (c.lambdaUnit (R := R)) := by
  apply Units.ext
  rw [zpow_two, Units.val_mul, Units.coe_map]
  cases c
  · simp [alphaUnit, Color.lambdaUnit_val, u_mul_u]
  · simp [alphaUnit, Color.lambdaUnit_val, v_mul_v]

theorem alphaUnit_zpow_two_mul [Invertible (2 : R)] (c : Color) (k : ℤ) :
    ((alphaUnit (R := R) c ^ (2 * k) : (QuadExt R)ˣ) : QuadExt R) =
      ofBaseHom ((c.lambdaUnit (R := R) ^ k : Rˣ) : R) := by
  rw [zpow_mul, alphaUnit_sq, ← map_zpow (Units.map (ofBaseHom (R := R)).toMonoidHom)]
  rfl

end QuadExt

end Papers.arxiv_math_0606542
