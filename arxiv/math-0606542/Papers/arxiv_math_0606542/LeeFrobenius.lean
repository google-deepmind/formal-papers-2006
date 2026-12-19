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

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Basis.Bilinear
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.Logic.Equiv.Bool
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Papers.arxiv_math_0606542.ElementaryAlgebra
public import TauCeti.RingTheory.PiTensorProduct.Equiv
public import TauCeti.RingTheory.PiTensorProduct.FiberwiseMul

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.Tactic.Ring

/-!
# Lee's Frobenius Algebra `R[X]/(X^2 - 1)` and Circle Tensors

This module constructs Lee's commutative Frobenius algebra `LeeAlgebra R` (`R[X] / (X^2 - 1)`)
over any commutative ring `R`, its circle tensor products `LeeAlgebra.CircleTensor R ι`, and the
merge (`LeeAlgebra.fiberwiseMul`) and split (`LeeAlgebra.fiberwiseSplit`) maps parallel to
`TauCeti.KnotTheory.Khovanov`.

## Main definitions

- `LeeAlgebra R`: the rank-2 commutative `R`-algebra with basis `{1, X}` and `X^2 = 1`.
- `LeeAlgebra.equivQuotient`: `R`-algebra isomorphism `LeeAlgebra R ≃ₐ[R] R[X] / (X^2 - 1)`.
- `LeeAlgebra.labelBasis R`: the `{1, X}`-basis (`false ↦ 1`, `true ↦ X`) of `LeeAlgebra R`.
- `LeeAlgebra.CircleTensor R ι`: the tensor power `⨂[R] (_ : ι), LeeAlgebra R`.
- `LeeAlgebra.circleDuality R ι`: the Frobenius pairing `(a, b) ↦ counit (a * b)` on
  `LeeAlgebra.CircleTensor R ι`.
- `LeeAlgebra.fiberwiseMul` and `LeeAlgebra.fiberwiseSplit`: merge and split maps along circle
  correspondences.
- `LeeAlgebra.equivColorFun` and `LeeAlgebra.circleEquivColorFun`: when `2` is invertible in `R`,
  the `{1, X} ↔ {r, g}` change-of-basis algebra isomorphisms identifying `LeeAlgebra R` with
  `Color → R` and `LeeAlgebra.CircleTensor R ι` with `(ι → Color) → R`.
-/

public section

namespace Papers.arxiv_math_0606542

open PiTensorProduct Finset
open scoped TensorProduct

universe u

/-! ### The Lee Algebra `R[X]/(X^2 - 1)` -/

/-- Elements of Lee's Frobenius algebra `R[X] / (X^2 - 1)` represented as `fst + snd * X`. -/
@[ext]
structure LeeAlgebra (R : Type u) where
  /-- Coefficient of `1`. -/
  fst : R
  /-- Coefficient of `X`. -/
  snd : R
  deriving DecidableEq

namespace LeeAlgebra

section Ring

variable {R : Type u} [CommRing R]

instance : Zero (LeeAlgebra R) := ⟨⟨0, 0⟩⟩
instance : One (LeeAlgebra R) := ⟨⟨1, 0⟩⟩
instance : Add (LeeAlgebra R) := ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance : Neg (LeeAlgebra R) := ⟨fun x => ⟨-x.fst, -x.snd⟩⟩
instance : Sub (LeeAlgebra R) := ⟨fun x y => ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
instance : Mul (LeeAlgebra R) :=
  ⟨fun x y => ⟨x.fst * y.fst + x.snd * y.snd, x.fst * y.snd + x.snd * y.fst⟩⟩
instance : SMul R (LeeAlgebra R) := ⟨fun r x => ⟨r * x.fst, r * x.snd⟩⟩

@[simp] theorem zero_fst : (0 : LeeAlgebra R).fst = 0 := rfl
@[simp] theorem zero_snd : (0 : LeeAlgebra R).snd = 0 := rfl
@[simp] theorem one_fst : (1 : LeeAlgebra R).fst = 1 := rfl
@[simp] theorem one_snd : (1 : LeeAlgebra R).snd = 0 := rfl
@[simp] theorem add_fst (x y : LeeAlgebra R) : (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem add_snd (x y : LeeAlgebra R) : (x + y).snd = x.snd + y.snd := rfl
@[simp] theorem neg_fst (x : LeeAlgebra R) : (-x).fst = -x.fst := rfl
@[simp] theorem neg_snd (x : LeeAlgebra R) : (-x).snd = -x.snd := rfl
@[simp] theorem sub_fst (x y : LeeAlgebra R) : (x - y).fst = x.fst - y.fst := rfl
@[simp] theorem sub_snd (x y : LeeAlgebra R) : (x - y).snd = x.snd - y.snd := rfl
@[simp] theorem mul_fst (x y : LeeAlgebra R) :
    (x * y).fst = x.fst * y.fst + x.snd * y.snd := rfl
@[simp] theorem mul_snd (x y : LeeAlgebra R) :
    (x * y).snd = x.fst * y.snd + x.snd * y.fst := rfl
@[simp] theorem smul_fst (r : R) (x : LeeAlgebra R) : (r • x).fst = r * x.fst := rfl
@[simp] theorem smul_snd (r : R) (x : LeeAlgebra R) : (r • x).snd = r * x.snd := rfl

instance : CommRing (LeeAlgebra R) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  add_comm a b := by ext <;> simp [add_comm]
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

/-- Canonical `R`-algebra structure map `r ↦ ⟨r, 0⟩`. -/
def ofBase (R : Type u) [CommRing R] : R →+* LeeAlgebra R where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' r s := by ext <;> simp
  map_zero' := rfl
  map_add' r s := by ext <;> simp

instance : Algebra R (LeeAlgebra R) where
  algebraMap := ofBase R
  commutes' _ _ := mul_comm _ _
  smul_def' r x := by ext <;> simp [ofBase]

@[simp]
theorem algebraMap_fst (r : R) : (algebraMap R (LeeAlgebra R) r).fst = r := by rfl

@[simp]
theorem algebraMap_snd (r : R) : (algebraMap R (LeeAlgebra R) r).snd = 0 := by rfl

/-- The distinguished generator `X : LeeAlgebra R` satisfying `X^2 = 1`. -/
def leeX (R : Type u) [CommRing R] : LeeAlgebra R := ⟨0, 1⟩

@[simp] theorem leeX_fst : (leeX R).fst = 0 := by rfl
@[simp] theorem leeX_snd : (leeX R).snd = 1 := by rfl

@[simp]
theorem leeX_mul_leeX : leeX R * leeX R = 1 := by
  ext <;> simp

@[simp]
theorem leeX_sq : (leeX R) ^ 2 = 1 := by
  rw [sq, leeX_mul_leeX]

theorem eq_add_smul_leeX (x : LeeAlgebra R) :
    x = x.fst • (1 : LeeAlgebra R) + x.snd • leeX R := by
  ext <;> simp

/-- `R`-algebra isomorphism `LeeAlgebra R ≃ₐ[R] R[X] / (X^2 - 1)`. -/
noncomputable def equivQuotient (R : Type u) [CommRing R] :
    LeeAlgebra R ≃ₐ[R] Polynomial R ⧸ Ideal.span ({Polynomial.X ^ 2 - 1} : Set (Polynomial R)) := by
  let I : Ideal (Polynomial R) := Ideal.span ({Polynomial.X ^ 2 - 1} : Set (Polynomial R))
  let q : Polynomial R →ₐ[R] Polynomial R ⧸ I := Ideal.Quotient.mkₐ R I
  have hXsq : q Polynomial.X * q Polynomial.X = 1 := by
    have hmem : Polynomial.X ^ 2 - 1 ∈ I := Ideal.subset_span rfl
    have hzero : q (Polynomial.X ^ 2 - 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [map_sub, map_pow, map_one, sq] at hzero
    exact sub_eq_zero.mp hzero
  let toQ : LeeAlgebra R →ₐ[R] Polynomial R ⧸ I :=
    { toFun := fun x => q (Polynomial.C x.fst + Polynomial.C x.snd * Polynomial.X)
      map_one' := by simp [q]
      map_mul' := fun x y => by
        simp only [mul_fst, mul_snd, map_add, map_mul]
        have hcalc :
            (q (Polynomial.C x.fst) + q (Polynomial.C x.snd) * q Polynomial.X) *
            (q (Polynomial.C y.fst) + q (Polynomial.C y.snd) * q Polynomial.X) =
            q (Polynomial.C x.fst) * q (Polynomial.C y.fst) +
              q (Polynomial.C x.snd) * q (Polynomial.C y.snd) *
                (q Polynomial.X * q Polynomial.X) +
              (q (Polynomial.C x.fst) * q (Polynomial.C y.snd) +
                q (Polynomial.C x.snd) * q (Polynomial.C y.fst)) * q Polynomial.X := by ring
        rw [hcalc, hXsq, mul_one]
      map_zero' := by simp [q]
      map_add' := fun x y => by
        simp only [add_fst, add_snd, map_add, add_mul]; ring
      commutes' := fun r => by
        simp only [algebraMap_fst, algebraMap_snd, map_zero, zero_mul, add_zero]
        rfl }
  let fromQ : Polynomial R ⧸ I →ₐ[R] LeeAlgebra R :=
    Ideal.Quotient.liftₐ I (Polynomial.aeval (leeX R)) fun p hp => by
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨r, rfl⟩
      simp [map_mul, map_sub, map_pow, leeX_sq]
  refine AlgEquiv.ofAlgHom toQ fromQ ?_ ?_
  · apply Ideal.Quotient.algHom_ext
    apply Polynomial.algHom_ext
    -- Unfold `AlgHom.comp` and `AlgHom.id` on `q Polynomial.X`.
    change toQ (fromQ (q Polynomial.X)) = q Polynomial.X
    have hfx : fromQ (q Polynomial.X) = leeX R := by
      -- Unfold `Ideal.Quotient.liftₐ` on a quotient generator.
      change (Polynomial.aeval (leeX R)) Polynomial.X = leeX R
      exact Polynomial.aeval_X _
    rw [hfx]
    -- Unfold `toQ` on `leeX R`.
    change q (Polynomial.C (leeX R).fst + Polynomial.C (leeX R).snd * Polynomial.X) = q Polynomial.X
    simp [leeX_fst, leeX_snd]
  · apply AlgHom.ext; intro x
    -- Unfold `AlgHom.comp`, `fromQ`, and `toQ` on `x`.
    change fromQ (toQ x) = x
    -- Unfold `Ideal.Quotient.liftₐ` on `toQ x`.
    change (Polynomial.aeval (leeX R)) (Polynomial.C x.fst + Polynomial.C x.snd * Polynomial.X) = x
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    ext <;> simp

/-- The `{1, X}`-basis of `LeeAlgebra R` indexed by `Bool`: `false ↦ 1`, `true ↦ X`. -/
noncomputable def labelBasis (R : Type u) [CommRing R] : Module.Basis Bool R (LeeAlgebra R) :=
  Module.Basis.ofEquivFun
    { toFun := fun x b => if b then x.snd else x.fst
      invFun := fun f => ⟨f false, f true⟩
      map_add' := fun x y => by funext b; cases b <;> rfl
      map_smul' := fun r x => by funext b; cases b <;> rfl
      left_inv := fun x => by ext <;> rfl
      right_inv := fun f => by funext b; cases b <;> rfl }

@[simp]
theorem labelBasis_false : labelBasis R false = 1 := by
  apply (labelBasis R).repr.injective
  ext b; cases b <;> simp [labelBasis]

@[simp]
theorem labelBasis_true : labelBasis R true = leeX R := by
  apply (labelBasis R).repr.injective
  ext b; cases b <;> simp [labelBasis]

@[simp]
theorem labelBasis_repr_false (x : LeeAlgebra R) : (labelBasis R).repr x false = x.fst := by
  simp [labelBasis]

@[simp]
theorem labelBasis_repr_true (x : LeeAlgebra R) : (labelBasis R).repr x true = x.snd := by
  simp [labelBasis]

@[simp]
theorem labelBasis_mul (a b : Bool) :
    labelBasis R a * labelBasis R b = labelBasis R (Bool.xor a b) := by
  cases a <;> cases b <;> simp

/-- The Frobenius counit `ε(a + bX) = b`. -/
def counit (R : Type u) [CommRing R] : LeeAlgebra R →ₗ[R] R where
  toFun x := x.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem counit_apply (x : LeeAlgebra R) : counit R x = x.snd := by rfl

theorem counit_labelBasis_mul (a b : Bool) :
    counit R (labelBasis R a * labelBasis R b) = if a = !b then 1 else 0 := by
  cases a <;> cases b <;> simp

end Ring

/-! ### Circle Tensors, Frobenius Duality, Merge, and Split -/

section CircleTensor

variable (R : Type u) [CommRing R]

/-- The Lee circle tensor on a finite set `ι` of circles: `⨂[R] (_ : ι), LeeAlgebra R`. -/
abbrev CircleTensor (ι : Type*) : Type _ :=
  ⨂[R] _ : ι, LeeAlgebra R

/-- The `{1, X}`-labelling basis of `CircleTensor R ι`, indexed by `ι → Bool`. -/
noncomputable def circleBasis (ι : Type*) [Finite ι] :
    Module.Basis (ι → Bool) R (CircleTensor R ι) :=
  Basis.piTensorProduct fun _ => labelBasis R

variable {R}

@[simp]
theorem circleBasis_apply {ι : Type*} [Finite ι] (l : ι → Bool) :
    circleBasis R ι l = ⨂ₜ[R] i, labelBasis R (l i) :=
  Basis.piTensorProduct_apply _ l

@[simp]
theorem circleBasis_repr_tprod {ι : Type*} [Fintype ι] (x : ι → LeeAlgebra R) (l : ι → Bool) :
    (circleBasis R ι).repr (tprod R x) l = ∏ i, (labelBasis R).repr (x i) (l i) :=
  Basis.piTensorProduct_repr_tprod_apply _ x l

@[simp↓]
theorem circleBasis_false {ι : Type*} [Finite ι] :
    circleBasis R ι (fun _ => false) = 1 := by
  rw [circleBasis_apply]
  simp only [labelBasis_false]
  rfl

theorem circleBasis_mul {ι : Type*} [Finite ι] (l k : ι → Bool) :
    circleBasis R ι l * circleBasis R ι k = circleBasis R ι (fun i => Bool.xor (l i) (k i)) := by
  simp only [circleBasis_apply, tprod_mul_tprod]
  congr 1
  funext i
  exact labelBasis_mul (l i) (k i)

variable (R)

/-- The perfect Frobenius pairing on `CircleTensor R ι`: complementary labellings pair to `1`
and all other pairs pair to `0`. -/
noncomputable def circleDuality (ι : Type*) [Fintype ι] :
    CircleTensor R ι ≃ₗ[R] Module.Dual R (CircleTensor R ι) :=
  (circleBasis R ι).equiv (circleBasis R ι).dualBasis
    (Equiv.piCongrRight fun _ => Equiv.boolNot)

variable {R}

@[simp↓]
theorem circleDuality_apply_circleBasis {ι : Type*} [Fintype ι] (x : CircleTensor R ι)
    (l : ι → Bool) :
    circleDuality R ι x (circleBasis R ι l) = (circleBasis R ι).repr x (fun i => !l i) := by
  classical
  refine LinearMap.congr_fun
    (f := (circleDuality R ι).toLinearMap.flip (circleBasis R ι l))
    (g := (circleBasis R ι).coord (fun i => !l i)) ?_ x
  apply (circleBasis R ι).ext
  intro k
  simp only [LinearMap.flip_apply, LinearEquiv.coe_coe, Module.Basis.coord_apply,
    circleDuality, Module.Basis.equiv_apply, Module.Basis.dualBasis_apply_self,
    Module.Basis.repr_self, Finsupp.single_apply]
  have hiff : (Equiv.piCongrRight (fun _ : ι => Equiv.boolNot)) k = l ↔ k = fun i => !l i := by
    constructor <;> intro h <;> funext i
    · have hi := congrFun h i
      simp only [Equiv.piCongrRight_apply] at hi
      cases hki : k i <;> simp_all
    · -- Unfold `Equiv.piCongrRight` and `Equiv.boolNot` pointwise.
      change (!k i) = l i
      rw [congrFun h i, Bool.not_not]
  by_cases h : k = fun i => !l i
  · rw [ite_eq_left (hiff.mpr h).symm, ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff.mp h'.symm)), ite_eq_right h]

theorem circleDuality_apply_eq_repr_mul {ι : Type*} [Fintype ι] (x y : CircleTensor R ι) :
    circleDuality R ι x y = (circleBasis R ι).repr (x * y) (fun _ => true) := by
  classical
  refine LinearMap.congr_fun
    (f := circleDuality R ι x)
    (g := ((circleBasis R ι).coord (fun _ => true)).comp
      (LinearMap.mul R (CircleTensor R ι) x)) ?_ y
  apply (circleBasis R ι).ext
  intro l
  refine LinearMap.congr_fun
    (f := (circleDuality R ι).toLinearMap.flip (circleBasis R ι l))
    (g := ((circleBasis R ι).coord (fun _ => true)).comp
      ((LinearMap.mul R (CircleTensor R ι)).flip (circleBasis R ι l))) ?_ x
  apply (circleBasis R ι).ext
  intro k
  simp only [LinearMap.flip_apply, LinearEquiv.coe_coe, circleDuality_apply_circleBasis,
    LinearMap.comp_apply, Module.Basis.coord_apply, LinearMap.mul_apply', circleBasis_mul,
    Module.Basis.repr_self, Finsupp.single_apply]
  have hiff : (fun i => Bool.xor (k i) (l i)) = (fun _ => true) ↔ k = (fun i => !l i) := by
    constructor <;> intro h <;> funext i
    · have hi := congrFun h i
      cases hli : l i <;> cases hki : k i <;> simp_all
    · have hi := congrFun h i
      cases hli : l i <;> simp_all
  by_cases h : k = fun i => !l i
  · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mp h)]

theorem circleDuality_comm {ι : Type*} [Fintype ι] (x y : CircleTensor R ι) :
    circleDuality R ι x y = circleDuality R ι y x := by
  rw [circleDuality_apply_eq_repr_mul, circleDuality_apply_eq_repr_mul, mul_comm x y]

/-- Merge map along `f : σ → τ`: `PiTensorProduct.fiberwiseMul` on `LeeAlgebra R`. -/
noncomputable abbrev fiberwiseMul {σ τ : Type*} [Fintype σ] [DecidableEq τ] (f : σ → τ) :
    CircleTensor R σ →ₐ[R] CircleTensor R τ :=
  PiTensorProduct.fiberwiseMul (R := R) (A := fun _ => LeeAlgebra R) f

/-- Split map along `f : σ → τ`: the Frobenius adjoint of `fiberwiseMul f`. -/
noncomputable def fiberwiseSplit {σ τ : Type*} [Fintype σ] [Fintype τ] [DecidableEq τ]
    (f : σ → τ) : CircleTensor R τ →ₗ[R] CircleTensor R σ :=
  (circleDuality R σ).symm.toLinearMap ∘ₗ
    (fiberwiseMul (R := R) f).toLinearMap.dualMap ∘ₗ
    (circleDuality R τ).toLinearMap

@[simp]
theorem circleDuality_fiberwiseSplit {σ τ : Type*} [Fintype σ] [Fintype τ] [DecidableEq τ]
    (f : σ → τ) (x : CircleTensor R τ) (y : CircleTensor R σ) :
    circleDuality R σ (fiberwiseSplit f x) y = circleDuality R τ x (fiberwiseMul f y) := by
  simp [fiberwiseSplit, LinearMap.dualMap_apply]

@[simp]
theorem fiberwiseSplit_id {σ : Type*} [Fintype σ] [DecidableEq σ] :
    fiberwiseSplit (R := R) (id : σ → σ) = LinearMap.id := by
  refine LinearMap.ext fun x => (circleDuality R σ).injective (LinearMap.ext fun y => ?_)
  rw [circleDuality_fiberwiseSplit, LinearMap.id_apply]
  simp [fiberwiseMul]

theorem fiberwiseSplit_comp {σ τ υ : Type*} [Fintype σ] [Fintype τ] [Fintype υ]
    [DecidableEq τ] [DecidableEq υ] (g : τ → υ) (f : σ → τ) :
    (fiberwiseSplit (R := R) f).comp (fiberwiseSplit g) = fiberwiseSplit (g ∘ f) := by
  refine LinearMap.ext fun x => (circleDuality R σ).injective (LinearMap.ext fun y => ?_)
  simp only [LinearMap.comp_apply, circleDuality_fiberwiseSplit]
  rw [← AlgHom.comp_apply, PiTensorProduct.fiberwiseMul_comp]

theorem fiberwiseSplit_equiv {σ τ : Type*} [Fintype σ] [Fintype τ] [DecidableEq τ] (e : σ ≃ τ) :
    fiberwiseSplit (R := R) e =
      (PiTensorProduct.reindex R (fun _ => LeeAlgebra R) e.symm).toLinearMap := by
  classical
  refine LinearMap.ext fun x => (circleDuality R σ).injective (LinearMap.ext fun y => ?_)
  rw [circleDuality_fiberwiseSplit]
  have hmul : ∀ z, fiberwiseMul (R := R) e z =
      PiTensorProduct.reindex R (fun _ => LeeAlgebra R) e z := fun z =>
    congrArg (fun φ : CircleTensor R σ →ₗ[R] CircleTensor R τ => φ z)
      (PiTensorProduct.toLinearMap_fiberwiseMul_equiv (R := R) (B := LeeAlgebra R) e)
  rw [circleDuality_apply_eq_repr_mul, circleDuality_apply_eq_repr_mul]
  have heq : x * fiberwiseMul (R := R) e y =
      PiTensorProduct.reindex R (fun _ => LeeAlgebra R) e
        (PiTensorProduct.reindex R (fun _ => LeeAlgebra R) e.symm x * y) := by
    rw [← hmul, map_mul (fiberwiseMul (R := R) e), hmul, hmul]
    have hinv : PiTensorProduct.reindex R (fun _ => LeeAlgebra R) e
        (PiTensorProduct.reindex R (fun _ => LeeAlgebra R) e.symm x) = x := by
      refine LinearMap.congr_fun
        (f := (PiTensorProduct.reindex R (fun _ => LeeAlgebra R) e).toLinearMap.comp
          (PiTensorProduct.reindex R (fun _ => LeeAlgebra R) e.symm).toLinearMap)
        (g := LinearMap.id) ?_ x
      apply (circleBasis R τ).ext
      intro l
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply,
        circleBasis_apply, PiTensorProduct.reindex_tprod]
      congr 1; funext i; exact congrArg (fun j => labelBasis R (l j)) (e.apply_symm_apply i)
    rw [hinv]
  rw [heq]
  have hrepr : ∀ z : CircleTensor R σ,
      (circleBasis R τ).repr (PiTensorProduct.reindex R (fun _ => LeeAlgebra R) e z)
        (fun _ => true) =
      (circleBasis R σ).repr z (fun _ => true) := by
    intro z
    refine LinearMap.congr_fun
      (f := ((circleBasis R τ).coord (fun _ => true)).comp
        (PiTensorProduct.reindex R (fun _ => LeeAlgebra R) e).toLinearMap)
      (g := (circleBasis R σ).coord (fun _ => true)) ?_ z
    apply (circleBasis R σ).ext
    intro l
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.coord_apply,
      circleBasis_apply, PiTensorProduct.reindex_tprod]
    rw [← circleBasis_apply (fun j => l (e.symm j)), Module.Basis.repr_self,
      ← circleBasis_apply l, Module.Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
    have hiff : (fun j => l (e.symm j)) = (fun _ => true) ↔ l = (fun _ => true) := by
      constructor <;> intro h <;> funext i
      · simpa using congrFun h (e i)
      · exact congrFun h (e.symm i)
    by_cases hl : l = fun _ => true
    · rw [ite_eq_left hl, ite_eq_left (hiff.mpr hl)]
    · rw [ite_eq_right hl, ite_eq_right (mt hiff.mp hl)]
  exact hrepr _

/-- **Projection formula (Frobenius identity)**: `Δ_f (m_f(x) * z) = x * Δ_f(z)`. -/
theorem fiberwiseSplit_fiberwiseMul_mul {σ τ : Type*} [Fintype σ] [Fintype τ] [DecidableEq τ]
    (f : σ → τ) (x : CircleTensor R σ) (z : CircleTensor R τ) :
    fiberwiseSplit f (fiberwiseMul f x * z) = x * fiberwiseSplit f z := by
  apply (circleDuality R σ).injective
  refine LinearMap.ext fun w => ?_
  calc circleDuality R σ (fiberwiseSplit f (fiberwiseMul f x * z)) w
      = circleDuality R τ z (fiberwiseMul f (x * w)) := by
        rw [circleDuality_fiberwiseSplit, circleDuality_apply_eq_repr_mul,
          circleDuality_apply_eq_repr_mul, map_mul (fiberwiseMul f)]
        congr 2; ring
    _ = circleDuality R σ (x * fiberwiseSplit f z) w := by
        rw [← circleDuality_fiberwiseSplit, circleDuality_apply_eq_repr_mul,
          circleDuality_apply_eq_repr_mul]
        congr 2; ring

theorem fiberwiseSplit_eq_fiberwiseMul_surjInv_mul {ρ σ : Type*} [Fintype ρ] [Fintype σ]
    [DecidableEq ρ] [DecidableEq σ] {f : ρ → σ} (hf : Function.Surjective f)
    (x : CircleTensor R σ) :
    fiberwiseSplit f x = fiberwiseMul (Function.surjInv hf) x * fiberwiseSplit f 1 := by
  have hsec : fiberwiseMul (R := R) f (fiberwiseMul (Function.surjInv hf) x) = x :=
    PiTensorProduct.fiberwiseMul_fiberwiseMul_surjInv (R := R) (B := LeeAlgebra R) hf x
  calc fiberwiseSplit f x
      = fiberwiseSplit f (fiberwiseMul f (fiberwiseMul (Function.surjInv hf) x) * 1) := by
        rw [hsec, mul_one]
    _ = fiberwiseMul (Function.surjInv hf) x * fiberwiseSplit f 1 :=
        fiberwiseSplit_fiberwiseMul_mul f _ 1

theorem fiberwiseMul_fiberwiseSplit {ρ σ υ : Type*} [Fintype ρ] [Fintype σ] [DecidableEq σ]
    [DecidableEq υ] {f : ρ → σ} (hf : Function.Surjective f) {g : ρ → υ} {h : σ → υ}
    (hgh : h ∘ f = g) (x : CircleTensor R σ) :
    fiberwiseMul g (fiberwiseSplit f x) =
      fiberwiseMul h x * fiberwiseMul g (fiberwiseSplit f 1) := by
  classical
  have hsec : g ∘ Function.surjInv hf = h := by
    rw [← hgh, Function.comp_assoc, Function.comp_surjInv, Function.comp_id]
  rw [fiberwiseSplit_eq_fiberwiseMul_surjInv_mul hf, map_mul, ← AlgHom.comp_apply,
    PiTensorProduct.fiberwiseMul_comp, hsec]

theorem fiberwiseSplit_fiberwiseMul_of_comp_eq {ρ σ τ υ : Type*} [Fintype ρ] [Fintype σ]
    [Fintype τ] [Fintype υ] [DecidableEq σ] [DecidableEq τ] [DecidableEq υ]
    {f' : ρ → σ} (hf' : Function.Surjective f') {g' : ρ → υ} {f : σ → τ} {g : υ → τ}
    (hcomm : f ∘ f' = g ∘ g')
    (hone : fiberwiseMul g' (fiberwiseSplit f' 1) = fiberwiseSplit (R := R) g 1)
    (x : CircleTensor R σ) :
    fiberwiseSplit g (fiberwiseMul f x) = fiberwiseMul g' (fiberwiseSplit f' x) := by
  classical
  have hsec : f = g ∘ (g' ∘ Function.surjInv hf') := by
    rw [← Function.comp_assoc, ← hcomm, Function.comp_assoc, Function.comp_surjInv,
      Function.comp_id]
  calc fiberwiseSplit g (fiberwiseMul f x)
      = fiberwiseSplit g (fiberwiseMul g (fiberwiseMul (g' ∘ Function.surjInv hf') x) * 1) := by
        rw [mul_one, ← AlgHom.comp_apply, PiTensorProduct.fiberwiseMul_comp, ← hsec]
    _ = fiberwiseMul (g' ∘ Function.surjInv hf') x * fiberwiseSplit g 1 :=
        fiberwiseSplit_fiberwiseMul_mul g _ 1
    _ = fiberwiseMul g' (fiberwiseMul (Function.surjInv hf') x * fiberwiseSplit f' 1) := by
        rw [map_mul, ← AlgHom.comp_apply, PiTensorProduct.fiberwiseMul_comp, hone]
    _ = fiberwiseMul g' (fiberwiseSplit f' x) := by
        rw [← fiberwiseSplit_eq_fiberwiseMul_surjInv_mul hf']

theorem fiberwiseSplit_comp_fiberwiseMul_equiv_comp {σ τ₁ τ₂ υ : Type*} [Fintype σ] [Fintype τ₁]
    [Fintype τ₂] [Fintype υ] [DecidableEq τ₁] [DecidableEq τ₂]
    (e : τ₁ ≃ τ₂) (f : σ → τ₁) (g : υ → τ₁) :
    fiberwiseSplit (R := R) (e ∘ g) ∘ₗ (fiberwiseMul (e ∘ f)).toLinearMap =
      fiberwiseSplit g ∘ₗ (fiberwiseMul f).toLinearMap := by
  refine LinearMap.ext fun x => (circleDuality R υ).injective (LinearMap.ext fun y => ?_)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, circleDuality_fiberwiseSplit]
  have hcomp_f : fiberwiseMul (R := R) (e ∘ f) x = fiberwiseMul e (fiberwiseMul f x) := by
    rw [← AlgHom.comp_apply, PiTensorProduct.fiberwiseMul_comp]
  have hcomp_g : fiberwiseMul (R := R) (e ∘ g) y = fiberwiseMul e (fiberwiseMul g y) := by
    rw [← AlgHom.comp_apply, PiTensorProduct.fiberwiseMul_comp]
  rw [hcomp_f, hcomp_g, circleDuality_apply_eq_repr_mul, circleDuality_apply_eq_repr_mul,
    ← map_mul (fiberwiseMul (R := R) e)]
  let z : CircleTensor R τ₁ := fiberwiseMul f x * fiberwiseMul g y
  refine LinearMap.congr_fun
    (f := ((circleBasis R τ₂).coord (fun _ => true)).comp (fiberwiseMul (R := R) e).toLinearMap)
    (g := (circleBasis R τ₁).coord (fun _ => true)) ?_ z
  apply (circleBasis R τ₁).ext
  intro l
  have hmul : fiberwiseMul (R := R) e (circleBasis R τ₁ l) =
      circleBasis R τ₂ (fun j => l (e.symm j)) := by
    have h1 := congrArg
      (fun φ : CircleTensor R τ₁ →ₗ[R] CircleTensor R τ₂ => φ (circleBasis R τ₁ l))
      (PiTensorProduct.toLinearMap_fiberwiseMul_equiv (R := R) (B := LeeAlgebra R) e)
    simpa only [AlgHom.toLinearMap_apply, LinearEquiv.coe_coe, circleBasis_apply,
      PiTensorProduct.reindex_tprod] using h1
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Module.Basis.coord_apply, hmul,
    Module.Basis.repr_self, Finsupp.single_apply]
  have hiff : (fun j => l (e.symm j)) = (fun _ => true) ↔ l = (fun _ => true) := by
    constructor <;> intro h <;> funext i
    · simpa using congrFun h (e i)
    · exact congrFun h (e.symm i)
  by_cases hl : l = fun _ => true
  · rw [ite_eq_left hl, ite_eq_left (hiff.mpr hl)]
  · rw [ite_eq_right hl, ite_eq_right (mt hiff.mp hl)]

private theorem lf_single_leeX_eq_circleBasis {σ : Type*} [Finite σ] [DecidableEq σ] (u : σ) :
    PiTensorProduct.singleAlgHom (R := R) (A := fun _ => LeeAlgebra R) u (leeX R) =
      circleBasis R σ (fun i => decide (i = u)) := by
  rw [circleBasis_apply, PiTensorProduct.singleAlgHom_apply]
  congr 1
  funext i
  by_cases hi : i = u
  · subst hi; simp
  · simp [hi]

private theorem lf_prod_labelBasis_eq {σ : Type*} (s : Finset σ) (l : σ → Bool) :
    ∏ i ∈ s, labelBasis R (l i) =
      labelBasis R (decide (#(s.filter (fun i => l i = true)) % 2 = 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, ih, labelBasis_mul]
    congr 1
    rw [Finset.filter_insert]
    cases hlx : l x
    · simp
    · have hx' : x ∉ s.filter (fun i => l i = true) := fun h => hx (Finset.mem_filter.mp h).left
      simp only [↓reduceIte, Finset.card_insert_of_notMem hx']
      by_cases hpar : #(s.filter (fun i => l i = true)) % 2 = 1 <;> simp [hpar] <;> omega

private theorem lf_singlePair_fiber_ab {σ τ : Type*} [Fintype σ] [DecidableEq τ] [DecidableEq σ]
    {f : σ → τ} {a b : σ} (hfab : f a = f b)
    (hinj : ∀ x y : σ, f x = f y → x = y ∨ (x = a ∨ x = b) ∧ (y = a ∨ y = b)) :
    Finset.univ.filter (fun i => f i = f a) = {a, b} := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro hfi
    rcases hinj i a hfi with rfl | ⟨hi, _⟩
    · exact Or.inl rfl
    · exact hi
  · rintro (rfl | rfl)
    · rfl
    · exact hfab.symm

private theorem lf_singlePair_fiber_other {σ τ : Type*} [Fintype σ] [DecidableEq τ]
    {f : σ → τ} {a b : σ}
    (hinj : ∀ x y : σ, f x = f y → x = y ∨ (x = a ∨ x = b) ∧ (y = a ∨ y = b))
    {i : σ} (hia : i ≠ a) (hib : i ≠ b) :
    Finset.univ.filter (fun x => f x = f i) = {i} := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hfx
    rcases hinj x i hfx with rfl | ⟨_, hi | hi⟩
    · rfl
    · exact absurd hi hia
    · exact absurd hi hib
  · rintro rfl; rfl

private theorem lf_singlePair_fibPar_iff {σ τ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq τ]
    {f : σ → τ} (hf : Function.Surjective f) {a b : σ} (hab : a ≠ b) (hfab : f a = f b)
    (hinj : ∀ x y : σ, f x = f y → x = y ∨ (x = a ∨ x = b) ∧ (y = a ∨ y = b)) (l : σ → Bool) :
    (∀ j : τ, decide (#((Finset.univ.filter (fun i => f i = j)).filter
        (fun i => l i = true)) % 2 = 1) = true) ↔
      ((fun i => decide (i = a)) = fun i => !l i) ∨
      ((fun i => decide (i = b)) = fun i => !l i) := by
  let fibPar : τ → Bool := fun j =>
    decide (#((Finset.univ.filter (fun i => f i = j)).filter (fun i => l i = true)) % 2 = 1)
  suffices (∀ j, fibPar j = true) ↔
      ((fun i => decide (i = a)) = fun i => !l i) ∨
      ((fun i => decide (i = b)) = fun i => !l i) by exact this
  have hpar_ab : fibPar (f a) = Bool.xor (l a) (l b) := by
    dsimp only [fibPar]
    rw [lf_singlePair_fiber_ab hfab hinj, Finset.filter_insert, Finset.filter_singleton]
    cases hla : l a <;> cases hlb : l b <;> simp [hab]
  have hpar_other : ∀ i : σ, i ≠ a → i ≠ b → fibPar (f i) = l i := by
    intro i hia hib
    dsimp only [fibPar]
    rw [lf_singlePair_fiber_other hinj hia hib, Finset.filter_singleton]
    cases l i <;> simp
  constructor
  · intro hall
    have hab_xor : Bool.xor (l a) (l b) = true := hpar_ab.symm.trans (hall (f a))
    have hother : ∀ i : σ, i ≠ a → i ≠ b → l i = true := fun i hia hib =>
      (hpar_other i hia hib).symm.trans (hall (f i))
    cases hla : l a <;> cases hlb : l b
    · rw [hla, hlb] at hab_xor; simp at hab_xor
    · left; funext i
      by_cases hia : i = a
      · subst hia; simp [hla]
      · by_cases hib : i = b
        · subst hib; simp [hia, hlb]
        · simp [hia, hother i hia hib]
    · right; funext i
      by_cases hib : i = b
      · subst hib; simp [hlb]
      · by_cases hia : i = a
        · subst hia; simp [hib, hla]
        · simp [hib, hother i hia hib]
    · rw [hla, hlb] at hab_xor; simp at hab_xor
  · rintro (ha | hb) j
    · rcases hf j with ⟨i, rfl⟩
      by_cases hfi : f i = f a
      · rw [hfi, hpar_ab]
        have hla : l a = false := by have := congrFun ha a; cases hx : l a <;> simp_all
        have hlb : l b = true := by
          have := congrFun ha b; cases hx : l b <;> simp_all [hab.symm]
        simp [hla, hlb]
      · have hia : i ≠ a := fun h => hfi (congrArg f h)
        have hib : i ≠ b := fun h => hfi ((congrArg f h).trans hfab.symm)
        rw [hpar_other i hia hib]
        have hli := congrFun ha i; cases hx : l i <;> simp_all
    · rcases hf j with ⟨i, rfl⟩
      by_cases hfi : f i = f a
      · rw [hfi, hpar_ab]
        have hla : l a = true := by have := congrFun hb a; cases hx : l a <;> simp_all
        have hlb : l b = false := by have := congrFun hb b; cases hx : l b <;> simp_all
        simp [hla, hlb]
      · have hia : i ≠ a := fun h => hfi (congrArg f h)
        have hib : i ≠ b := fun h => hfi ((congrArg f h).trans hfab.symm)
        rw [hpar_other i hia hib]
        have hli := congrFun hb i; cases hx : l i <;> simp_all

/-- Explicit formula for `fiberwiseSplit f 1` when `f : σ → τ` collapses a single pair `a ≠ b`
onto `f a = f b` and is a bijection elsewhere: `Δ_f(1) = X_a + X_b`. -/
theorem fiberwiseSplit_one_of_single_pair {σ τ : Type*} [Fintype σ] [Fintype τ]
    [DecidableEq σ] [DecidableEq τ] {f : σ → τ} (hf : Function.Surjective f)
    {a b : σ} (hab : a ≠ b) (hfab : f a = f b)
    (hinj : ∀ x y : σ, f x = f y → x = y ∨ (x = a ∨ x = b) ∧ (y = a ∨ y = b)) :
    fiberwiseSplit (R := R) f 1 =
      PiTensorProduct.singleAlgHom (R := R) (A := fun _ => LeeAlgebra R) a (leeX R) +
      PiTensorProduct.singleAlgHom (R := R) (A := fun _ => LeeAlgebra R) b (leeX R) := by
  apply (circleDuality R σ).injective
  apply (circleBasis R σ).ext
  intro l
  rw [circleDuality_fiberwiseSplit, map_add, LinearMap.add_apply,
    lf_single_leeX_eq_circleBasis a, lf_single_leeX_eq_circleBasis b,
    circleDuality_apply_circleBasis, circleDuality_apply_circleBasis,
    Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
  let fibPar : τ → Bool := fun j =>
    decide (#((Finset.univ.filter (fun i => f i = j)).filter (fun i => l i = true)) % 2 = 1)
  have hmul : fiberwiseMul f (circleBasis R σ l) = circleBasis R τ fibPar := by
    rw [circleBasis_apply, PiTensorProduct.fiberwiseMul_tprod_eq_tprod_prod, circleBasis_apply]
    congr 1; funext j; exact lf_prod_labelBasis_eq _ l
  rw [hmul, circleDuality_apply_circleBasis,
    ← circleBasis_false (R := R) (ι := τ), Module.Basis.repr_self, Finsupp.single_apply]
  have hnot_eq : (fun j => !fibPar j) = (fun _ => false) ↔ ∀ j, fibPar j = true := by
    constructor <;> intro h
    · intro j; have hj := congrFun h j; cases hx : fibPar j <;> simp_all
    · funext j; rw [h j]; rfl
  have hcond_iff := lf_singlePair_fibPar_iff hf hab hfab hinj l
  have hdisj : ¬(((fun i => decide (i = a)) = fun i => !l i) ∧
      ((fun i => decide (i = b)) = fun i => !l i)) := by
    rintro ⟨ha, hb⟩
    have h1 := congrFun (ha.trans hb.symm) a
    simp [hab] at h1
  by_cases ha : (fun i => decide (i = a)) = fun i => !l i
  · have hb : ¬((fun i => decide (i = b)) = fun i => !l i) := fun h => hdisj ⟨ha, h⟩
    have hlhs : (fun _ => false) = (fun j => !fibPar j) :=
      (hnot_eq.mpr (hcond_iff.mpr (Or.inl ha))).symm
    rw [ite_eq_left hlhs, ite_eq_left ha, ite_eq_right hb, add_zero]
  · by_cases hb : (fun i => decide (i = b)) = fun i => !l i
    · have hlhs : (fun _ => false) = (fun j => !fibPar j) :=
        (hnot_eq.mpr (hcond_iff.mpr (Or.inr hb))).symm
      rw [ite_eq_left hlhs, ite_eq_right ha, ite_eq_left hb, zero_add]
    · have hlhs : ¬((fun _ => false) = (fun j => !fibPar j)) := by
        intro h
        rcases hcond_iff.mp (hnot_eq.mp h.symm) with h' | h'
        · exact ha h'
        · exact hb h'
      rw [ite_eq_right hlhs, ite_eq_right ha, ite_eq_right hb, add_zero]

end CircleTensor

/-! ### Diagonalization Over `R[1/2]`: `{1, X} ↔ {r, g}` -/

section Diagonalization

variable (R : Type u) [CommRing R] [Invertible (2 : R)]

/-- The red (`(1 + X)/2`) and green (`(1 - X)/2`) orthogonal idempotents in `LeeAlgebra R`. -/
def colorIdem (κ : Color) : LeeAlgebra R :=
  ⟨⅟2, ⅟2 * κ.sign⟩

@[simp] theorem colorIdem_red : colorIdem R .red = ⟨⅟2, ⅟2⟩ := by simp [colorIdem]
@[simp] theorem colorIdem_green : colorIdem R .green = ⟨⅟2, -⅟2⟩ := by simp [colorIdem]

/-- `R`-algebra isomorphism `LeeAlgebra R ≃ₐ[R] (Color → R)` sending `a + bX` to
`(.red ↦ a + b, .green ↦ a - b)`. -/
def equivColorFun : LeeAlgebra R ≃ₐ[R] (Color → R) where
  toFun x κ := x.fst + κ.sign * x.snd
  invFun f := ⟨⅟2 * (f .red + f .green), ⅟2 * (f .red - f .green)⟩
  left_inv x := by
    ext <;> simp only [Color.sign_red, Color.sign_green, one_mul, neg_mul]
    · have h : (x.fst + x.snd) + (x.fst + -x.snd) = 2 * x.fst := by ring
      rw [h, ← mul_assoc, invOf_mul_self, one_mul]
    · have h : (x.fst + x.snd) - (x.fst + -x.snd) = 2 * x.snd := by ring
      rw [h, ← mul_assoc, invOf_mul_self, one_mul]
  right_inv f := by
    funext κ; cases κ <;> simp only [Color.sign_red, Color.sign_green, one_mul, neg_mul]
    · have h : ⅟2 * (f .red + f .green) + ⅟2 * (f .red - f .green) =
          (⅟2 * 2) * f .red := by ring
      rw [h, invOf_mul_self, one_mul]
    · have h : ⅟2 * (f .red + f .green) + -(⅟2 * (f .red - f .green)) =
          (⅟2 * 2) * f .green := by ring
      rw [h, invOf_mul_self, one_mul]
  map_mul' x y := by
    funext κ; cases κ <;> simp <;> ring
  map_add' x y := by
    funext κ; simp only [add_fst, add_snd, Pi.add_apply]; ring
  commutes' r := by
    funext κ; simp

@[simp]
theorem equivColorFun_apply (x : LeeAlgebra R) (κ : Color) :
    equivColorFun R x κ = x.fst + κ.sign * x.snd := by rfl

theorem equivColorFun_colorIdem (κ₁ κ₂ : Color) :
    equivColorFun R (colorIdem R κ₁) κ₂ = if κ₂ = κ₁ then 1 else 0 := by
  cases κ₁ <;> cases κ₂ <;> simp only [equivColorFun_apply, colorIdem, Color.sign_red,
    Color.sign_green, mul_one, mul_neg, one_mul, neg_mul, neg_neg, reduceCtorEq, ↓reduceIte]
  · have h : (⅟2 : R) + ⅟2 = ⅟2 * 2 := by ring
    rw [h, invOf_mul_self]
  · ring
  · ring
  · have h : (⅟2 : R) + ⅟2 = ⅟2 * 2 := by ring
    rw [h, invOf_mul_self]

/-- The `{r, g}`-colouring evaluation algebra homomorphism
`CircleTensor R ι →ₐ[R] ((ι → Color) → R)`. -/
noncomputable def circleToColorFun (ι : Type*) [Fintype ι] :
    CircleTensor R ι →ₐ[R] ((ι → Color) → R) :=
  AlgHom.pi fun c =>
    PiTensorProduct.productMap (R := R) (A := fun _ : ι => LeeAlgebra R) fun i =>
      (Pi.evalAlgHom R (fun _ : Color => R) (c i)).comp (equivColorFun R).toAlgHom

@[simp]
theorem circleToColorFun_tprod {ι : Type*} [Fintype ι] (x : ι → LeeAlgebra R) (c : ι → Color) :
    circleToColorFun R ι (tprod R x) c = ∏ i, equivColorFun R (x i) (c i) := by
  simp [circleToColorFun]

/-- The inverse map `((ι → Color) → R) →ₗ[R] CircleTensor R ι` sending `v` to
`∑ c, v c • ⨂ₜ i, colorIdem R (c i)`. -/
noncomputable def colorFunToCircle (ι : Type*) [Fintype ι] :
    ((ι → Color) → R) →ₗ[R] CircleTensor R ι := by
  classical
  exact
    { toFun := fun v => ∑ c : ι → Color, v c • ⨂ₜ[R] i, colorIdem R (c i)
      map_add' := fun v w => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }

/-- `R`-algebra isomorphism `CircleTensor R ι ≃ₐ[R] ((ι → Color) → R)` diagonalizing Lee's
circle tensor into the `{r, g}`-colouring basis. -/
noncomputable def circleEquivColorFun (ι : Type*) [Fintype ι] :
    CircleTensor R ι ≃ₐ[R] ((ι → Color) → R) := by
  classical
  refine AlgEquiv.ofLinearEquiv
    (LinearEquiv.ofLinearMap (circleToColorFun R ι).toLinearMap (colorFunToCircle R ι) ?_ ?_)
    (map_one (circleToColorFun R ι)) (map_mul (circleToColorFun R ι))
  · refine LinearMap.ext fun v => ?_
    funext c
    simp only [LinearMap.comp_apply, LinearMap.id_apply, AlgHom.toLinearMap_apply,
      colorFunToCircle, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, circleToColorFun_tprod,
      equivColorFun_colorIdem]
    rw [Finset.sum_eq_single c]
    · simp
    · intro c' _ hc'
      have hex : ∃ i, c i ≠ c' i := by
        by_contra hall
        push Not at hall
        exact hc' (funext fun i => (hall i).symm)
      rcases hex with ⟨i, hi⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · apply (circleBasis R ι).ext
    intro l
    simp only [LinearMap.comp_apply, LinearMap.id_apply, AlgHom.toLinearMap_apply,
      circleBasis_apply, circleToColorFun_tprod, colorFunToCircle, LinearMap.coe_mk,
      AddHom.coe_mk]
    have hdecomp : ∀ i : ι,
        labelBasis R (l i) =
          ∑ κ : Color, equivColorFun R (labelBasis R (l i)) κ • colorIdem R κ := fun i => by
      have huniv : (Finset.univ : Finset Color) = {.red, .green} := rfl
      rw [huniv, Finset.sum_pair (by decide)]
      cases l i <;> ext <;> simp only [labelBasis_false, labelBasis_true, equivColorFun_apply,
        one_fst, one_snd, leeX_fst, leeX_snd, Color.sign_red, Color.sign_green,
        colorIdem_red, colorIdem_green, add_fst, add_snd, smul_fst, smul_snd,
        mul_zero, mul_one, add_zero, zero_add, mul_neg, neg_mul]
      · have h : (⅟2 : R) + ⅟2 = ⅟2 * 2 := by ring
        simp [h]
      · ring
      · ring
      · have h : (⅟2 : R) + ⅟2 = ⅟2 * 2 := by ring
        simp [h]
    conv_rhs => rw [show (fun i => labelBasis R (l i)) =
        (fun i => ∑ κ ∈ (Finset.univ : Finset Color),
          equivColorFun R (labelBasis R (l i)) κ • colorIdem R κ) from funext hdecomp]
    rw [MultilinearMap.map_sum_finset]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [MultilinearMap.map_smul_univ]
    rfl

@[simp]
theorem circleEquivColorFun_tprod {ι : Type*} [Fintype ι] (x : ι → LeeAlgebra R) (c : ι → Color) :
    circleEquivColorFun R ι (tprod R x) c = ∏ i, equivColorFun R (x i) (c i) :=
  circleToColorFun_tprod R x c

theorem circleEquivColorFun_symm_single {ι : Type*} [Fintype ι] (c : ι → Color) :
    (circleEquivColorFun R ι).symm (fun c' => by classical exact if c' = c then 1 else 0) =
      ⨂ₜ[R] i, colorIdem R (c i) := by
  classical
  apply (circleEquivColorFun R ι).injective
  rw [AlgEquiv.apply_symm_apply]
  funext c'
  rw [circleEquivColorFun_tprod]
  simp only [equivColorFun_colorIdem]
  by_cases h : c' = c
  · subst h; simp
  · rw [ite_eq_right h]
    have hex : ∃ i, c' i ≠ c i := by
      by_contra hall
      exact h (funext fun i => Classical.byContradiction fun hne => hall ⟨i, hne⟩)
    rcases hex with ⟨i, hi⟩
    exact (Finset.prod_eq_zero (f := fun i => if c' i = c i then (1 : R) else 0)
      (Finset.mem_univ i) (ite_eq_right hi)).symm

variable {R}

/-- Under `circleEquivColorFun`, merging circles along `f : σ → τ` is exact precomposition
`v ↦ v ∘ (· ∘ f)`. -/
theorem circleEquivColorFun_fiberwiseMul {σ τ : Type*} [Fintype σ] [Fintype τ] [DecidableEq τ]
    (f : σ → τ) (x : CircleTensor R σ) (c : τ → Color) :
    circleEquivColorFun R τ (fiberwiseMul f x) c = circleEquivColorFun R σ x (c ∘ f) := by
  let lhs : CircleTensor R σ →ₗ[R] R :=
    (LinearMap.proj c).comp
      ((circleEquivColorFun R τ).toLinearMap.comp (fiberwiseMul f).toLinearMap)
  let rhs : CircleTensor R σ →ₗ[R] R :=
    (LinearMap.proj (c ∘ f)).comp (circleEquivColorFun R σ).toLinearMap
  -- Express both sides as linear functionals `lhs` and `rhs` applied to `x`.
  change lhs x = rhs x
  refine LinearMap.congr_fun ?_ x
  apply (circleBasis R σ).ext
  intro l
  simp only [lhs, rhs, LinearMap.comp_apply, LinearMap.proj_apply, AlgEquiv.toLinearMap_apply,
    AlgHom.toLinearMap_apply, circleBasis_apply, PiTensorProduct.fiberwiseMul_tprod_eq_tprod_prod,
    circleEquivColorFun_tprod, map_prod, Finset.prod_apply]
  rw [← Finset.prod_fiberwise_of_maps_to (g := f) (fun _ _ => Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i hi => ?_
  -- Unfold function composition `(c ∘ f) i` to `c (f i)`.
  change equivColorFun R (labelBasis R (l i)) (c j) =
    equivColorFun R (labelBasis R (l i)) (c (f i))
  rw [(Finset.mem_filter.mp hi).right]

/-- Frobenius pairing in `{r, g}` coordinates:
`⟨x, y⟩ = ∑ c, (∏ i, ⅟2 * (c i).sign) * x_c * y_c`. -/
theorem circleDuality_eq_sum_colorFun {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : CircleTensor R ι) :
    circleDuality R ι x y =
      ∑ c : ι → Color,
        (∏ i : ι, (⅟2 : R) * (c i).sign) *
          circleEquivColorFun R ι x c * circleEquivColorFun R ι y c := by
  let lhs : CircleTensor R ι →ₗ[R] CircleTensor R ι →ₗ[R] R :=
    (circleDuality R ι).toLinearMap
  let rhs : CircleTensor R ι →ₗ[R] CircleTensor R ι →ₗ[R] R :=
    ∑ c : ι → Color,
      (∏ i : ι, (⅟2 : R) * (c i).sign) •
        LinearMap.compl₂
          (LinearMap.comp (LinearMap.mul R R)
            ((LinearMap.proj c).comp (circleEquivColorFun R ι).toLinearMap))
          ((LinearMap.proj c).comp (circleEquivColorFun R ι).toLinearMap)
  have hrhs_apply : ∀ a b : CircleTensor R ι,
      rhs a b = ∑ c : ι → Color,
        (∏ i : ι, (⅟2 : R) * (c i).sign) *
          circleEquivColorFun R ι a c * circleEquivColorFun R ι b c := fun a b => by
    simp only [rhs, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.compl₂_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, AlgEquiv.toLinearMap_apply,
      LinearMap.mul_apply', smul_eq_mul, mul_assoc]
  rw [← hrhs_apply]
  -- Express the pairing as bilinear maps `lhs` and `rhs` applied to `x` and `y`.
  change lhs x y = rhs x y
  refine LinearMap.congr_fun (LinearMap.congr_fun ?_ x) y
  apply (circleBasis R ι).ext
  intro l
  apply (circleBasis R ι).ext
  intro k
  rw [hrhs_apply]
  -- Unfold `lhs` back to `circleDuality R ι`.
  change circleDuality R ι (circleBasis R ι l) (circleBasis R ι k) = _
  rw [circleDuality_apply_circleBasis, Module.Basis.repr_self, Finsupp.single_apply]
  simp only [circleBasis_apply, circleEquivColorFun_tprod]
  have hprod :
      ∑ c : ι → Color,
        (∏ i : ι, (⅟2 : R) * (c i).sign) *
          (∏ i : ι, equivColorFun R (labelBasis R (l i)) (c i)) *
          (∏ i : ι, equivColorFun R (labelBasis R (k i)) (c i)) =
      ∏ i : ι, ∑ κ : Color,
        ((⅟2 : R) * κ.sign) *
          equivColorFun R (labelBasis R (l i)) κ *
          equivColorFun R (labelBasis R (k i)) κ := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Finset.prod_mul_distrib]
  rw [hprod]
  have hfac : ∀ i : ι,
      ∑ κ : Color,
        ((⅟2 : R) * κ.sign) *
          equivColorFun R (labelBasis R (l i)) κ *
          equivColorFun R (labelBasis R (k i)) κ =
      if l i = !k i then 1 else 0 := fun i => by
    have huniv : (Finset.univ : Finset Color) = {.red, .green} := rfl
    rw [huniv, Finset.sum_pair (by decide)]
    cases l i <;> cases k i <;>
      simp only [labelBasis_false, labelBasis_true, equivColorFun_apply, one_fst, one_snd,
        leeX_fst, leeX_snd, Color.sign_red, Color.sign_green, mul_zero, mul_one, add_zero,
        zero_add, mul_neg, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
    · ring
    · have h : (⅟2 : R) + ⅟2 = ⅟2 * 2 := by ring
      simp [h]
    · have h : (⅟2 : R) + ⅟2 = ⅟2 * 2 := by ring
      simp [h]
    · ring
  simp_rw [hfac]
  by_cases hlk : l = fun i => !k i
  · rw [ite_eq_left hlk]
    exact (Finset.prod_eq_one fun i _ => ite_eq_left (congrFun hlk i)).symm
  · rw [ite_eq_right hlk]
    have hex : ∃ i, l i ≠ !k i := by
      by_contra hall
      exact hlk (funext fun i => Classical.byContradiction fun hne => hall ⟨i, hne⟩)
    rcases hex with ⟨i, hi⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [ite_eq_right hi])).symm

private theorem lf_prod_lambda_mul_inv {ι : Type*} [Fintype ι] (c : ι → Color) :
    (∏ i : ι, (c i).lambda (R := R)) * (∏ i : ι, (⅟2 : R) * (c i).sign) = 1 := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [← Color.lambdaUnit_val, ← Color.lambdaUnit_inv_val]
  exact Units.mul_inv _

omit [Invertible (2 : R)] in
private theorem lf_singlePair_prod_lambda {σ τ : Type*} [Fintype σ] [Fintype τ]
    {f : σ → τ} (hf : Function.Surjective f)
    {a b : σ} (hab : a ≠ b) (hfab : f a = f b)
    (hinj : ∀ x y : σ, f x = f y → x = y ∨ (x = a ∨ x = b) ∧ (y = a ∨ y = b))
    {c : σ → Color} {c₀ : τ → Color} (hcab : c a = c b) (hc₀ : c₀ ∘ f = c) :
    (∏ i : σ, (c i).lambda (R := R)) =
      (c a).lambda * ∏ j : τ, (c₀ j).lambda := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to (g := f) (fun _ _ => Finset.mem_univ _)]
  have hca_eq : c₀ (f a) = c a := congrFun hc₀ a
  rw [← Finset.mul_prod_erase Finset.univ
      (fun j => ∏ i ∈ Finset.univ.filter (fun i => f i = j), (c i).lambda (R := R))
      (Finset.mem_univ (f a)),
    ← Finset.mul_prod_erase Finset.univ
      (fun j => (c₀ j).lambda (R := R)) (Finset.mem_univ (f a))]
  rw [lf_singlePair_fiber_ab hfab hinj, Finset.prod_pair hab, ← hcab, ← hca_eq, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun j hj => ?_
  have hne : j ≠ f a := (Finset.mem_erase.mp hj).left
  rcases hf j with ⟨i, rfl⟩
  have hia : i ≠ a := fun h => hne (congrArg f h)
  have hib : i ≠ b := fun h => hne ((congrArg f h).trans hfab.symm)
  rw [lf_singlePair_fiber_other hinj hia hib, Finset.prod_singleton, ← congrFun hc₀ i]
  rfl

/-- Under `circleEquivColorFun`, splitting a single circle along a surjective map `f : σ → τ`
collapsing `{a, b}` (`a ≠ b`) acts by `0` when `c a ≠ c b` and by `(c a).lambda` (`2` for red,
`-2` for green) when `c a = c b`. -/
theorem circleEquivColorFun_fiberwiseSplit_of_single_pair {σ τ : Type*} [Fintype σ] [Fintype τ]
    [DecidableEq τ] {f : σ → τ} (hf : Function.Surjective f)
    {a b : σ} (hab : a ≠ b) (hfab : f a = f b)
    (hinj : ∀ x y : σ, f x = f y → x = y ∨ (x = a ∨ x = b) ∧ (y = a ∨ y = b))
    (x : CircleTensor R τ) (c : σ → Color) :
    circleEquivColorFun R σ (fiberwiseSplit f x) c =
      if c a = c b then
        (c a).lambda * circleEquivColorFun R τ x (c ∘ Function.surjInv hf)
      else 0 := by
  classical
  let e_c : CircleTensor R σ :=
    (circleEquivColorFun R σ).symm (fun c' => if c' = c then 1 else 0)
  have he_c : ∀ c' : σ → Color,
      circleEquivColorFun R σ e_c c' = if c' = c then 1 else 0 := fun c' =>
    congrFun ((circleEquivColorFun R σ).apply_symm_apply _) c'
  have hpair := circleDuality_fiberwiseSplit f x e_c
  rw [circleDuality_eq_sum_colorFun, circleDuality_eq_sum_colorFun] at hpair
  have hlhs :
      ∑ c' : σ → Color,
        (∏ i : σ, (⅟2 : R) * (c' i).sign) *
          circleEquivColorFun R σ (fiberwiseSplit f x) c' *
          circleEquivColorFun R σ e_c c' =
      (∏ i : σ, (⅟2 : R) * (c i).sign) *
        circleEquivColorFun R σ (fiberwiseSplit f x) c := by
    rw [Finset.sum_eq_single c]
    · rw [he_c c, ite_eq_left rfl, mul_one]
    · intro c' _ hc'; rw [he_c c', ite_eq_right hc', mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrhs_term : ∀ c' : τ → Color,
      circleEquivColorFun R τ (fiberwiseMul f e_c) c' = if c' ∘ f = c then 1 else 0 := by
    intro c'
    rw [circleEquivColorFun_fiberwiseMul, he_c]
  simp_rw [hrhs_term] at hpair
  rw [hlhs] at hpair
  have hsolve : circleEquivColorFun R σ (fiberwiseSplit f x) c =
      (∏ i : σ, (c i).lambda) *
        ∑ c' : τ → Color,
          (∏ j : τ, (⅟2 : R) * (c' j).sign) *
            circleEquivColorFun R τ x c' * (if c' ∘ f = c then 1 else 0) := by
    calc circleEquivColorFun R σ (fiberwiseSplit f x) c
        = 1 * circleEquivColorFun R σ (fiberwiseSplit f x) c := (one_mul _).symm
      _ = (∏ i : σ, (c i).lambda) *
            ((∏ i : σ, (⅟2 : R) * (c i).sign) *
              circleEquivColorFun R σ (fiberwiseSplit f x) c) := by
            rw [← lf_prod_lambda_mul_inv (R := R) c, mul_assoc]
      _ = _ := by rw [hpair]
  rw [hsolve]
  by_cases hcab : c a = c b
  · rw [ite_eq_left hcab]
    let c₀ : τ → Color := c ∘ Function.surjInv hf
    have hc₀ : c₀ ∘ f = c := by
      funext i
      -- Unfold composition `c₀ (f i)`.
      change c (Function.surjInv hf (f i)) = c i
      have hfi : f (Function.surjInv hf (f i)) = f i := Function.surjInv_eq hf (f i)
      rcases hinj _ _ hfi with h | ⟨h1 | h1, h2 | h2⟩
      · rw [h]
      · rw [h1, h2]
      · rw [h1, h2, hcab]
      · rw [h1, h2, hcab]
      · rw [h1, h2]
    rw [Finset.sum_eq_single c₀]
    · rw [ite_eq_left hc₀, mul_one,
        lf_singlePair_prod_lambda (R := R) hf hab hfab hinj hcab hc₀,
        ← mul_assoc, mul_assoc (c a).lambda, lf_prod_lambda_mul_inv (R := R) c₀, mul_one]
    · intro c' _ hc'
      have hneq : c' ∘ f ≠ c := fun h => hc' (by
        funext j
        rcases hf j with ⟨i, rfl⟩
        exact (congrFun h i).trans (congrFun hc₀ i).symm)
      rw [ite_eq_right hneq, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hcab]
    have hzero : ∀ c' : τ → Color, c' ∘ f ≠ c := fun c' h => by
      have ha : c' (f a) = c a := congrFun h a
      have hb : c' (f b) = c b := congrFun h b
      rw [hfab] at ha
      exact hcab (ha.symm.trans hb)
    simp [hzero]

end Diagonalization

end LeeAlgebra

end Papers.arxiv_math_0606542
