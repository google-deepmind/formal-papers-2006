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

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.CategoryTheory.Preadditive.Mat
public import Mathlib.Data.Int.Interval
public import Papers.arxiv_math_0606542.LeePlanarAlgebra

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma

/-!
# Planar Tensor Products of Complexes Over Any `LeePlanarAlgebra`

This module builds the homological algebra layer for any multilinear planar functor
`PlanarMultifunctor C₂ Cₖ n`, and instantiates it for any `P : LeePlanarAlgebra R` both at the
Karoubi level (`Mat_ (Karoubi (P.Cat _))`) and at the base level (`Mat_ (P.Cat _)`):

1. **Planar tensor product of bounded complexes (`PlanarMultifunctor.tensorComplex`,
   `LeePlanarAlgebra.planarTensorComplex`, `LeePlanarAlgebra.planarTensorBaseComplex`)**:
   given `n` cochain complexes `K i` supported in `[lo i, hi i]`, forms the total complex
   `D(K_0, ..., K_{n-1})` with standard Koszul signs.
2. **Planar homotopy invariance (`PlanarMultifunctor.tensorHomotopyEquiv`,
   `LeePlanarAlgebra.planarTensorHomotopyEquiv`)**:
   any family of homotopy equivalences `e i : HomotopyEquiv (K i) (L i)` between bounded complexes
   induces a `HomotopyEquiv` between their planar tensor products.
-/

public section

namespace Papers.arxiv_math_0606542

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits HomologicalComplex

section PlanarComplex

/-! ### Bounded Support, Koszul Signs, and Abstract Multilinear Planar Functors -/

/-- A cochain complex in `Mat_ C` is supported in the closed integer interval `[lo, hi]` if all
objects outside `[lo, hi]` have empty index type. -/
abbrev SupportedIn {C : Type*} [Category C] [Preadditive C] (lo hi : ℤ)
    (K : CochainComplex (Mat_ C) ℤ) : Prop :=
  ∀ d : ℤ, d ∉ Finset.Icc lo hi → IsEmpty (K.X d).ι

/-- Sign factor `(-1)^z` as an integer. -/
def signPow (z : ℤ) : ℤ :=
  if z % 2 = 0 then 1 else -1

theorem signPow_def (z : ℤ) : signPow z = if z % 2 = 0 then 1 else -1 := by rfl

private theorem signPow_zero : signPow 0 = 1 := rfl
private theorem signPow_one : signPow 1 = -1 := rfl
private theorem signPow_neg_one : signPow (-1) = -1 := rfl

private theorem signPow_add (a b : ℤ) : signPow (a + b) = signPow a * signPow b := by
  dsimp only [signPow]
  split_ifs <;> omega

private theorem signPow_mul_self (a : ℤ) : signPow a * signPow a = 1 := by
  dsimp only [signPow]
  split_ifs <;> decide

/-- Koszul sign `(-1)^(δ * ∑_{i < j} deg i)` for a degree-`δ` operator acting in slot `j`. -/
def koszulSign {n : ℕ} (deg : Fin n → ℤ) (j : Fin n) (δ : ℤ) : ℤ :=
  signPow (δ * ∑ i ∈ Finset.univ.filter (· < j), deg i)

theorem koszulSign_def {n : ℕ} (deg : Fin n → ℤ) (j : Fin n) (δ : ℤ) :
    koszulSign deg j δ = signPow (δ * ∑ i ∈ Finset.univ.filter (· < j), deg i) := by rfl

private theorem koszulSign_zero {n : ℕ} (deg : Fin n → ℤ) (j : Fin n) :
    koszulSign deg j 0 = 1 := by
  simp [koszulSign, signPow_zero]

private theorem koszulSign_add {n : ℕ} (deg : Fin n → ℤ) (j : Fin n) (δ₁ δ₂ : ℤ) :
    koszulSign deg j (δ₁ + δ₂) = koszulSign deg j δ₁ * koszulSign deg j δ₂ := by
  unfold koszulSign
  rw [add_mul, signPow_add]

/-- Finite type of bounded degree tuples summing to `d`. -/
abbrev DegTuple {n : ℕ} (lo hi : Fin n → ℤ) (d : ℤ) : Type :=
  { deg : ∀ i : Fin n, Finset.Icc (lo i) (hi i) // (∑ i : Fin n, (deg i : ℤ)) = d }

/-- An `n`-ary additive-multilinear functor `(Fin n → C₂) → Cₖ` between preadditive categories,
abstracting the planar wiring operation at both the base (`P.Cat _`) and Karoubi
(`Karoubi (P.Cat _)`) levels. -/
structure PlanarMultifunctor (C₂ : Type*) (Cₖ : Type*)
    [Category C₂] [Preadditive C₂] [Category Cₖ] [Preadditive Cₖ] (n : ℕ) where
  /-- Action on `n`-tuples of objects. -/
  obj : (Fin n → C₂) → Cₖ
  /-- Action on `n`-tuples of morphisms. -/
  map : ∀ {X Y : Fin n → C₂}, (∀ i : Fin n, X i ⟶ Y i) → (obj X ⟶ obj Y)
  /-- Preservation of identities. -/
  map_id : ∀ (X : Fin n → C₂), map (fun i => 𝟙 (X i)) = 𝟙 (obj X)
  /-- Preservation of composition. -/
  map_comp : ∀ {X Y Z : Fin n → C₂} (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i),
    map (fun i => f i ≫ g i) = map f ≫ map g
  /-- Vanishing when any slot morphism is zero. -/
  map_zero : ∀ {X Y : Fin n → C₂} (j : Fin n) (f : ∀ i, X i ⟶ Y i), f j = 0 → map f = 0
  /-- Additivity in each slot. -/
  map_add_update : ∀ {X Y : Fin n → C₂} (j : Fin n) (f : ∀ i, X i ⟶ Y i) (g₁ g₂ : X j ⟶ Y j),
    map (Function.update f j (g₁ + g₂)) =
      map (Function.update f j g₁) + map (Function.update f j g₂)
  /-- `ℤ`-linearity in each slot. -/
  map_zsmul_update : ∀ {X Y : Fin n → C₂} (j : Fin n) (f : ∀ i, X i ⟶ Y i) (m : ℤ) (g : X j ⟶ Y j),
    map (Function.update f j (m • g)) = m • map (Function.update f j g)
  /-- Multilinearity over finite sums in all `n` slots simultaneously. -/
  map_pi_sum : ∀ {X Y : Fin n → C₂} {α : Fin n → Type} [∀ i, Fintype (α i)]
    (g : ∀ i : Fin n, α i → (X i ⟶ Y i)),
    map (fun i => ∑ x : α i, g i x) = ∑ c : (∀ i : Fin n, α i), map (fun i => g i (c i))

namespace PlanarMultifunctor

variable {C₂ : Type*} {Cₖ : Type*} [Category C₂] [Preadditive C₂] [Category Cₖ] [Preadditive Cₖ]
variable {n : ℕ} (F : PlanarMultifunctor C₂ Cₖ n)

/-- Degree-`d` object of the planar tensor product of `n` complexes `K i`. -/
abbrev tensorObj (lo hi : Fin n → ℤ)
    (K : Fin n → CochainComplex (Mat_ C₂) ℤ) (d : ℤ) : Mat_ Cₖ where
  ι := Σ (deg : DegTuple lo hi d), ∀ i : Fin n, ((K i).X (deg.val i : ℤ)).ι
  X p := F.obj (fun i => ((K i).X (p.fst.val i : ℤ)).X (p.snd i))

/-- Cast a `Mat_` morphism entry across equal degrees `p₁ = p₂` and `q₁ = q₂`. -/
@[expose] noncomputable def matHomCast {C : Type*} [Category C] [Preadditive C]
    {X Y : ℤ → Mat_ C} {p₁ p₂ q₁ q₂ : ℤ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (φ : X p₁ ⟶ Y q₁) (a : (X p₂).ι) (b : (Y q₂).ι) :
    (X p₂).X a ⟶ (Y q₂).X b := by
  subst hp; subst hq
  exact φ a b

private theorem matHomCast_comp_eq_matHomCast {C : Type*} [Category C] [Preadditive C]
    {X Y Z : ℤ → Mat_ C} {p q q' r r'' r' : ℤ}
    {hq : q = q'} {hr : r = r'} {hr' : r'' = r'}
    (φ : X p ⟶ Y q) (ψ : Y q' ⟶ Z r) (χ : X p ⟶ Z r'')
    (h : (φ ≫ eqToHom (congrArg Y hq)) ≫ ψ ≫ eqToHom (congrArg Z (hr.trans hr'.symm)) = χ)
    (a : (X p).ι) (c : (Z r').ι) :
    (∑ b : (Y q').ι,
      matHomCast (X := X) (Y := Y) rfl hq φ a b ≫
      matHomCast (X := Y) (Y := Z) rfl hr ψ b c) =
    matHomCast (X := X) (Y := Z) rfl hr' χ a c := by
  subst hq; subst hr; subst hr'
  simp only [eqToHom_refl, Category.comp_id] at h
  subst h
  rfl

private theorem matHomCast_comp_eq_comp {C : Type*} [Category C] [Preadditive C]
    {X Y₁ Y₂ Z : ℤ → Mat_ C} {p q₁ q₁' r₁ q₂ q₂' r₂ r' : ℤ}
    {hq₁ : q₁ = q₁'} {hr₁ : r₁ = r'} {hq₂ : q₂ = q₂'} {hr₂ : r₂ = r'}
    (φ₁ : X p ⟶ Y₁ q₁) (ψ₁ : Y₁ q₁' ⟶ Z r₁)
    (φ₂ : X p ⟶ Y₂ q₂) (ψ₂ : Y₂ q₂' ⟶ Z r₂)
    (h : (φ₁ ≫ eqToHom (congrArg Y₁ hq₁)) ≫ ψ₁ ≫ eqToHom (congrArg Z hr₁) =
      (φ₂ ≫ eqToHom (congrArg Y₂ hq₂)) ≫ ψ₂ ≫ eqToHom (congrArg Z hr₂))
    (a : (X p).ι) (c : (Z r').ι) :
    (∑ b : (Y₁ q₁').ι,
      matHomCast (X := X) (Y := Y₁) rfl hq₁ φ₁ a b ≫
      matHomCast (X := Y₁) (Y := Z) rfl hr₁ ψ₁ b c) =
    (∑ b : (Y₂ q₂').ι,
      matHomCast (X := X) (Y := Y₂) rfl hq₂ φ₂ a b ≫
      matHomCast (X := Y₂) (Y := Z) rfl hr₂ ψ₂ b c) := by
  subst hq₁; subst hr₁; subst hq₂; subst hr₂
  simp only [eqToHom_refl, Category.comp_id] at h
  exact congrFun (congrFun h a) c

private theorem matHomCast_eq {C : Type*} [Category C] [Preadditive C]
    {X Y : ℤ → Mat_ C} {p q₁ q₂ : ℤ} {hq : q₁ = q₂}
    {φ ψ : X p ⟶ Y q₁} (h : φ = ψ) (a : (X p).ι) (b : (Y q₂).ι) :
    matHomCast (X := X) (Y := Y) rfl hq φ a b =
    matHomCast (X := X) (Y := Y) rfl hq ψ a b := by
  subst h; rfl

private theorem matHomCast_eqToHom_comp {C : Type*} [Category C] [Preadditive C]
    {X Y : ℤ → Mat_ C} {p q₁ q₂ q₃ : ℤ} {h12 : q₁ = q₂} {h23 : q₂ = q₃}
    (φ : X p ⟶ Y q₁) (a : (X p).ι) (b : (Y q₃).ι) :
    matHomCast (X := X) (Y := Y) rfl h23 (φ ≫ eqToHom (congrArg Y h12)) a b =
      matHomCast (X := X) (Y := Y) rfl (h12.trans h23) φ a b := by
  subst h12; subst h23
  rw [eqToHom_refl, Category.comp_id]

private theorem matHomCast_zero {C : Type*} [Category C] [Preadditive C]
    {X Y : ℤ → Mat_ C} {p q₁ q₂ : ℤ} {hq : q₁ = q₂} (a : (X p).ι) (b : (Y q₂).ι) :
    matHomCast (X := X) (Y := Y) rfl hq (0 : X p ⟶ Y q₁) a b = 0 := by
  subst hq; rfl

private theorem matHomCast_add {C : Type*} [Category C] [Preadditive C]
    {X Y : ℤ → Mat_ C} {p q₁ q₂ : ℤ} (hq : q₁ = q₂)
    (φ ψ : X p ⟶ Y q₁) (a : (X p).ι) (b : (Y q₂).ι) :
    matHomCast (X := X) (Y := Y) rfl hq (φ + ψ) a b =
      matHomCast (X := X) (Y := Y) rfl hq φ a b +
      matHomCast (X := X) (Y := Y) rfl hq ψ a b := by
  subst hq; rfl

private theorem eqToHom_comp_shift {C : Type*} [Category C]
    {X Y : ℤ → C} {A : C} {a b δ : ℤ} (h : a = b)
    (f : A ⟶ X a) (g : ∀ z : ℤ, X z ⟶ Y (z + δ)) :
    (f ≫ eqToHom (congrArg X h)) ≫ g b =
      (f ≫ g a) ≫ eqToHom (congrArg Y (congrArg (· + δ) h)) := by
  subst h; simp

private theorem eqToHom_comp_deg {C : Type*} [Category C]
    {X Y : ℤ → C} {A : C} {a b : ℤ} (h : a = b)
    (f : A ⟶ X a) (g : ∀ z : ℤ, X z ⟶ Y z) :
    (f ≫ eqToHom (congrArg X h)) ≫ g b =
      (f ≫ g a) ≫ eqToHom (congrArg Y h) := by
  subst h; simp

/-- Single-slot degree-`δ` operator on `tensorObj`: applies `φ` in slot `j` (shifting degree in
slot `j` by `δ`), applies the degree-preserving morphisms `bg i` in all slots `i ≠ j`, and
multiplies by the Koszul sign `(-1)^(δ * ∑_{i < j} deg₁ i)`. -/
noncomputable def slotOp (lo hi : Fin n → ℤ)
    {K L : Fin n → CochainComplex (Mat_ C₂) ℤ}
    (bg : ∀ i : Fin n, ∀ m : ℤ, (K i).X m ⟶ (L i).X m)
    (j : Fin n) (δ : ℤ)
    (φ : ∀ m : ℤ, (K j).X m ⟶ (L j).X (m + δ))
    (d₁ d₂ : ℤ) :
    F.tensorObj lo hi K d₁ ⟶ F.tensorObj lo hi L d₂ :=
  fun ⟨deg₁, a₁⟩ ⟨deg₂, a₂⟩ =>
    if hdeg : (∀ i : Fin n, i ≠ j → deg₁.val i = deg₂.val i) ∧
              (deg₂.val j : ℤ) = (deg₁.val j : ℤ) + δ then
      koszulSign (fun i => (deg₁.val i : ℤ)) j δ •
        F.map (fun i =>
          if hij : i = j then
            by
              subst hij
              exact matHomCast (X := (K i).X) (Y := (L i).X) rfl hdeg.right.symm
                (φ (deg₁.val i : ℤ)) (a₁ i) (a₂ i)
          else
            matHomCast (X := (K i).X) (Y := (L i).X) rfl
              (congrArg Subtype.val (hdeg.left i hij)) (bg i (deg₁.val i : ℤ)) (a₁ i) (a₂ i))
    else 0

/-- Matrix-entry evaluation of `slotOp`. -/
theorem slotOp_apply (lo hi : Fin n → ℤ)
    {K L : Fin n → CochainComplex (Mat_ C₂) ℤ}
    (bg : ∀ i : Fin n, ∀ m : ℤ, (K i).X m ⟶ (L i).X m)
    (j : Fin n) (δ : ℤ)
    (φ : ∀ m : ℤ, (K j).X m ⟶ (L j).X (m + δ))
    (d₁ d₂ : ℤ) (deg₁ : DegTuple lo hi d₁) (a₁ : ∀ i, ((K i).X (deg₁.val i : ℤ)).ι)
    (deg₂ : DegTuple lo hi d₂) (a₂ : ∀ i, ((L i).X (deg₂.val i : ℤ)).ι) :
    F.slotOp lo hi bg j δ φ d₁ d₂ ⟨deg₁, a₁⟩ ⟨deg₂, a₂⟩ =
      if hdeg : (∀ i : Fin n, i ≠ j → deg₁.val i = deg₂.val i) ∧
                (deg₂.val j : ℤ) = (deg₁.val j : ℤ) + δ then
        koszulSign (fun i => (deg₁.val i : ℤ)) j δ •
          F.map (fun i =>
            if hij : i = j then
              by
                subst hij
                exact matHomCast (X := (K i).X) (Y := (L i).X) rfl hdeg.right.symm
                  (φ (deg₁.val i : ℤ)) (a₁ i) (a₂ i)
            else
              matHomCast (X := (K i).X) (Y := (L i).X) rfl
                (congrArg Subtype.val (hdeg.left i hij)) (bg i (deg₁.val i : ℤ)) (a₁ i) (a₂ i))
      else 0 := by rfl

/-- Degree-preserving tensor map `tensorObj K d ⟶ tensorObj L d` induced by a family of
degreewise morphisms `f i m : (K i).X m ⟶ (L i).X m`. -/
noncomputable def tensorMapAt (lo hi : Fin n → ℤ)
    {K L : Fin n → CochainComplex (Mat_ C₂) ℤ}
    (f : ∀ i : Fin n, ∀ m : ℤ, (K i).X m ⟶ (L i).X m) (d : ℤ) :
    F.tensorObj lo hi K d ⟶ F.tensorObj lo hi L d :=
  fun ⟨deg₁, a₁⟩ ⟨deg₂, a₂⟩ =>
    if hdeg : deg₁ = deg₂ then
      by
        subst hdeg
        exact F.map (fun i => f i (deg₁.val i : ℤ) (a₁ i) (a₂ i))
    else 0

private theorem slotOp_congr_delta (lo hi : Fin n → ℤ)
    {K L : Fin n → CochainComplex (Mat_ C₂) ℤ}
    {bg₁ bg₂ : ∀ i : Fin n, ∀ m : ℤ, (K i).X m ⟶ (L i).X m}
    (hbg : ∀ i m, bg₁ i m = bg₂ i m) (j : Fin n) {δ₁ δ₂ : ℤ} (hδ : δ₁ = δ₂)
    {φ₁ : ∀ m : ℤ, (K j).X m ⟶ (L j).X (m + δ₁)}
    {φ₂ : ∀ m : ℤ, (K j).X m ⟶ (L j).X (m + δ₂)}
    (hφ : ∀ m, φ₁ m ≫ eqToHom (congrArg (L j).X (congrArg (m + ·) hδ)) = φ₂ m)
    (d₁ d₂ : ℤ) :
    F.slotOp lo hi bg₁ j δ₁ φ₁ d₁ d₂ = F.slotOp lo hi bg₂ j δ₂ φ₂ d₁ d₂ := by
  subst hδ
  have hb : bg₁ = bg₂ := funext fun i => funext fun m => hbg i m
  have hf : φ₁ = φ₂ := funext fun m => by simpa using hφ m
  subst hb; subst hf; rfl

private theorem slotOp_eq_zero_of_ne_deg (lo hi : Fin n → ℤ)
    {K L : Fin n → CochainComplex (Mat_ C₂) ℤ}
    (bg : ∀ i : Fin n, ∀ m : ℤ, (K i).X m ⟶ (L i).X m)
    (j : Fin n) (δ : ℤ)
    (φ : ∀ m : ℤ, (K j).X m ⟶ (L j).X (m + δ))
    {d₁ d₂ : ℤ} (hne : d₂ ≠ d₁ + δ) :
    F.slotOp lo hi bg j δ φ d₁ d₂ = 0 := by
  classical
  funext ⟨deg₁, a₁⟩ ⟨deg₂, a₂⟩
  -- unfold slotOp and pointwise zero morphism in Mat_
  change (if hdeg : (∀ i : Fin n, i ≠ j → deg₁.val i = deg₂.val i) ∧
      (deg₂.val j : ℤ) = (deg₁.val j : ℤ) + δ then _ else 0) = 0
  rw [dite_eq_right]
  rintro ⟨hother, hj⟩
  apply hne
  rw [← deg₂.property, ← deg₁.property,
    ← Finset.add_sum_erase Finset.univ (fun i => (deg₂.val i : ℤ)) (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ (fun i => (deg₁.val i : ℤ)) (Finset.mem_univ j)]
  have hrest : ∑ i ∈ Finset.univ.erase j, (deg₂.val i : ℤ) =
      ∑ i ∈ Finset.univ.erase j, (deg₁.val i : ℤ) :=
    Finset.sum_congr rfl fun i hi =>
      congrArg Subtype.val (hother i (Finset.ne_of_mem_erase hi)).symm
  rw [hj, hrest]
  ring

private theorem slotOp_zero_delta (lo hi : Fin n → ℤ)
    {K L : Fin n → CochainComplex (Mat_ C₂) ℤ}
    (bg : ∀ i : Fin n, ∀ m : ℤ, (K i).X m ⟶ (L i).X m)
    (j : Fin n) (φ : ∀ m : ℤ, (K j).X m ⟶ (L j).X (m + 0)) (d : ℤ) :
    F.slotOp lo hi bg j 0 φ d d =
      F.tensorMapAt lo hi
        (Function.update bg j (fun m => φ m ≫ eqToHom (congrArg (L j).X (add_zero m)))) d := by
  classical
  funext ⟨deg₁, a₁⟩ ⟨deg₂, a₂⟩
  dsimp only [slotOp, tensorMapAt]
  by_cases hdeg : deg₁ = deg₂
  · subst hdeg
    have hcond : (∀ i : Fin n, i ≠ j → deg₁.val i = deg₁.val i) ∧
        (deg₁.val j : ℤ) = (deg₁.val j : ℤ) + 0 := ⟨fun _ _ => rfl, (add_zero _).symm⟩
    rw [dite_eq_left hcond, dite_eq_left rfl, koszulSign_zero, one_zsmul]
    congr 1
    funext i
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceDIte, Function.update_self]
      have h0 := matHomCast_eqToHom_comp (X := (K i).X) (Y := (L i).X)
        (h12 := add_zero (deg₁.val i : ℤ)) (h23 := rfl) (φ (deg₁.val i : ℤ)) (a₁ i) (a₂ i)
      exact h0.symm
    · simp only [dite_eq_right hij, Function.update_of_ne hij]
      rfl
  · have hnot : ¬ ((∀ i : Fin n, i ≠ j → deg₁.val i = deg₂.val i) ∧
        (deg₂.val j : ℤ) = (deg₁.val j : ℤ) + 0) := by
      rintro ⟨hother, hj⟩
      apply hdeg
      apply Subtype.ext
      funext i
      by_cases hij : i = j
      · subst hij; exact Subtype.ext (by omega)
      · exact hother i hij
    rw [dite_eq_right hnot, dite_eq_right hdeg]

private theorem slotOp_zero_of_φ_zero (lo hi : Fin n → ℤ)
    {K L : Fin n → CochainComplex (Mat_ C₂) ℤ}
    (bg : ∀ i : Fin n, ∀ m : ℤ, (K i).X m ⟶ (L i).X m)
    (j : Fin n) (δ : ℤ)
    (φ : ∀ m : ℤ, (K j).X m ⟶ (L j).X (m + δ))
    (hφ : ∀ m, φ m = 0) (d₁ d₂ : ℤ) :
    F.slotOp lo hi bg j δ φ d₁ d₂ = 0 := by
  classical
  funext ⟨deg₁, a₁⟩ ⟨deg₂, a₂⟩
  -- unfold slotOp and pointwise zero morphism in Mat_
  change (if hdeg : (∀ i : Fin n, i ≠ j → deg₁.val i = deg₂.val i) ∧
      (deg₂.val j : ℤ) = (deg₁.val j : ℤ) + δ then _ else 0) = 0
  split_ifs with hdeg
  · rw [F.map_zero j _ (by
      simp only [↓reduceDIte]
      rw [matHomCast_eq (hφ _), matHomCast_zero]), zsmul_zero]
  · rfl

private theorem slotOp_add (lo hi : Fin n → ℤ)
    {K L : Fin n → CochainComplex (Mat_ C₂) ℤ}
    (bg : ∀ i : Fin n, ∀ m : ℤ, (K i).X m ⟶ (L i).X m)
    (j : Fin n) (δ : ℤ)
    (φ₁ φ₂ : ∀ m : ℤ, (K j).X m ⟶ (L j).X (m + δ)) (d₁ d₂ : ℤ) :
    F.slotOp lo hi bg j δ (fun m => φ₁ m + φ₂ m) d₁ d₂ =
      F.slotOp lo hi bg j δ φ₁ d₁ d₂ + F.slotOp lo hi bg j δ φ₂ d₁ d₂ := by
  classical
  funext ⟨deg₁, a₁⟩ ⟨deg₂, a₂⟩
  -- unfold Mat_ morphism addition pointwise
  change F.slotOp lo hi bg j δ (fun m => φ₁ m + φ₂ m) d₁ d₂ ⟨deg₁, a₁⟩ ⟨deg₂, a₂⟩ =
    F.slotOp lo hi bg j δ φ₁ d₁ d₂ ⟨deg₁, a₁⟩ ⟨deg₂, a₂⟩ +
    F.slotOp lo hi bg j δ φ₂ d₁ d₂ ⟨deg₁, a₁⟩ ⟨deg₂, a₂⟩
  dsimp only [slotOp]
  split_ifs with hdeg
  · rw [← zsmul_add]
    congr 1
    let base : ∀ i : Fin n,
        ((K i).X (deg₁.val i : ℤ)).X (a₁ i) ⟶ ((L i).X (deg₂.val i : ℤ)).X (a₂ i) :=
      fun i =>
        if hij : i = j then
          by subst hij; exact matHomCast rfl hdeg.right.symm (φ₁ (deg₁.val i : ℤ)) (a₁ i) (a₂ i)
        else
          matHomCast rfl (congrArg Subtype.val (hdeg.left i hij))
            (bg i (deg₁.val i : ℤ)) (a₁ i) (a₂ i)
    have hEq :
        F.map (Function.update base j
          (matHomCast (X := (K j).X) (Y := (L j).X) rfl hdeg.right.symm
            (φ₁ (deg₁.val j : ℤ)) (a₁ j) (a₂ j) +
           matHomCast (X := (K j).X) (Y := (L j).X) rfl hdeg.right.symm
            (φ₂ (deg₁.val j : ℤ)) (a₁ j) (a₂ j))) =
        F.map (Function.update base j
          (matHomCast (X := (K j).X) (Y := (L j).X) rfl hdeg.right.symm
            (φ₁ (deg₁.val j : ℤ)) (a₁ j) (a₂ j))) +
        F.map (Function.update base j
          (matHomCast (X := (K j).X) (Y := (L j).X) rfl hdeg.right.symm
            (φ₂ (deg₁.val j : ℤ)) (a₁ j) (a₂ j))) :=
      F.map_add_update j base _ _
    convert hEq using 2
    · funext i
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceDIte, Function.update_self]
        exact matHomCast_add hdeg.right.symm _ _ _ _
      · simp [base, hij]
    · congr 1
      funext i
      by_cases hij : i = j
      · subst hij; simp [base]
      · simp [base, hij]
    · congr 1
      funext i
      by_cases hij : i = j
      · subst hij; simp [base]
      · simp [base, hij]
  · simp

private def pc_shiftDegTuple {lo hi : Fin n → ℤ} {d₁ d₂ : ℤ}
    (deg₁ : DegTuple lo hi d₁) (j : Fin n) (δ : ℤ) (hd₂ : d₂ = d₁ + δ)
    (hin : (deg₁.val j : ℤ) + δ ∈ Finset.Icc (lo j) (hi j)) : DegTuple lo hi d₂ :=
  let degVal : ∀ i : Fin n, Finset.Icc (lo i) (hi i) := fun i =>
    if hij : i = j then ⟨(deg₁.val j : ℤ) + δ, by subst hij; exact hin⟩ else deg₁.val i
  ⟨degVal, by
    rw [← Finset.add_sum_erase Finset.univ (fun i => (degVal i : ℤ)) (Finset.mem_univ j)]
    have h1 : (degVal j : ℤ) = (deg₁.val j : ℤ) + δ := by simp [degVal]
    have h2 : ∑ i ∈ Finset.univ.erase j, (degVal i : ℤ) =
        ∑ i ∈ Finset.univ.erase j, (deg₁.val i : ℤ) :=
      Finset.sum_congr rfl fun i hi => by simp [degVal, Finset.ne_of_mem_erase hi]
    rw [h1, h2, add_right_comm,
      Finset.add_sum_erase Finset.univ (fun i => (deg₁.val i : ℤ)) (Finset.mem_univ j),
      deg₁.property, hd₂]⟩

private theorem pc_shiftDegTuple_spec {lo hi : Fin n → ℤ} {d₁ d₂ : ℤ}
    (deg₁ : DegTuple lo hi d₁) (j : Fin n) (δ : ℤ) (hd₂ : d₂ = d₁ + δ)
    (hin : (deg₁.val j : ℤ) + δ ∈ Finset.Icc (lo j) (hi j)) :
    (∀ i : Fin n, i ≠ j → deg₁.val i = (pc_shiftDegTuple deg₁ j δ hd₂ hin).val i) ∧
    ((pc_shiftDegTuple deg₁ j δ hd₂ hin).val j : ℤ) = (deg₁.val j : ℤ) + δ :=
  ⟨fun i hij => by simp [pc_shiftDegTuple, hij], by simp [pc_shiftDegTuple]⟩

private theorem pc_shiftDegTuple_unique {lo hi : Fin n → ℤ} {d₁ d₂ : ℤ}
    (deg₁ : DegTuple lo hi d₁) (j : Fin n) (δ : ℤ) (hd₂ : d₂ = d₁ + δ)
    (hin : (deg₁.val j : ℤ) + δ ∈ Finset.Icc (lo j) (hi j))
    {deg₂' : DegTuple lo hi d₂} (hne : deg₂' ≠ pc_shiftDegTuple deg₁ j δ hd₂ hin) :
    ¬ ((∀ i : Fin n, i ≠ j → deg₁.val i = deg₂'.val i) ∧
        (deg₂'.val j : ℤ) = (deg₁.val j : ℤ) + δ) := by
  rintro ⟨ho, hj⟩
  apply hne
  apply Subtype.ext
  funext i
  by_cases hij : i = j
  · subst hij; exact Subtype.ext (by simp [pc_shiftDegTuple, hj])
  · exact (ho i hij).symm.trans (by simp [pc_shiftDegTuple, hij])

private noncomputable def pc_slotEntry {lo hi : Fin n → ℤ}
    {K L : Fin n → CochainComplex (Mat_ C₂) ℤ}
    (bg : ∀ i : Fin n, ∀ m : ℤ, (K i).X m ⟶ (L i).X m)
    (j : Fin n) (δ : ℤ) (φ : ∀ m : ℤ, (K j).X m ⟶ (L j).X (m + δ))
    {d₁ d₂ : ℤ} {deg₁ : DegTuple lo hi d₁} {deg₂ : DegTuple lo hi d₂}
    (hdeg : (∀ i : Fin n, i ≠ j → deg₁.val i = deg₂.val i) ∧
      (deg₂.val j : ℤ) = (deg₁.val j : ℤ) + δ)
    (i : Fin n) (x : ((K i).X (deg₁.val i : ℤ)).ι) (y : ((L i).X (deg₂.val i : ℤ)).ι) :
    ((K i).X (deg₁.val i : ℤ)).X x ⟶ ((L i).X (deg₂.val i : ℤ)).X y :=
  if hij : i = j then
    by
      subst hij
      exact matHomCast (X := (K i).X) (Y := (L i).X) rfl hdeg.right.symm
        (φ (deg₁.val i : ℤ)) x y
  else
    matHomCast (X := (K i).X) (Y := (L i).X) rfl
      (congrArg Subtype.val (hdeg.left i hij)) (bg i (deg₁.val i : ℤ)) x y

private theorem pc_slotOp_comp_same_sum_eq (lo hi : Fin n → ℤ)
    {K L M : Fin n → CochainComplex (Mat_ C₂) ℤ} (j : Fin n)
    (bg₁ : ∀ i : Fin n, ∀ m : ℤ, (K i).X m ⟶ (L i).X m)
    (bg₂ : ∀ i : Fin n, ∀ m : ℤ, (L i).X m ⟶ (M i).X m)
    (δ₁ δ₂ : ℤ)
    (φ₁ : ∀ m : ℤ, (K j).X m ⟶ (L j).X (m + δ₁))
    (φ₂ : ∀ m : ℤ, (L j).X m ⟶ (M j).X (m + δ₂))
    {d₁ d₂ d₃ : ℤ} (deg₁ : DegTuple lo hi d₁) (a₁ : ∀ i, ((K i).X (deg₁.val i : ℤ)).ι)
    (deg₂ : DegTuple lo hi d₂) (deg₃ : DegTuple lo hi d₃)
    (a₃ : ∀ i, ((M i).X (deg₃.val i : ℤ)).ι)
    (h12 : (∀ i : Fin n, i ≠ j → deg₁.val i = deg₂.val i) ∧
      (deg₂.val j : ℤ) = (deg₁.val j : ℤ) + δ₁)
    (h23 : (∀ i : Fin n, i ≠ j → deg₂.val i = deg₃.val i) ∧
      (deg₃.val j : ℤ) = (deg₂.val j : ℤ) + δ₂)
    (h13 : (∀ i : Fin n, i ≠ j → deg₁.val i = deg₃.val i) ∧
      (deg₃.val j : ℤ) = (deg₁.val j : ℤ) + (δ₁ + δ₂)) :
    (∑ x : ∀ i : Fin n, ((L i).X (deg₂.val i : ℤ)).ι,
      F.map (fun i => pc_slotEntry bg₁ j δ₁ φ₁ h12 i (a₁ i) (x i)) ≫
      F.map (fun i => pc_slotEntry bg₂ j δ₂ φ₂ h23 i (x i) (a₃ i))) =
    F.map (fun i => pc_slotEntry (fun i m => bg₁ i m ≫ bg₂ i m) j (δ₁ + δ₂)
      (fun m => φ₁ m ≫ φ₂ (m + δ₁) ≫ eqToHom (congrArg (M j).X (add_assoc m δ₁ δ₂)))
      h13 i (a₁ i) (a₃ i)) := by
  simp_rw [← F.map_comp]
  rw [← F.map_pi_sum (fun i z =>
    pc_slotEntry bg₁ j δ₁ φ₁ h12 i (a₁ i) z ≫ pc_slotEntry bg₂ j δ₂ φ₂ h23 i z (a₃ i))]
  congr 1; funext i
  dsimp only [pc_slotEntry]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceDIte]
    refine matHomCast_comp_eq_matHomCast (X := (K i).X) (Y := (L i).X) (Z := (M i).X)
      _ _ _ ?_ (a₁ i) (a₃ i)
    rw [← Category.assoc, eqToHom_comp_shift h12.right.symm (φ₁ _) φ₂]
    simp only [Category.assoc, eqToHom_trans]
  · simp only [dite_eq_right hij]
    refine matHomCast_comp_eq_matHomCast (X := (K i).X) (Y := (L i).X) (Z := (M i).X)
      _ _ _ ?_ (a₁ i) (a₃ i)
    rw [← Category.assoc,
      eqToHom_comp_deg (congrArg Subtype.val (h12.left i hij)) (bg₁ i _) (bg₂ i)]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- Composition of two `slotOp`s acting in the SAME slot `j`. -/
private theorem slotOp_comp_same (lo hi : Fin n → ℤ)
    {K L M : Fin n → CochainComplex (Mat_ C₂) ℤ}
    (j : Fin n) (hL : SupportedIn (lo j) (hi j) (L j))
    (bg₁ : ∀ i : Fin n, ∀ m : ℤ, (K i).X m ⟶ (L i).X m)
    (bg₂ : ∀ i : Fin n, ∀ m : ℤ, (L i).X m ⟶ (M i).X m)
    (δ₁ δ₂ : ℤ)
    (φ₁ : ∀ m : ℤ, (K j).X m ⟶ (L j).X (m + δ₁))
    (φ₂ : ∀ m : ℤ, (L j).X m ⟶ (M j).X (m + δ₂))
    (d₁ d₂ d₃ : ℤ) (hd₂ : d₂ = d₁ + δ₁) :
    F.slotOp lo hi bg₁ j δ₁ φ₁ d₁ d₂ ≫ F.slotOp lo hi bg₂ j δ₂ φ₂ d₂ d₃ =
      F.slotOp lo hi (fun i m => bg₁ i m ≫ bg₂ i m) j (δ₁ + δ₂)
        (fun m => φ₁ m ≫ φ₂ (m + δ₁) ≫ eqToHom (congrArg (M j).X (add_assoc m δ₁ δ₂)))
        d₁ d₃ := by
  classical
  funext ⟨deg₁, a₁⟩ ⟨deg₃, a₃⟩
  simp only [Mat_.comp_apply]
  -- unfold tensorObj index type as Sigma over DegTuple
  change ∑ p : Σ deg₂ : DegTuple lo hi d₂, ∀ i : Fin n, ((L i).X (deg₂.val i : ℤ)).ι,
      F.slotOp lo hi bg₁ j δ₁ φ₁ d₁ d₂ ⟨deg₁, a₁⟩ p ≫
      F.slotOp lo hi bg₂ j δ₂ φ₂ d₂ d₃ p ⟨deg₃, a₃⟩ = _
  rw [Fintype.sum_sigma]
  dsimp only [slotOp]
  by_cases h13 : (∀ i : Fin n, i ≠ j → deg₁.val i = deg₃.val i) ∧
      (deg₃.val j : ℤ) = (deg₁.val j : ℤ) + (δ₁ + δ₂)
  · rw [dite_eq_left h13]
    by_cases hmid_in : (deg₁.val j : ℤ) + δ₁ ∈ Finset.Icc (lo j) (hi j)
    · let deg₂ := pc_shiftDegTuple deg₁ j δ₁ hd₂ hmid_in
      rw [Finset.sum_eq_single deg₂]
      · have h12 : (∀ i : Fin n, i ≠ j → deg₁.val i = deg₂.val i) ∧
            (deg₂.val j : ℤ) = (deg₁.val j : ℤ) + δ₁ :=
          pc_shiftDegTuple_spec deg₁ j δ₁ hd₂ hmid_in
        have h23 : (∀ i : Fin n, i ≠ j → deg₂.val i = deg₃.val i) ∧
            (deg₃.val j : ℤ) = (deg₂.val j : ℤ) + δ₂ :=
          ⟨fun i hij => by rw [← h12.left i hij]; exact h13.left i hij,
           by rw [h12.right, h13.right]; ring⟩
        have hks : koszulSign (fun i => (deg₂.val i : ℤ)) j δ₂ =
            koszulSign (fun i => (deg₁.val i : ℤ)) j δ₂ := by
          unfold koszulSign; congr 2
          exact Finset.sum_congr rfl fun i hi =>
            congrArg Subtype.val (h12.left i (ne_of_lt (Finset.mem_filter.mp hi).right)).symm
        simp only [dite_eq_left h12, dite_eq_left h23, hks,
          Preadditive.zsmul_comp, Preadditive.comp_zsmul, ← mul_zsmul, ← Finset.smul_sum]
        rw [mul_comm (koszulSign (fun i => (deg₁.val i : ℤ)) j δ₂), ← koszulSign_add]
        congr 1
        exact F.pc_slotOp_comp_same_sum_eq lo hi j bg₁ bg₂ δ₁ δ₂ φ₁ φ₂ deg₁ a₁ deg₂ deg₃ a₃
          h12 h23 h13
      · intro deg₂' _ hne
        refine Finset.sum_eq_zero fun a₂ _ => ?_
        rw [dite_eq_right (pc_shiftDegTuple_unique deg₁ j δ₁ hd₂ hmid_in hne), zero_comp]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hlhs0 : ∀ deg₂ : DegTuple lo hi d₂,
          ¬ ((∀ i : Fin n, i ≠ j → deg₁.val i = deg₂.val i) ∧
            (deg₂.val j : ℤ) = (deg₁.val j : ℤ) + δ₁) := fun deg₂ ⟨_, hj⟩ =>
        hmid_in (hj ▸ (deg₂.val j).property)
      refine Eq.trans (b := 0) ?_ (Eq.symm ?_)
      · refine Finset.sum_eq_zero fun deg₂ _ => Finset.sum_eq_zero fun a₂ _ => ?_
        rw [dite_eq_right (hlhs0 deg₂), zero_comp]
      rw [F.map_zero j _ (by
        simp only [↓reduceDIte]
        have hemp : IsEmpty ((L j).X ((deg₁.val j : ℤ) + δ₁)).ι := hL _ hmid_in
        have hcomp0 : φ₁ (deg₁.val j : ℤ) ≫ φ₂ ((deg₁.val j : ℤ) + δ₁) ≫
            eqToHom (congrArg (M j).X (add_assoc (deg₁.val j : ℤ) δ₁ δ₂)) = 0 := by
          funext x y; simp only [Mat_.comp_apply]
          exact Finset.sum_eq_zero fun z _ => hemp.elim z
        rw [matHomCast_eq hcomp0, matHomCast_zero]), zsmul_zero]
  · rw [dite_eq_right h13]
    refine Finset.sum_eq_zero fun deg₂ _ => Finset.sum_eq_zero fun a₂ _ => ?_
    by_cases h12 : (∀ i : Fin n, i ≠ j → deg₁.val i = deg₂.val i) ∧
        (deg₂.val j : ℤ) = (deg₁.val j : ℤ) + δ₁
    · have h23 : ¬ ((∀ i : Fin n, i ≠ j → deg₂.val i = deg₃.val i) ∧
          (deg₃.val j : ℤ) = (deg₂.val j : ℤ) + δ₂) := by
        rintro ⟨ho, hj⟩
        exact h13 ⟨fun i hij => (h12.left i hij).trans (ho i hij), by rw [hj, h12.right]; ring⟩
      rw [dite_eq_right h23, comp_zero]
    · rw [dite_eq_right h12, zero_comp]

private theorem pc_koszulSign_comm {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) {δ₁ δ₂ : ℤ}
    {d₁ d₂ d₂' : Fin n → ℤ}
    (h12 : (∀ i, i ≠ j₁ → d₁ i = d₂ i) ∧ d₂ j₁ = d₁ j₁ + δ₁)
    (h12' : (∀ i, i ≠ j₂ → d₁ i = d₂' i) ∧ d₂' j₂ = d₁ j₂ + δ₂) :
    koszulSign d₁ j₁ δ₁ * koszulSign d₂ j₂ δ₂ =
      signPow (δ₁ * δ₂) * (koszulSign d₁ j₂ δ₂ * koszulSign d₂' j₁ δ₁) := by
  unfold koszulSign
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs₂ : ∑ i ∈ Finset.univ.filter (· < j₂), d₂ i =
        (∑ i ∈ Finset.univ.filter (· < j₂), d₁ i) + δ₁ := by
      have hmem : j₁ ∈ Finset.univ.filter (· < j₂) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
      have hrest : ∑ i ∈ (Finset.univ.filter (· < j₂)).erase j₁, d₂ i =
          ∑ i ∈ (Finset.univ.filter (· < j₂)).erase j₁, d₁ i :=
        Finset.sum_congr rfl fun i hi => (h12.left i (Finset.ne_of_mem_erase hi)).symm
      rw [h12.right, hrest]; ring
    have hs₁ : ∑ i ∈ Finset.univ.filter (· < j₁), d₂' i =
        ∑ i ∈ Finset.univ.filter (· < j₁), d₁ i :=
      Finset.sum_congr rfl fun i hi =>
        (h12'.left i (ne_of_lt (lt_trans (Finset.mem_filter.mp hi).right hlt))).symm
    rw [hs₂, hs₁, mul_add, signPow_add, mul_comm δ₂ δ₁]; ring
  · have hs₂ : ∑ i ∈ Finset.univ.filter (· < j₂), d₂ i =
        ∑ i ∈ Finset.univ.filter (· < j₂), d₁ i :=
      Finset.sum_congr rfl fun i hi =>
        (h12.left i (ne_of_lt (lt_trans (Finset.mem_filter.mp hi).right hgt))).symm
    have hs₁ : ∑ i ∈ Finset.univ.filter (· < j₁), d₂' i =
        (∑ i ∈ Finset.univ.filter (· < j₁), d₁ i) + δ₂ := by
      have hmem : j₂ ∈ Finset.univ.filter (· < j₁) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
      rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
      have hrest : ∑ i ∈ (Finset.univ.filter (· < j₁)).erase j₂, d₂' i =
          ∑ i ∈ (Finset.univ.filter (· < j₁)).erase j₂, d₁ i :=
        Finset.sum_congr rfl fun i hi => (h12'.left i (Finset.ne_of_mem_erase hi)).symm
      rw [h12'.right, hrest]; ring
    rw [hs₂, hs₁, mul_add, signPow_add]
    have hsq : signPow (δ₁ * δ₂) * signPow (δ₁ * δ₂) = 1 := signPow_mul_self _
    calc signPow (δ₁ * ∑ i ∈ Finset.univ.filter (· < j₁), d₁ i) *
          signPow (δ₂ * ∑ i ∈ Finset.univ.filter (· < j₂), d₁ i)
        = (signPow (δ₁ * δ₂) * signPow (δ₁ * δ₂)) *
            (signPow (δ₁ * ∑ i ∈ Finset.univ.filter (· < j₁), d₁ i) *
              signPow (δ₂ * ∑ i ∈ Finset.univ.filter (· < j₂), d₁ i)) := by rw [hsq, one_mul]
      _ = _ := by ring

private theorem pc_slotOp_comp_ne_sum_eq (lo hi : Fin n → ℤ)
    {K L₁ L₂ N : Fin n → CochainComplex (Mat_ C₂) ℤ}
    {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂)
    (bg₁ : ∀ i : Fin n, ∀ m : ℤ, (K i).X m ⟶ (L₁ i).X m)
    (bg₂ : ∀ i : Fin n, ∀ m : ℤ, (L₁ i).X m ⟶ (N i).X m)
    (bg₂' : ∀ i : Fin n, ∀ m : ℤ, (K i).X m ⟶ (L₂ i).X m)
    (bg₁' : ∀ i : Fin n, ∀ m : ℤ, (L₂ i).X m ⟶ (N i).X m)
    (δ₁ δ₂ : ℤ)
    (φ₁ : ∀ m : ℤ, (K j₁).X m ⟶ (L₁ j₁).X (m + δ₁))
    (φ₂ : ∀ m : ℤ, (L₁ j₂).X m ⟶ (N j₂).X (m + δ₂))
    (φ₂' : ∀ m : ℤ, (K j₂).X m ⟶ (L₂ j₂).X (m + δ₂))
    (φ₁' : ∀ m : ℤ, (L₂ j₁).X m ⟶ (N j₁).X (m + δ₁))
    (hbg : ∀ i : Fin n, i ≠ j₁ → i ≠ j₂ → ∀ m : ℤ, bg₁ i m ≫ bg₂ i m = bg₂' i m ≫ bg₁' i m)
    (hcomm₁ : ∀ m : ℤ, φ₁ m ≫ bg₂ j₁ (m + δ₁) = bg₂' j₁ m ≫ φ₁' m)
    (hcomm₂ : ∀ m : ℤ, bg₁ j₂ m ≫ φ₂ m = φ₂' m ≫ bg₁' j₂ (m + δ₂))
    {d₁ d₂ d₂' d₃ : ℤ} (deg₁ : DegTuple lo hi d₁) (a₁ : ∀ i, ((K i).X (deg₁.val i : ℤ)).ι)
    (deg₂ : DegTuple lo hi d₂) (deg₂' : DegTuple lo hi d₂')
    (deg₃ : DegTuple lo hi d₃) (a₃ : ∀ i, ((N i).X (deg₃.val i : ℤ)).ι)
    (h12 : (∀ i : Fin n, i ≠ j₁ → deg₁.val i = deg₂.val i) ∧
      (deg₂.val j₁ : ℤ) = (deg₁.val j₁ : ℤ) + δ₁)
    (h23 : (∀ i : Fin n, i ≠ j₂ → deg₂.val i = deg₃.val i) ∧
      (deg₃.val j₂ : ℤ) = (deg₂.val j₂ : ℤ) + δ₂)
    (h12' : (∀ i : Fin n, i ≠ j₂ → deg₁.val i = deg₂'.val i) ∧
      (deg₂'.val j₂ : ℤ) = (deg₁.val j₂ : ℤ) + δ₂)
    (h23' : (∀ i : Fin n, i ≠ j₁ → deg₂'.val i = deg₃.val i) ∧
      (deg₃.val j₁ : ℤ) = (deg₂'.val j₁ : ℤ) + δ₁) :
    (∑ x : ∀ i : Fin n, ((L₁ i).X (deg₂.val i : ℤ)).ι,
      F.map (fun i => pc_slotEntry bg₁ j₁ δ₁ φ₁ h12 i (a₁ i) (x i)) ≫
      F.map (fun i => pc_slotEntry bg₂ j₂ δ₂ φ₂ h23 i (x i) (a₃ i))) =
    (∑ x : ∀ i : Fin n, ((L₂ i).X (deg₂'.val i : ℤ)).ι,
      F.map (fun i => pc_slotEntry bg₂' j₂ δ₂ φ₂' h12' i (a₁ i) (x i)) ≫
      F.map (fun i => pc_slotEntry bg₁' j₁ δ₁ φ₁' h23' i (x i) (a₃ i))) := by
  simp_rw [← F.map_comp]
  rw [← F.map_pi_sum (fun i z =>
      pc_slotEntry bg₁ j₁ δ₁ φ₁ h12 i (a₁ i) z ≫ pc_slotEntry bg₂ j₂ δ₂ φ₂ h23 i z (a₃ i)),
    ← F.map_pi_sum (fun i z =>
      pc_slotEntry bg₂' j₂ δ₂ φ₂' h12' i (a₁ i) z ≫ pc_slotEntry bg₁' j₁ δ₁ φ₁' h23' i z (a₃ i))]
  congr 1; funext i
  dsimp only [pc_slotEntry]
  by_cases hi1 : i = j₁
  · subst hi1; simp only [↓reduceDIte, dite_eq_right hne]
    refine matHomCast_comp_eq_comp (X := (K i).X) (Y₁ := (L₁ i).X) (Y₂ := (L₂ i).X)
      (Z := (N i).X) _ _ _ _ ?_ (a₁ i) (a₃ i)
    rw [← Category.assoc, eqToHom_comp_deg h12.right.symm (φ₁ _) (bg₂ i),
      ← Category.assoc, eqToHom_comp_shift (congrArg Subtype.val (h12'.left i hne)) (bg₂' i _) φ₁']
    simp only [Category.assoc, eqToHom_trans]
    rw [← Category.assoc, ← Category.assoc, hcomm₁ (deg₁.val i : ℤ)]
  · by_cases hi2 : i = j₂
    · subst hi2; simp only [dite_eq_right hi1, ↓reduceDIte]
      refine matHomCast_comp_eq_comp (X := (K i).X) (Y₁ := (L₁ i).X) (Y₂ := (L₂ i).X)
        (Z := (N i).X) _ _ _ _ ?_ (a₁ i) (a₃ i)
      rw [← Category.assoc,
        eqToHom_comp_shift (congrArg Subtype.val (h12.left i hi1)) (bg₁ i _) φ₂,
        ← Category.assoc, eqToHom_comp_deg h12'.right.symm (φ₂' _) (bg₁' i)]
      simp only [Category.assoc, eqToHom_trans]
      rw [← Category.assoc, ← Category.assoc, hcomm₂ (deg₁.val i : ℤ)]
    · simp only [dite_eq_right hi1, dite_eq_right hi2]
      refine matHomCast_comp_eq_comp (X := (K i).X) (Y₁ := (L₁ i).X) (Y₂ := (L₂ i).X)
        (Z := (N i).X) _ _ _ _ ?_ (a₁ i) (a₃ i)
      rw [← Category.assoc,
        eqToHom_comp_deg (congrArg Subtype.val (h12.left i hi1)) (bg₁ i _) (bg₂ i),
        ← Category.assoc,
        eqToHom_comp_deg (congrArg Subtype.val (h12'.left i hi2)) (bg₂' i _) (bg₁' i)]
      simp only [Category.assoc, eqToHom_trans]
      rw [← Category.assoc, ← Category.assoc, hbg i hi1 hi2 (deg₁.val i : ℤ)]

/-- Koszul commutation of two `slotOp`s acting in DISTINCT slots `j₁ ≠ j₂`. -/
private theorem slotOp_comp_ne (lo hi : Fin n → ℤ)
    {K L₁ L₂ N : Fin n → CochainComplex (Mat_ C₂) ℤ}
    {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂)
    (hL₁ : SupportedIn (lo j₁) (hi j₁) (L₁ j₁))
    (hL₂ : SupportedIn (lo j₂) (hi j₂) (L₂ j₂))
    (bg₁ : ∀ i : Fin n, ∀ m : ℤ, (K i).X m ⟶ (L₁ i).X m)
    (bg₂ : ∀ i : Fin n, ∀ m : ℤ, (L₁ i).X m ⟶ (N i).X m)
    (bg₂' : ∀ i : Fin n, ∀ m : ℤ, (K i).X m ⟶ (L₂ i).X m)
    (bg₁' : ∀ i : Fin n, ∀ m : ℤ, (L₂ i).X m ⟶ (N i).X m)
    (δ₁ δ₂ : ℤ)
    (φ₁ : ∀ m : ℤ, (K j₁).X m ⟶ (L₁ j₁).X (m + δ₁))
    (φ₂ : ∀ m : ℤ, (L₁ j₂).X m ⟶ (N j₂).X (m + δ₂))
    (φ₂' : ∀ m : ℤ, (K j₂).X m ⟶ (L₂ j₂).X (m + δ₂))
    (φ₁' : ∀ m : ℤ, (L₂ j₁).X m ⟶ (N j₁).X (m + δ₁))
    (hbg : ∀ i : Fin n, i ≠ j₁ → i ≠ j₂ → ∀ m : ℤ, bg₁ i m ≫ bg₂ i m = bg₂' i m ≫ bg₁' i m)
    (hcomm₁ : ∀ m : ℤ, φ₁ m ≫ bg₂ j₁ (m + δ₁) = bg₂' j₁ m ≫ φ₁' m)
    (hcomm₂ : ∀ m : ℤ, bg₁ j₂ m ≫ φ₂ m = φ₂' m ≫ bg₁' j₂ (m + δ₂))
    (d₁ d₂ d₂' d₃ : ℤ) (hd₂ : d₂ = d₁ + δ₁) (hd₂' : d₂' = d₁ + δ₂) :
    F.slotOp lo hi bg₁ j₁ δ₁ φ₁ d₁ d₂ ≫ F.slotOp lo hi bg₂ j₂ δ₂ φ₂ d₂ d₃ =
      signPow (δ₁ * δ₂) •
        (F.slotOp lo hi bg₂' j₂ δ₂ φ₂' d₁ d₂' ≫
          F.slotOp lo hi bg₁' j₁ δ₁ φ₁' d₂' d₃) := by
  classical
  funext ⟨deg₁, a₁⟩ ⟨deg₃, a₃⟩
  simp only [Mat_.comp_apply]
  -- unfold tensorObj index type as Sigma over DegTuple
  change (∑ p : Σ deg₂ : DegTuple lo hi d₂, ∀ i : Fin n, ((L₁ i).X (deg₂.val i : ℤ)).ι,
      F.slotOp lo hi bg₁ j₁ δ₁ φ₁ d₁ d₂ ⟨deg₁, a₁⟩ p ≫
      F.slotOp lo hi bg₂ j₂ δ₂ φ₂ d₂ d₃ p ⟨deg₃, a₃⟩) =
    signPow (δ₁ * δ₂) •
      ∑ p : Σ deg₂' : DegTuple lo hi d₂', ∀ i : Fin n, ((L₂ i).X (deg₂'.val i : ℤ)).ι,
        F.slotOp lo hi bg₂' j₂ δ₂ φ₂' d₁ d₂' ⟨deg₁, a₁⟩ p ≫
        F.slotOp lo hi bg₁' j₁ δ₁ φ₁' d₂' d₃ p ⟨deg₃, a₃⟩
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  dsimp only [slotOp]
  by_cases h13 : (∀ i : Fin n, i ≠ j₁ → i ≠ j₂ → deg₁.val i = deg₃.val i) ∧
      (deg₃.val j₁ : ℤ) = (deg₁.val j₁ : ℤ) + δ₁ ∧
      (deg₃.val j₂ : ℤ) = (deg₁.val j₂ : ℤ) + δ₂
  · have hj₁_in : (deg₁.val j₁ : ℤ) + δ₁ ∈ Finset.Icc (lo j₁) (hi j₁) :=
      h13.right.left ▸ (deg₃.val j₁).property
    have hj₂_in : (deg₁.val j₂ : ℤ) + δ₂ ∈ Finset.Icc (lo j₂) (hi j₂) :=
      h13.right.right ▸ (deg₃.val j₂).property
    let deg₂ := pc_shiftDegTuple deg₁ j₁ δ₁ hd₂ hj₁_in
    let deg₂' := pc_shiftDegTuple deg₁ j₂ δ₂ hd₂' hj₂_in
    rw [Finset.sum_eq_single deg₂, Finset.sum_eq_single deg₂']
    · have h12 : (∀ i : Fin n, i ≠ j₁ → deg₁.val i = deg₂.val i) ∧
          (deg₂.val j₁ : ℤ) = (deg₁.val j₁ : ℤ) + δ₁ :=
        pc_shiftDegTuple_spec deg₁ j₁ δ₁ hd₂ hj₁_in
      have h23 : (∀ i : Fin n, i ≠ j₂ → deg₂.val i = deg₃.val i) ∧
          (deg₃.val j₂ : ℤ) = (deg₂.val j₂ : ℤ) + δ₂ := by
        refine ⟨fun i hij => ?_, by rw [← h12.left j₂ hne.symm]; exact h13.right.right⟩
        by_cases hij1 : i = j₁
        · subst hij1; apply Subtype.ext; rw [h12.right, h13.right.left]
        · rw [← h12.left i hij1]; exact h13.left i hij1 hij
      have h12' : (∀ i : Fin n, i ≠ j₂ → deg₁.val i = deg₂'.val i) ∧
          (deg₂'.val j₂ : ℤ) = (deg₁.val j₂ : ℤ) + δ₂ :=
        pc_shiftDegTuple_spec deg₁ j₂ δ₂ hd₂' hj₂_in
      have h23' : (∀ i : Fin n, i ≠ j₁ → deg₂'.val i = deg₃.val i) ∧
          (deg₃.val j₁ : ℤ) = (deg₂'.val j₁ : ℤ) + δ₁ := by
        refine ⟨fun i hij => ?_, by rw [← h12'.left j₁ hne]; exact h13.right.left⟩
        by_cases hij2 : i = j₂
        · subst hij2; apply Subtype.ext; rw [h12'.right, h13.right.right]
        · rw [← h12'.left i hij2]; exact h13.left i hij hij2
      have hsign := pc_koszulSign_comm hne
        ⟨fun i hij => congrArg Subtype.val (h12.left i hij), h12.right⟩
        ⟨fun i hij => congrArg Subtype.val (h12'.left i hij), h12'.right⟩
      simp only [dite_eq_left h12, dite_eq_left h23, dite_eq_left h12', dite_eq_left h23',
        Preadditive.zsmul_comp, Preadditive.comp_zsmul, ← mul_zsmul, ← Finset.smul_sum]
      rw [mul_comm (koszulSign (fun i => (deg₂.val i : ℤ)) j₂ δ₂),
        mul_comm (koszulSign (fun i => (deg₂'.val i : ℤ)) j₁ δ₁), hsign]
      congr 1
      exact F.pc_slotOp_comp_ne_sum_eq lo hi hne bg₁ bg₂ bg₂' bg₁' δ₁ δ₂ φ₁ φ₂ φ₂' φ₁'
        hbg hcomm₁ hcomm₂ deg₁ a₁ deg₂ deg₂' deg₃ a₃ h12 h23 h12' h23'
    · intro deg₂'' _ hne'
      refine Finset.sum_eq_zero fun a₂ _ => ?_
      rw [dite_eq_right (pc_shiftDegTuple_unique deg₁ j₂ δ₂ hd₂' hj₂_in hne'), zero_comp]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro deg₂'' _ hne'
      refine Finset.sum_eq_zero fun a₂ _ => ?_
      rw [dite_eq_right (pc_shiftDegTuple_unique deg₁ j₁ δ₁ hd₂ hj₁_in hne'), zero_comp]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have _ := And.intro hL₁ hL₂
    refine Eq.trans (b := 0) ?_ (Eq.symm ?_)
    · refine Finset.sum_eq_zero fun deg₂ _ => Finset.sum_eq_zero fun a₂ _ => ?_
      by_cases h12 : (∀ i : Fin n, i ≠ j₁ → deg₁.val i = deg₂.val i) ∧
          (deg₂.val j₁ : ℤ) = (deg₁.val j₁ : ℤ) + δ₁
      · have h23 : ¬ ((∀ i : Fin n, i ≠ j₂ → deg₂.val i = deg₃.val i) ∧
            (deg₃.val j₂ : ℤ) = (deg₂.val j₂ : ℤ) + δ₂) := by
          rintro ⟨ho, hj⟩
          exact h13 ⟨fun i hi1 hi2 => (h12.left i hi1).trans (ho i hi2),
            by rw [← ho j₁ hne, h12.right], by rw [hj, ← h12.left j₂ hne.symm]⟩
        rw [dite_eq_right h23, comp_zero]
      · rw [dite_eq_right h12, zero_comp]
    rw [← zsmul_zero (signPow (δ₁ * δ₂))]
    congr 1
    refine Finset.sum_eq_zero fun deg₂' _ => Finset.sum_eq_zero fun a₂ _ => ?_
    by_cases h12' : (∀ i : Fin n, i ≠ j₂ → deg₁.val i = deg₂'.val i) ∧
        (deg₂'.val j₂ : ℤ) = (deg₁.val j₂ : ℤ) + δ₂
    · have h23' : ¬ ((∀ i : Fin n, i ≠ j₁ → deg₂'.val i = deg₃.val i) ∧
          (deg₃.val j₁ : ℤ) = (deg₂'.val j₁ : ℤ) + δ₁) := by
        rintro ⟨ho, hj⟩
        exact h13 ⟨fun i hi1 hi2 => (h12'.left i hi2).trans (ho i hi1),
          by rw [hj, ← h12'.left j₁ hne], by rw [← ho j₂ hne.symm, h12'.right]⟩
      rw [dite_eq_right h23', comp_zero]
    · rw [dite_eq_right h12', zero_comp]

/-! ### Planar Tensor Product of Cochain Complexes -/

/-- Planar tensor product of `n` bounded cochain complexes `K i` along a multilinear planar
functor `F`, with standard Koszul signs. -/
noncomputable def tensorComplex (lo hi : Fin n → ℤ)
    (K : Fin n → CochainComplex (Mat_ C₂) ℤ)
    (hK : ∀ i : Fin n, SupportedIn (lo i) (hi i) (K i)) :
    CochainComplex (Mat_ Cₖ) ℤ where
  X d := F.tensorObj lo hi K d
  d d₁ d₂ :=
    ∑ j : Fin n, F.slotOp lo hi (fun i m => 𝟙 ((K i).X m)) j 1
      (fun m => (K j).d m (m + 1)) d₁ d₂
  shape d₁ d₂ hne := by
    refine Finset.sum_eq_zero fun j _ => ?_
    exact F.slotOp_eq_zero_of_ne_deg lo hi _ j 1 _ (fun heq => hne heq.symm)
  d_comp_d' d₁ d₂ d₃ h12 h23 := by
    rw [Preadditive.sum_comp]
    simp_rw [Preadditive.comp_sum]
    let term : Fin n → Fin n → (F.tensorObj lo hi K d₁ ⟶ F.tensorObj lo hi K d₃) :=
      fun j₁ j₂ =>
        F.slotOp lo hi (fun i m => 𝟙 ((K i).X m)) j₁ 1 (fun m => (K j₁).d m (m + 1)) d₁ d₂ ≫
        F.slotOp lo hi (fun i m => 𝟙 ((K i).X m)) j₂ 1 (fun m => (K j₂).d m (m + 1)) d₂ d₃
    -- abbreviate summand with local binding term
    change ∑ j₁ : Fin n, ∑ j₂ : Fin n, term j₁ j₂ = 0
    have hdiag : ∀ j : Fin n, term j j = 0 := by
      intro j
      dsimp only [term]
      rw [F.slotOp_comp_same lo hi j (hK j) _ _ 1 1 _ _ d₁ d₂ d₃ h12.symm]
      apply F.slotOp_zero_of_φ_zero
      intro m
      rw [← Category.assoc, (K j).d_comp_d m (m + 1) (m + 1 + 1), zero_comp]
    have hanti : ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → term j₁ j₂ + term j₂ j₁ = 0 := by
      intro j₁ j₂ hne
      dsimp only [term]
      have hne_eq := F.slotOp_comp_ne lo hi hne (hK j₁) (hK j₂)
        (fun i m => 𝟙 ((K i).X m)) (fun i m => 𝟙 ((K i).X m))
        (fun i m => 𝟙 ((K i).X m)) (fun i m => 𝟙 ((K i).X m))
        1 1
        (fun m => (K j₁).d m (m + 1)) (fun m => (K j₂).d m (m + 1))
        (fun m => (K j₂).d m (m + 1)) (fun m => (K j₁).d m (m + 1))
        (fun _ _ _ _ => rfl) (fun _ => by simp) (fun _ => by simp)
        d₁ d₂ d₂ d₃ h12.symm h12.symm
      rw [hne_eq, show signPow (1 * 1) = -1 from rfl, neg_one_zsmul, neg_add_cancel]
    have hsplit : ∀ j₁ : Fin n,
        ∑ j₂ : Fin n, term j₁ j₂ =
          (∑ j₂ ∈ Finset.univ.filter (j₁ < ·), term j₁ j₂) +
          (∑ j₂ ∈ Finset.univ.filter (· < j₁), term j₁ j₂) := by
      intro j₁
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁), hdiag j₁, zero_add]
      rw [← Finset.sum_union]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j₂
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_filter, true_and]
        exact ne_iff_lt_or_gt.trans or_comm
      · rw [Finset.disjoint_filter]
        intro j₂ _ h1 h2; exact lt_asymm h1 h2
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    have hswap :
        (∑ j₁ : Fin n, ∑ j₂ ∈ Finset.univ.filter (· < j₁), term j₁ j₂) =
        ∑ j₁ : Fin n, ∑ j₂ ∈ Finset.univ.filter (j₁ < ·), term j₂ j₁ := by
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j₁ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j₂ hj₂ => ?_
    exact hanti j₁ j₂ (ne_of_lt (Finset.mem_filter.mp hj₂).right)

@[simp]
theorem tensorComplex_X (lo hi : Fin n → ℤ)
    (K : Fin n → CochainComplex (Mat_ C₂) ℤ)
    (hK : ∀ i : Fin n, SupportedIn (lo i) (hi i) (K i)) (d : ℤ) :
    (F.tensorComplex lo hi K hK).X d = F.tensorObj lo hi K d := by rfl

theorem tensorComplex_d_eq_zero (lo hi : Fin n → ℤ)
    (K : Fin n → CochainComplex (Mat_ C₂) ℤ)
    (hK : ∀ i : Fin n, SupportedIn (lo i) (hi i) (K i))
    (hd0 : ∀ (i : Fin n) (d₁ d₂ : ℤ), (K i).d d₁ d₂ = 0) (d₁ d₂ : ℤ) :
    (F.tensorComplex lo hi K hK).d d₁ d₂ = 0 := by
  dsimp only [tensorComplex]
  refine Finset.sum_eq_zero fun j _ => ?_
  exact F.slotOp_zero_of_φ_zero lo hi _ j 1 _ (fun m => hd0 j m (m + 1)) d₁ d₂

/-- Functoriality of `tensorMapAt` on identities. -/
private theorem tensorMapAt_id (lo hi : Fin n → ℤ)
    (K : Fin n → CochainComplex (Mat_ C₂) ℤ) (d : ℤ) :
    F.tensorMapAt lo hi (fun i m => 𝟙 ((K i).X m)) d = 𝟙 (F.tensorObj lo hi K d) := by
  classical
  funext ⟨deg₁, a₁⟩ ⟨deg₂, a₂⟩
  dsimp only [tensorMapAt]
  by_cases hdeg : deg₁ = deg₂
  · subst hdeg
    rw [dite_eq_left rfl]
    by_cases ha : a₁ = a₂
    · subst ha
      -- align diagonal Mat_ identity entries with F.map_id
      change F.map (fun i => 𝟙 ((K i).X (deg₁.val i : ℤ)) (a₁ i) (a₁ i)) =
        𝟙 (F.tensorObj lo hi K d) ⟨deg₁, a₁⟩ ⟨deg₁, a₁⟩
      simp only [Mat_.id_apply_self]
      exact F.map_id _
    · have hne : (⟨deg₁, a₁⟩ : (F.tensorObj lo hi K d).ι) ≠ ⟨deg₁, a₂⟩ := by
        intro h; exact ha (eq_of_heq (Sigma.mk.inj h).right)
      rw [Mat_.id_apply_of_ne _ _ _ hne]
      obtain ⟨j, hj⟩ : ∃ j : Fin n, a₁ j ≠ a₂ j := by
        by_contra hall; push Not at hall; exact ha (funext hall)
      exact F.map_zero j _ (Mat_.id_apply_of_ne _ _ _ hj)
  · rw [dite_eq_right hdeg]
    have hne : (⟨deg₁, a₁⟩ : (F.tensorObj lo hi K d).ι) ≠ ⟨deg₂, a₂⟩ := by
      intro h; exact hdeg (congrArg Sigma.fst h)
    rw [Mat_.id_apply_of_ne _ _ _ hne]

/-- Functoriality of `tensorMapAt` on compositions. -/
private theorem tensorMapAt_comp (lo hi : Fin n → ℤ)
    {K L M : Fin n → CochainComplex (Mat_ C₂) ℤ}
    (f : ∀ i : Fin n, ∀ m : ℤ, (K i).X m ⟶ (L i).X m)
    (g : ∀ i : Fin n, ∀ m : ℤ, (L i).X m ⟶ (M i).X m) (d : ℤ) :
    F.tensorMapAt lo hi (fun i m => f i m ≫ g i m) d =
      F.tensorMapAt lo hi f d ≫ F.tensorMapAt lo hi g d := by
  classical
  funext ⟨deg₁, a₁⟩ ⟨deg₃, a₃⟩
  simp only [Mat_.comp_apply]
  -- unfold tensorObj index type as Sigma over DegTuple
  change F.tensorMapAt lo hi (fun i m => f i m ≫ g i m) d ⟨deg₁, a₁⟩ ⟨deg₃, a₃⟩ =
    ∑ p : Σ deg₂ : DegTuple lo hi d, ∀ i : Fin n, ((L i).X (deg₂.val i : ℤ)).ι,
      F.tensorMapAt lo hi f d ⟨deg₁, a₁⟩ p ≫
      F.tensorMapAt lo hi g d p ⟨deg₃, a₃⟩
  rw [Fintype.sum_sigma]
  dsimp only [tensorMapAt]
  by_cases h13 : deg₁ = deg₃
  · subst h13
    rw [dite_eq_left rfl, Finset.sum_eq_single deg₁]
    · simp only [↓reduceDIte, Mat_.comp_apply]
      rw [F.map_pi_sum]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      exact F.map_comp _ _
    · intro deg₂ _ hne
      refine Finset.sum_eq_zero fun a₂ _ => ?_
      rw [dite_eq_right hne.symm, zero_comp]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dite_eq_right h13]
    symm
    refine Finset.sum_eq_zero fun deg₂ _ => Finset.sum_eq_zero fun a₂ _ => ?_
    by_cases h12 : deg₁ = deg₂
    · subst h12; rw [dite_eq_right h13, comp_zero]
    · rw [dite_eq_right h12, zero_comp]

/-- Chain map induced on planar tensor products by a family of chain maps `f i : K i ⟶ L i`. -/
noncomputable def tensorMap (lo hi : Fin n → ℤ)
    {K L : Fin n → CochainComplex (Mat_ C₂) ℤ}
    (hK : ∀ i : Fin n, SupportedIn (lo i) (hi i) (K i))
    (hL : ∀ i : Fin n, SupportedIn (lo i) (hi i) (L i))
    (f : ∀ i : Fin n, K i ⟶ L i) :
    F.tensorComplex lo hi K hK ⟶ F.tensorComplex lo hi L hL where
  f d := F.tensorMapAt lo hi (fun i m => (f i).f m) d
  comm' d₁ d₂ h12 := by
    -- unfold tensorComplex differential as sum of slotOps
    change F.tensorMapAt lo hi (fun i m => (f i).f m) d₁ ≫
        (∑ j : Fin n, F.slotOp lo hi (fun i m => 𝟙 ((L i).X m)) j 1
          (fun m => (L j).d m (m + 1)) d₁ d₂) =
      (∑ j : Fin n, F.slotOp lo hi (fun i m => 𝟙 ((K i).X m)) j 1
          (fun m => (K j).d m (m + 1)) d₁ d₂) ≫
        F.tensorMapAt lo hi (fun i m => (f i).f m) d₂
    rw [Preadditive.comp_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmap : ∀ (d : ℤ),
        F.tensorMapAt lo hi (fun i m => (f i).f m) d =
          F.slotOp lo hi (fun i m => (f i).f m) j 0
            (fun m => (f j).f m ≫ eqToHom (congrArg (L j).X (add_zero m).symm)) d d := by
      intro d
      rw [F.slotOp_zero_delta]
      congr 1
      funext i
      by_cases hij : i = j
      · subst hij
        simp only [Function.update_self]
        funext m; simp
      · simp [hij]
    rw [hmap d₁, hmap d₂,
      F.slotOp_comp_same lo hi j (hL j) _ _ 0 1 _ _ d₁ d₁ d₂ (add_zero d₁).symm,
      F.slotOp_comp_same lo hi j (hK j) _ _ 1 0 _ _ d₁ d₂ d₂ h12.symm]
    have hlhs :
        F.slotOp lo hi (fun i m => (f i).f m ≫ 𝟙 ((L i).X m)) j (0 + 1)
          (fun m => ((f j).f m ≫ eqToHom (congrArg (L j).X (add_zero m).symm)) ≫
            (L j).d (m + 0) (m + 0 + 1) ≫ eqToHom (congrArg (L j).X (add_assoc m 0 1))) d₁ d₂ =
        F.slotOp lo hi (fun i m => (f i).f m) j 1
          (fun m => (f j).f m ≫ (L j).d m (m + 1)) d₁ d₂ := by
      refine F.slotOp_congr_delta lo hi
        (fun _ _ => Category.comp_id _) j (zero_add 1) ?_ d₁ d₂
      intro m
      rw [Category.assoc, Category.assoc, Category.assoc, eqToHom_trans]
      have hd_conj : ∀ {a a' b b' : ℤ} (ha : a = a') (hb : b = b'),
          eqToHom (congrArg (L j).X ha) ≫ (L j).d a' b' ≫ eqToHom (congrArg (L j).X hb.symm) =
            (L j).d a b := by
        intro a a' b b' ha hb; subst ha; subst hb; simp
      exact congrArg ((f j).f m ≫ ·) (hd_conj (add_zero m).symm (by omega))
    have hrhs :
        F.slotOp lo hi (fun i m => 𝟙 ((K i).X m) ≫ (f i).f m) j (1 + 0)
          (fun m => (K j).d m (m + 1) ≫
            ((f j).f (m + 1) ≫ eqToHom (congrArg (L j).X (add_zero (m + 1)).symm)) ≫
            eqToHom (congrArg (L j).X (add_assoc m 1 0))) d₁ d₂ =
        F.slotOp lo hi (fun i m => (f i).f m) j 1
          (fun m => (K j).d m (m + 1) ≫ (f j).f (m + 1)) d₁ d₂ := by
      refine F.slotOp_congr_delta lo hi
        (fun _ _ => Category.id_comp _) j (add_zero 1) ?_ d₁ d₂
      intro m
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [hlhs, hrhs]
    congr 1
    funext m
    exact (f j).comm m (m + 1)

theorem tensorMap_id (lo hi : Fin n → ℤ)
    (K : Fin n → CochainComplex (Mat_ C₂) ℤ)
    (hK : ∀ i : Fin n, SupportedIn (lo i) (hi i) (K i)) :
    F.tensorMap lo hi hK hK (fun i => 𝟙 (K i)) =
      𝟙 (F.tensorComplex lo hi K hK) := by
  apply HomologicalComplex.hom_ext
  intro d
  exact F.tensorMapAt_id lo hi K d

theorem tensorMap_comp (lo hi : Fin n → ℤ)
    {K L M : Fin n → CochainComplex (Mat_ C₂) ℤ}
    (hK : ∀ i : Fin n, SupportedIn (lo i) (hi i) (K i))
    (hL : ∀ i : Fin n, SupportedIn (lo i) (hi i) (L i))
    (hM : ∀ i : Fin n, SupportedIn (lo i) (hi i) (M i))
    (f : ∀ i : Fin n, K i ⟶ L i) (g : ∀ i : Fin n, L i ⟶ M i) :
    F.tensorMap lo hi hK hM (fun i => f i ≫ g i) =
      F.tensorMap lo hi hK hL f ≫ F.tensorMap lo hi hL hM g := by
  apply HomologicalComplex.hom_ext
  intro d
  exact F.tensorMapAt_comp lo hi (fun i m => (f i).f m) (fun i m => (g i).f m) d

/-! ### Planar Homotopy Invariance -/

/-- Lift a single-slot chain homotopy `h : Homotopy f₁ f₂` in slot `j₀` (with background chain
maps `bg i : K i ⟶ L i` in slots `i ≠ j₀`) to a chain homotopy on the planar tensor product. -/
noncomputable def tensorHomotopyStep (lo hi : Fin n → ℤ)
    {K L : Fin n → CochainComplex (Mat_ C₂) ℤ}
    (hK : ∀ i : Fin n, SupportedIn (lo i) (hi i) (K i))
    (hL : ∀ i : Fin n, SupportedIn (lo i) (hi i) (L i))
    (bg : ∀ i : Fin n, K i ⟶ L i) (j₀ : Fin n) {f₁ f₂ : K j₀ ⟶ L j₀}
    (h : Homotopy f₁ f₂) :
    Homotopy
      (F.tensorMap lo hi hK hL (Function.update bg j₀ f₁))
      (F.tensorMap lo hi hK hL (Function.update bg j₀ f₂)) where
  hom d₁ d₂ :=
    F.slotOp lo hi (fun i m => (bg i).f m) j₀ (-1)
      (fun m => h.hom m (m + -1)) d₁ d₂
  zero d₁ d₂ hrel := by
    exact F.slotOp_eq_zero_of_ne_deg lo hi _ j₀ (-1) _ (fun heq => hrel (by
      -- unfold ComplexShape.up.Rel
      change d₂ + 1 = d₁; omega))
  comm d := by
    let H : ∀ d₁ d₂,
        (F.tensorComplex lo hi K hK).X d₁ ⟶ (F.tensorComplex lo hi L hL).X d₂ :=
      fun d₁ d₂ => F.slotOp lo hi (fun i m => (bg i).f m) j₀ (-1)
        (fun m => h.hom m (m + -1)) d₁ d₂
    have hd1 : dNext d H = (F.tensorComplex lo hi K hK).d d (d + 1) ≫ H (d + 1) d :=
      dNext_eq H (show (ComplexShape.up ℤ).Rel d (d + 1) from rfl)
    have hd2 : prevD d H = H d (d - 1) ≫ (F.tensorComplex lo hi L hL).d (d - 1) d :=
      prevD_eq H (show (ComplexShape.up ℤ).Rel (d - 1) d from sub_add_cancel d 1)
    -- express homotopy equation via local binding H
    change _ = (dNext d H + prevD d H) + _
    rw [hd1, hd2]
    -- unfold tensorMap, tensorComplex.d, and H into slotOps
    change F.tensorMapAt lo hi (fun i m => (Function.update bg j₀ f₁ i).f m) d =
      (∑ j : Fin n, F.slotOp lo hi (fun i m => 𝟙 ((K i).X m)) j 1
          (fun m => (K j).d m (m + 1)) d (d + 1)) ≫
        F.slotOp lo hi (fun i m => (bg i).f m) j₀ (-1)
          (fun m => h.hom m (m + -1)) (d + 1) d +
      F.slotOp lo hi (fun i m => (bg i).f m) j₀ (-1)
          (fun m => h.hom m (m + -1)) d (d - 1) ≫
        (∑ j : Fin n, F.slotOp lo hi (fun i m => 𝟙 ((L i).X m)) j 1
          (fun m => (L j).d m (m + 1)) (d - 1) d) +
      F.tensorMapAt lo hi (fun i m => (Function.update bg j₀ f₂ i).f m) d
    rw [Preadditive.sum_comp, Preadditive.comp_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_eq_single j₀]
    · rw [F.slotOp_comp_same lo hi j₀ (hK j₀) _ _ 1 (-1) _ _ d (d + 1) d rfl,
        F.slotOp_comp_same lo hi j₀ (hL j₀) _ _ (-1) 1 _ _ d (d - 1) d (by omega)]
      have hterm1 :
          F.slotOp lo hi (fun i m => 𝟙 ((K i).X m) ≫ (bg i).f m) j₀ (1 + -1)
            (fun m => (K j₀).d m (m + 1) ≫ h.hom (m + 1) (m + 1 + -1) ≫
              eqToHom (congrArg (L j₀).X (add_assoc m 1 (-1)))) d d =
          F.slotOp lo hi (fun i m => (bg i).f m) j₀ 0
            (fun m => dNext m h.hom ≫ eqToHom (congrArg (L j₀).X (add_zero m).symm)) d d := by
        refine F.slotOp_congr_delta lo hi (fun _ _ => Category.id_comp _) j₀ (by omega) ?_ d d
        intro m
        rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel m (m + 1) from rfl)]
        rw [Category.assoc, Category.assoc, eqToHom_trans, Category.assoc]
        have hEq : ∀ {a b c : ℤ} (hab : a = b) (hbc : b = c),
            h.hom (m + 1) a ≫ eqToHom (congrArg (L j₀).X (hab.trans hbc)) =
              h.hom (m + 1) b ≫ eqToHom (congrArg (L j₀).X hbc) := by
          intro a b c hab hbc; subst hab; rfl
        exact congrArg ((K j₀).d m (m + 1) ≫ ·) (hEq (by omega) (add_zero m).symm)
      have hterm2 :
          F.slotOp lo hi (fun i m => (bg i).f m ≫ 𝟙 ((L i).X m)) j₀ (-1 + 1)
            (fun m => h.hom m (m + -1) ≫ (L j₀).d (m + -1) (m + -1 + 1) ≫
              eqToHom (congrArg (L j₀).X (add_assoc m (-1) 1))) d d =
          F.slotOp lo hi (fun i m => (bg i).f m) j₀ 0
            (fun m => prevD m h.hom ≫ eqToHom (congrArg (L j₀).X (add_zero m).symm)) d d := by
        refine F.slotOp_congr_delta lo hi (fun _ _ => Category.comp_id _) j₀ (by omega) ?_ d d
        intro m
        rw [prevD_eq _ (show (ComplexShape.up ℤ).Rel (m + -1) m by
          -- unfold ComplexShape.up.Rel
          change m + -1 + 1 = m; omega)]
        rw [Category.assoc, Category.assoc, eqToHom_trans, Category.assoc]
        have hEq : ∀ {a b c : ℤ} (hab : a = b) (hbc : b = c),
            (L j₀).d (m + -1) a ≫ eqToHom (congrArg (L j₀).X (hab.trans hbc)) =
              (L j₀).d (m + -1) b ≫ eqToHom (congrArg (L j₀).X hbc) := by
          intro a b c hab hbc; subst hab; rfl
        exact congrArg (h.hom m (m + -1) ≫ ·) (hEq (by omega) (add_zero m).symm)
      have hmap_eq : ∀ (f : K j₀ ⟶ L j₀),
          F.tensorMapAt lo hi (fun i m => (Function.update bg j₀ f i).f m) d =
            F.slotOp lo hi (fun i m => (bg i).f m) j₀ 0
              (fun m => f.f m ≫ eqToHom (congrArg (L j₀).X (add_zero m).symm)) d d := by
        intro f
        rw [F.slotOp_zero_delta]
        congr 1
        funext i
        by_cases hij : i = j₀
        · subst hij
          simp only [Function.update_self]
          funext m; simp
        · simp [hij]
      rw [hterm1, hterm2, hmap_eq f₁, hmap_eq f₂, ← F.slotOp_add, ← F.slotOp_add]
      congr 1
      funext m
      rw [← Preadditive.add_comp, ← Preadditive.add_comp, ← h.comm m]
    · intro j _ hne
      have hanti := F.slotOp_comp_ne lo hi hne (hK j) (hL j₀)
        (fun i m => 𝟙 ((K i).X m)) (fun i m => (bg i).f m)
        (fun i m => (bg i).f m) (fun i m => 𝟙 ((L i).X m))
        1 (-1)
        (fun m => (K j).d m (m + 1)) (fun m => h.hom m (m + -1))
        (fun m => h.hom m (m + -1)) (fun m => (L j).d m (m + 1))
        (fun _ _ _ _ => by simp)
        (fun m => ((bg j).comm m (m + 1)).symm)
        (fun _ => by simp)
        d (d + 1) (d - 1) d rfl (by omega)
      rw [hanti, show signPow (1 * -1) = -1 from rfl, neg_one_zsmul, neg_add_cancel]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- General homotopy of `tensorMap` when each slot `i` has a homotopy `h i : Homotopy (f i) (g i)`.
-/
noncomputable def tensorHomotopy (lo hi : Fin n → ℤ)
    {K L : Fin n → CochainComplex (Mat_ C₂) ℤ}
    (hK : ∀ i : Fin n, SupportedIn (lo i) (hi i) (K i))
    (hL : ∀ i : Fin n, SupportedIn (lo i) (hi i) (L i))
    {f g : ∀ i : Fin n, K i ⟶ L i}
    (h : ∀ i : Fin n, Homotopy (f i) (g i)) :
    Homotopy (F.tensorMap lo hi hK hL f) (F.tensorMap lo hi hK hL g) := by
  let mix (m : ℕ) (i : Fin n) : K i ⟶ L i := if i.val < m then g i else f i
  suffices hstep : ∀ m : ℕ, m ≤ n →
      Homotopy (F.tensorMap lo hi hK hL (mix 0))
        (F.tensorMap lo hi hK hL (mix m)) by
    have h0 : mix 0 = f := funext fun i => by simp [mix]
    have hn : mix n = g := funext fun i => by simp [mix, i.isLt]
    have hres := hstep n le_rfl
    rw [h0, hn] at hres
    exact hres
  intro m hm
  induction m with
  | zero => exact Homotopy.refl _
  | succ m ih =>
    let jm : Fin n := ⟨m, hm⟩
    have hm1 : mix m = Function.update (mix m) jm (f jm) := by
      funext i
      by_cases hij : i = jm
      · subst hij; simp [mix, jm]
      · simp [hij]
    have hm2 : mix (m + 1) = Function.update (mix m) jm (g jm) := by
      funext i
      by_cases hij : i = jm
      · subst hij; simp [mix, jm]
      · simp only [Function.update_of_ne hij, mix]
        have hlt : i.val < m + 1 ↔ i.val < m := by
          constructor
          · intro hlt'
            have hne : i.val ≠ m := fun heq => hij (Fin.ext heq)
            omega
          · exact Nat.lt_succ_of_lt
        simp [hlt]
    have hsingle : Homotopy (F.tensorMap lo hi hK hL (mix m))
        (F.tensorMap lo hi hK hL (mix (m + 1))) := by
      rw [hm1, hm2]
      exact F.tensorHomotopyStep lo hi hK hL (mix m) jm (h jm)
    exact (ih (Nat.le_of_succ_le hm)).trans hsingle

/-- **Planar Homotopy Invariance**: any family of homotopy equivalences
`e i : HomotopyEquiv (K i) (L i)` between bounded complexes induces a `HomotopyEquiv` between
their planar tensor products. -/
noncomputable def tensorHomotopyEquiv (lo hi : Fin n → ℤ)
    {K L : Fin n → CochainComplex (Mat_ C₂) ℤ}
    (hK : ∀ i : Fin n, SupportedIn (lo i) (hi i) (K i))
    (hL : ∀ i : Fin n, SupportedIn (lo i) (hi i) (L i))
    (e : ∀ i : Fin n, HomotopyEquiv (K i) (L i)) :
    HomotopyEquiv (F.tensorComplex lo hi K hK) (F.tensorComplex lo hi L hL) where
  hom := F.tensorMap lo hi hK hL (fun i => (e i).hom)
  inv := F.tensorMap lo hi hL hK (fun i => (e i).inv)
  homotopyHomInvId := by
    rw [← F.tensorMap_comp, ← F.tensorMap_id]
    exact F.tensorHomotopy lo hi hK hK (fun i => (e i).homotopyHomInvId)
  homotopyInvHomId := by
    rw [← F.tensorMap_comp, ← F.tensorMap_id]
    exact F.tensorHomotopy lo hi hL hL (fun i => (e i).homotopyInvHomId)

end PlanarMultifunctor

/-! ### Instantiation for Any `LeePlanarAlgebra R` -/

namespace LeePlanarAlgebra

variable {R : Type*} [CommRing R] [Invertible (2 : R)]
variable (P : LeePlanarAlgebra R) {k n : ℕ} (D : PlanarDiagram k n)

/-- The `Karoubi`-level planar multifunctor associated to a planar diagram `D` in `P`. -/
@[expose] def planarKaroubiMultifunctor :
    PlanarMultifunctor (Karoubi (P.Cat 2)) (Karoubi (P.Cat k)) n where
  obj := P.planarKaroubiObj D
  map := P.planarKaroubiMap D
  map_id := P.planarKaroubiMap_id D
  map_comp := P.planarKaroubiMap_comp D
  map_zero := P.planarKaroubiMap_zero D
  map_add_update := P.planarKaroubiMap_add_update D
  map_zsmul_update := P.planarKaroubiMap_zsmul_update D
  map_pi_sum := P.planarKaroubiMap_pi_sum D

/-- The base-level planar multifunctor associated to a planar diagram `D` in `P` (before passing
to the Karoubi envelope). -/
@[expose] def planarBaseMultifunctor :
    PlanarMultifunctor (P.Cat 2) (P.Cat k) n where
  obj := P.planarObj D
  map := P.planarMap D
  map_id := P.planarMap_id D
  map_comp := P.planarMap_comp D
  map_zero := P.planarMap_zero D
  map_add_update := P.planarMap_add_update D
  map_zsmul_update := P.planarMap_zsmul_update D
  map_pi_sum := P.planarMap_pi_sum D

/-- Degree-`d` object of the Karoubi-level planar tensor product of `n` complexes in `P`. -/
abbrev planarTensorObj (lo hi : Fin n → ℤ)
    (K : Fin n → CochainComplex (Mat_ (Karoubi (P.Cat 2))) ℤ) (d : ℤ) :
    Mat_ (Karoubi (P.Cat k)) :=
  (P.planarKaroubiMultifunctor D).tensorObj lo hi K d

/-- Planar tensor product of `n` bounded complexes in `Mat_ (Karoubi (P.Cat _))`. -/
noncomputable def planarTensorComplex (lo hi : Fin n → ℤ)
    (K : Fin n → CochainComplex (Mat_ (Karoubi (P.Cat 2))) ℤ)
    (hK : ∀ i : Fin n, SupportedIn (lo i) (hi i) (K i)) :
    CochainComplex (Mat_ (Karoubi (P.Cat k))) ℤ :=
  (P.planarKaroubiMultifunctor D).tensorComplex lo hi K hK

@[simp]
theorem planarTensorComplex_X (lo hi : Fin n → ℤ)
    (K : Fin n → CochainComplex (Mat_ (Karoubi (P.Cat 2))) ℤ)
    (hK : ∀ i : Fin n, SupportedIn (lo i) (hi i) (K i)) (d : ℤ) :
    (P.planarTensorComplex D lo hi K hK).X d = P.planarTensorObj D lo hi K d := by rfl

theorem planarTensorComplex_d (lo hi : Fin n → ℤ)
    (K : Fin n → CochainComplex (Mat_ (Karoubi (P.Cat 2))) ℤ)
    (hK : ∀ i : Fin n, SupportedIn (lo i) (hi i) (K i)) (d₁ d₂ : ℤ) :
    eqToHom (P.planarTensorComplex_X D lo hi K hK d₁).symm ≫
      (P.planarTensorComplex D lo hi K hK).d d₁ d₂ ≫
      eqToHom (P.planarTensorComplex_X D lo hi K hK d₂) =
      ∑ j : Fin n, (P.planarKaroubiMultifunctor D).slotOp lo hi (fun i m => 𝟙 ((K i).X m)) j 1
        (fun m => (K j).d m (m + 1)) d₁ d₂ := by
  -- unfold planarTensorComplex differential and reduce eqToHom on rfl
  change eqToHom rfl ≫
      (∑ j : Fin n, (P.planarKaroubiMultifunctor D).slotOp lo hi (fun i m => 𝟙 ((K i).X m)) j 1
        (fun m => (K j).d m (m + 1)) d₁ d₂) ≫ eqToHom rfl = _
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

theorem planarTensorComplex_d_eq_zero (lo hi : Fin n → ℤ)
    (K : Fin n → CochainComplex (Mat_ (Karoubi (P.Cat 2))) ℤ)
    (hK : ∀ i : Fin n, SupportedIn (lo i) (hi i) (K i))
    (hd0 : ∀ (i : Fin n) (d₁ d₂ : ℤ), (K i).d d₁ d₂ = 0) (d₁ d₂ : ℤ) :
    (P.planarTensorComplex D lo hi K hK).d d₁ d₂ = 0 :=
  (P.planarKaroubiMultifunctor D).tensorComplex_d_eq_zero lo hi K hK hd0 d₁ d₂

/-- Planar homotopy invariance in `Mat_ (Karoubi (P.Cat _))`. -/
noncomputable def planarTensorHomotopyEquiv (lo hi : Fin n → ℤ)
    {K L : Fin n → CochainComplex (Mat_ (Karoubi (P.Cat 2))) ℤ}
    (hK : ∀ i : Fin n, SupportedIn (lo i) (hi i) (K i))
    (hL : ∀ i : Fin n, SupportedIn (lo i) (hi i) (L i))
    (e : ∀ i : Fin n, HomotopyEquiv (K i) (L i)) :
    HomotopyEquiv (P.planarTensorComplex D lo hi K hK) (P.planarTensorComplex D lo hi L hL) :=
  (P.planarKaroubiMultifunctor D).tensorHomotopyEquiv lo hi hK hL e

/-- Planar functoriality on isomorphisms of bounded complexes in `Mat_ (Karoubi (P.Cat _))`. -/
noncomputable def planarTensorIso (lo hi : Fin n → ℤ)
    {K L : Fin n → CochainComplex (Mat_ (Karoubi (P.Cat 2))) ℤ}
    (hK : ∀ i : Fin n, SupportedIn (lo i) (hi i) (K i))
    (hL : ∀ i : Fin n, SupportedIn (lo i) (hi i) (L i))
    (e : ∀ i : Fin n, K i ≅ L i) :
    P.planarTensorComplex D lo hi K hK ≅ P.planarTensorComplex D lo hi L hL where
  hom := (P.planarKaroubiMultifunctor D).tensorMap lo hi hK hL (fun i => (e i).hom)
  inv := (P.planarKaroubiMultifunctor D).tensorMap lo hi hL hK (fun i => (e i).inv)
  hom_inv_id := by
    -- unfold planarTensorComplex to tensorComplex
    change (P.planarKaroubiMultifunctor D).tensorMap lo hi hK hL (fun i => (e i).hom) ≫
      (P.planarKaroubiMultifunctor D).tensorMap lo hi hL hK (fun i => (e i).inv) =
      𝟙 ((P.planarKaroubiMultifunctor D).tensorComplex lo hi K hK)
    rw [← (P.planarKaroubiMultifunctor D).tensorMap_comp]
    simpa using (P.planarKaroubiMultifunctor D).tensorMap_id lo hi K hK
  inv_hom_id := by
    -- unfold planarTensorComplex to tensorComplex
    change (P.planarKaroubiMultifunctor D).tensorMap lo hi hL hK (fun i => (e i).inv) ≫
      (P.planarKaroubiMultifunctor D).tensorMap lo hi hK hL (fun i => (e i).hom) =
      𝟙 ((P.planarKaroubiMultifunctor D).tensorComplex lo hi L hL)
    rw [← (P.planarKaroubiMultifunctor D).tensorMap_comp]
    simpa using (P.planarKaroubiMultifunctor D).tensorMap_id lo hi L hL

/-- Degree-`d` object of the base-level planar tensor product of `n` complexes in `Mat_ (P.Cat _)`.
-/
abbrev planarTensorBaseObj (lo hi : Fin n → ℤ)
    (K : Fin n → CochainComplex (Mat_ (P.Cat 2)) ℤ) (d : ℤ) :
    Mat_ (P.Cat k) :=
  (P.planarBaseMultifunctor D).tensorObj lo hi K d

/-- Base-level planar tensor product of `n` bounded complexes in `Mat_ (P.Cat _)` (before passing
to the Karoubi envelope). -/
noncomputable def planarTensorBaseComplex (lo hi : Fin n → ℤ)
    (K : Fin n → CochainComplex (Mat_ (P.Cat 2)) ℤ)
    (hK : ∀ i : Fin n, SupportedIn (lo i) (hi i) (K i)) :
    CochainComplex (Mat_ (P.Cat k)) ℤ :=
  (P.planarBaseMultifunctor D).tensorComplex lo hi K hK

@[simp]
theorem planarTensorBaseComplex_X (lo hi : Fin n → ℤ)
    (K : Fin n → CochainComplex (Mat_ (P.Cat 2)) ℤ)
    (hK : ∀ i : Fin n, SupportedIn (lo i) (hi i) (K i)) (d : ℤ) :
    (P.planarTensorBaseComplex D lo hi K hK).X d = P.planarTensorBaseObj D lo hi K d := by rfl

theorem planarTensorBaseComplex_d (lo hi : Fin n → ℤ)
    (K : Fin n → CochainComplex (Mat_ (P.Cat 2)) ℤ)
    (hK : ∀ i : Fin n, SupportedIn (lo i) (hi i) (K i)) (d₁ d₂ : ℤ) :
    eqToHom (P.planarTensorBaseComplex_X D lo hi K hK d₁).symm ≫
      (P.planarTensorBaseComplex D lo hi K hK).d d₁ d₂ ≫
      eqToHom (P.planarTensorBaseComplex_X D lo hi K hK d₂) =
      ∑ j : Fin n, (P.planarBaseMultifunctor D).slotOp lo hi (fun i m => 𝟙 ((K i).X m)) j 1
        (fun m => (K j).d m (m + 1)) d₁ d₂ := by
  -- unfold planarTensorBaseComplex differential and reduce eqToHom on rfl
  change eqToHom rfl ≫
      (∑ j : Fin n, (P.planarBaseMultifunctor D).slotOp lo hi (fun i m => 𝟙 ((K i).X m)) j 1
        (fun m => (K j).d m (m + 1)) d₁ d₂) ≫ eqToHom rfl = _
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

end LeePlanarAlgebra

end PlanarComplex

end Papers.arxiv_math_0606542
