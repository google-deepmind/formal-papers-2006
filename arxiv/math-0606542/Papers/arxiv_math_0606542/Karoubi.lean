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
public import Mathlib.CategoryTheory.Idempotents.Biproducts

/-!
# Section 3: The Karoubi Envelope

This module formalizes Section 3 of Bar-Natan and Morrison (arXiv:math/0606542v4), reusing
Mathlib's `CategoryTheory.Idempotents.Karoubi` and `HomotopyEquiv`:

- **Definition 3.1**: Projections (`IsProjection`) and the Karoubi envelope `Karoubi C`.
- **Proposition 3.2**: In a preadditive category `C`, if `p : O ⟶ O` is a projection then
  `𝟙 O - p` is also a projection (`IsProjection.id_sub`), and
  `(toKaroubi C).obj O ≅ im p ⊞ im (𝟙 O - p)` in `Karoubi C` (`karoubiDecompIso`).
- **Remark after Proposition 3.2**: `Hom((O, p), (O', p'))` identifies with sandwiched morphisms
  `p ≫ f ≫ p' = f` (`karoubiHomEquivSandwiched`).
- **Proposition 3.3**: Any fully faithful additive functor reflects homotopy equivalences of
  homological complexes (`homotopyEquivOfFullyFaithful`), and in particular two complexes in
  `Kom(C)` that are homotopy equivalent in `Kom(Kar(C))` are already homotopy equivalent in
  `Kom(C)` (`homotopyEquivOfKaroubi`).
-/

public section

namespace Papers.arxiv_math_0606542

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents CategoryTheory.Preadditive

universe v u v' u'

section DefinitionAndProp32

variable {C : Type u} [Category.{v} C]

/-- Definition 3.1 (projection): an endomorphism `p : O ⟶ O` satisfying `p ≫ p = p`. -/
@[expose] def IsProjection {O : C} (p : O ⟶ O) : Prop :=
  p ≫ p = p

/-- Package an object `O` and a projection `p : O ⟶ O` as the object `im p` in `Karoubi C`. -/
abbrev karoubiImage {O : C} (p : O ⟶ O) (hp : IsProjection p) : Karoubi C :=
  ⟨O, p, hp⟩

@[simp]
theorem karoubiImage_X {O : C} (p : O ⟶ O) (hp : IsProjection p) :
    (karoubiImage p hp).X = O := rfl

@[simp]
theorem karoubiImage_p {O : C} (p : O ⟶ O) (hp : IsProjection p) :
    (karoubiImage p hp).p = p := rfl

/-- The morphism set `Hom((O₁, p₁), (O₂, p₂))` in `Karoubi C` is equivalent to the subtype of
morphisms `f : O₁ ⟶ O₂` in `C` satisfying `p₁ ≫ f = f` and `f ≫ p₂ = f`. -/
def karoubiHomEquiv {P Q : Karoubi C} :
    (P ⟶ Q) ≃ { f : P.X ⟶ Q.X // P.p ≫ f = f ∧ f ≫ Q.p = f } where
  toFun g := ⟨g.f, Karoubi.p_comp g, Karoubi.comp_p g⟩
  invFun g := ⟨g.val, by rw [g.property.right, g.property.left]⟩
  left_inv g := by rfl
  right_inv g := by rfl

/-- The morphism set `Hom((O₁, p₁), (O₂, p₂))` in `Karoubi C` is equivalent to
`{ f // p₁ ≫ f ≫ p₂ = f }`. -/
def karoubiHomEquivSandwiched {P Q : Karoubi C} :
    (P ⟶ Q) ≃ { f : P.X ⟶ Q.X // P.p ≫ f ≫ Q.p = f } where
  toFun g := ⟨g.f, g.comm⟩
  invFun g := ⟨g.val, g.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- In `Karoubi C`, an object equipped with the zero projection is a zero object. -/
theorem karoubi_isZero_of_p_eq_zero [Preadditive C] (P : Karoubi C) (h : P.p = 0) :
    IsZero P := by
  rw [IsZero.iff_id_eq_zero]
  ext
  simpa using h

/-- Proposition 3.2(1): in a preadditive category, if `p : O ⟶ O` is a projection, then
`𝟙 O - p` is also a projection. -/
theorem IsProjection.id_sub [Preadditive C] {O : C} {p : O ⟶ O} (hp : IsProjection p) :
    IsProjection (𝟙 O - p) :=
  idem_of_id_sub_idem p hp

/-- Proposition 3.2(2): in `Karoubi C` for a preadditive category `C`, every object `O`
decomposes as `O ≅ im p ⊞ im (1 - p)` for any projection `p : O ⟶ O`. -/
noncomputable def karoubiDecompIso [Preadditive C] {O : C} (p : O ⟶ O) (hp : IsProjection p) :
    (toKaroubi C).obj O ≅ karoubiImage p hp ⊞ (karoubiImage p hp).complement :=
  (Karoubi.decomposition (karoubiImage p hp)).symm

end DefinitionAndProp32

section Proposition33

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {D : Type u'} [Category.{v'} D] [Preadditive D]
variable {ι : Type*} {c : ComplexShape ι}

/-- A fully faithful additive functor reflects chain morphisms between homological complexes. -/
noncomputable def preimageHomologicalComplexMap (F : C ⥤ D) [F.Full] [F.Faithful] [F.Additive]
    {Ω₁ Ω₂ : HomologicalComplex C c}
    (f : (F.mapHomologicalComplex c).obj Ω₁ ⟶ (F.mapHomologicalComplex c).obj Ω₂) :
    Ω₁ ⟶ Ω₂ where
  f i := F.preimage (f.f i)
  comm' i j hij := F.map_injective <| by
    have h := f.comm' i j hij
    simp only [Functor.mapHomologicalComplex_obj_d] at h
    simpa only [Functor.map_comp, Functor.map_preimage] using h

@[simp]
theorem map_preimageHomologicalComplexMap (F : C ⥤ D) [F.Full] [F.Faithful] [F.Additive]
    {Ω₁ Ω₂ : HomologicalComplex C c}
    (f : (F.mapHomologicalComplex c).obj Ω₁ ⟶ (F.mapHomologicalComplex c).obj Ω₂) :
    (F.mapHomologicalComplex c).map (preimageHomologicalComplexMap F f) = f := by
  ext i
  exact F.map_preimage (f.f i)

/-- A fully faithful additive functor reflects chain homotopies between chain morphisms. -/
noncomputable def preimageHomotopy (F : C ⥤ D) [F.Full] [F.Faithful] [F.Additive]
    {Ω₁ Ω₂ : HomologicalComplex C c} {f g : Ω₁ ⟶ Ω₂}
    (H : Homotopy ((F.mapHomologicalComplex c).map f) ((F.mapHomologicalComplex c).map g)) :
    Homotopy f g where
  hom i j := F.preimage (H.hom i j)
  zero i j hij := F.map_injective <| by
    rw [F.map_preimage, F.map_zero]
    exact H.zero i j hij
  comm i := F.map_injective <| by
    have hcomm := H.comm i
    simp only [Functor.map_add, dNext, prevD, AddMonoidHom.mk'_apply,
      Functor.map_comp, Functor.map_preimage, Functor.mapHomologicalComplex_obj_d,
      Functor.mapHomologicalComplex_map_f] at hcomm ⊢
    exact hcomm

/-- Any fully faithful additive functor reflects homotopy equivalences of complexes. -/
noncomputable def homotopyEquivOfFullyFaithful (F : C ⥤ D) [F.Full] [F.Faithful] [F.Additive]
    {Ω₁ Ω₂ : HomologicalComplex C c}
    (e : HomotopyEquiv ((F.mapHomologicalComplex c).obj Ω₁) ((F.mapHomologicalComplex c).obj Ω₂)) :
    HomotopyEquiv Ω₁ Ω₂ where
  hom := preimageHomologicalComplexMap F e.hom
  inv := preimageHomologicalComplexMap F e.inv
  homotopyHomInvId := preimageHomotopy F <| by
    rw [CategoryTheory.Functor.map_comp, map_preimageHomologicalComplexMap,
      map_preimageHomologicalComplexMap, CategoryTheory.Functor.map_id]
    exact e.homotopyHomInvId
  homotopyInvHomId := preimageHomotopy F <| by
    rw [CategoryTheory.Functor.map_comp, map_preimageHomologicalComplexMap,
      map_preimageHomologicalComplexMap, CategoryTheory.Functor.map_id]
    exact e.homotopyInvHomId

/-- Proposition 3.3: If two complexes `Ω₁` and `Ω₂` in `Kom(C)` are homotopy equivalent as
complexes in `Kom(Kar(C))`, then they are already homotopy equivalent as complexes in `Kom(C)`. -/
noncomputable def homotopyEquivOfKaroubi {Ω₁ Ω₂ : HomologicalComplex C c}
    (e : HomotopyEquiv
      (((toKaroubi C).mapHomologicalComplex c).obj Ω₁)
      (((toKaroubi C).mapHomologicalComplex c).obj Ω₂)) :
    HomotopyEquiv Ω₁ Ω₂ :=
  homotopyEquivOfFullyFaithful (toKaroubi C) e

/-- Biconditional form of Proposition 3.3: `Ω₁` and `Ω₂` are homotopy equivalent in `Kom(C)`
if and only if their images under `toKaroubi C` are homotopy equivalent in `Kom(Kar(C))`. -/
theorem nonempty_homotopyEquiv_iff_karoubi (Ω₁ Ω₂ : HomologicalComplex C c) :
    Nonempty (HomotopyEquiv Ω₁ Ω₂) ↔
      Nonempty (HomotopyEquiv
        (((toKaroubi C).mapHomologicalComplex c).obj Ω₁)
        (((toKaroubi C).mapHomologicalComplex c).obj Ω₂)) :=
  ⟨fun ⟨e⟩ => ⟨(toKaroubi C).mapHomotopyEquiv e⟩, fun ⟨e⟩ => ⟨homotopyEquivOfKaroubi e⟩⟩

end Proposition33

end Papers.arxiv_math_0606542
