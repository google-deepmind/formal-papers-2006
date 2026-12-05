module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junqin Li, Shouchuan Zhang, Hengtai Wang,
   and Min Wu, "Classification of Element Systems over Finite Commutative Groups",
   arXiv:math/0612500, https://arxiv.org/abs/math/0612500. Original paper copyright (c) 2006
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4
   (licensed under Apache-2.0); no endorsement by the original authors is implied.
   See README.md.
-/

public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import TauCeti.GroupTheory.GroupAction.Burnside
public import TauCeti.GroupTheory.Perm.Cycle.Enumeration
public import TauCeti.GroupTheory.Perm.Partition

/-!
# Element Systems with Characters, Group Action, Burnside Formula, and Cycle Factorization

Foundational definitions and counting reductions for element systems with characters (`ESC`) over
finite commutative groups, formalizing Section 1 (*Preliminaries*) of Junqin Li, Shouchuan Zhang,
Hengtai Wang, and Min Wu, *Classification of Element Systems over Finite Commutative Groups*
(`arXiv:math/0612500v3`, `main.tex`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_math_0612500`:

- `Group.ESC`, `CommGroup.mkESC`: element systems with characters `(elem, char)` over a group `G`,
  field `F`, and index type `J`, requiring `elem j ∈ Subgroup.center G`.
- `Group.ESC.Isomorphic`, `Group.ESC.isomorphicSetoid`: isomorphism of element systems with
  characters and the induced equivalence relation on `Group.ESC G F J`.
- `Group.ESC.instMulActionProdMulAutPerm`, `Group.ESC.smul_elem`, `Group.ESC.smul_char`,
  `Group.ESC.smul_elem_apply_perm`, `Group.ESC.smul_char_apply_perm`,
  `Group.ESC.orbitRel_iff_isomorphic`: the action of `MulAut G × Equiv.Perm J` on
  `Group.ESC G F J` when `G` is commutative, whose orbits coincide with isomorphism classes.
- `CommGroup.escCount`, `CommGroup.escCount_def`, `CommGroup.escCount_eq_card_orbits`,
  `CommGroup.escCount_congr`: the isomorphism-class count `𝒩(G, n)`, its identification with
  the orbit count, and its invariance under group isomorphism.
- `CommGroup.hasEnoughRootsOfUnity_of_exists_isPrimitiveRoot`, `CommGroup.card_monoidHom_eq_card`:
  deducing `HasEnoughRootsOfUnity F (Monoid.exponent G)` and `Nat.card (G →* Fˣ) = Fintype.card G`
  from the existence of a primitive `|G|`-th root of unity in `F`.
- `CommGroup.escCount_mul_card_eq_sum_card_fixedBy`, `CommGroup.escCount_eq_burnside_sum`,
  `CommGroup.escCount_rat_eq_burnside_sum`, `CommGroup.escCount_rat_eq_burnside_double_sum`:
  Burnside's lemma applied to `Group.ESC G F (Fin n)`.
- `Group.ESC.mem_fixedBy_iff`, `CommGroup.fixedByESCEquiv`,
  `CommGroup.fixedFunEquivPiFixedBy`,
  `CommGroup.card_fixedBy_esc_eq_prod_cycles`, `CommGroup.card_fixedBy_esc_eq_prod_fullCycleType`,
  `CommGroup.card_fixedBy_esc_eq_prod_fullCycleType_of_exists_isPrimitiveRoot`,
  `CommGroup.card_fixedChar_eq_card_fixedElem`: cycle-by-cycle factorization of fixed-point
  counts and equality of fixed-character and fixed-element counts under character duality.

## Source correspondence

- `main.tex`, Section 1 (*Preliminaries*):
  - Standing character duality (`|\widehat{G}| = |G|`):
    `CommGroup.hasEnoughRootsOfUnity_of_exists_isPrimitiveRoot`, `CommGroup.card_monoidHom_eq_card`.
  - Theorem 1.2 (Burnside's lemma):
    `CommGroup.escCount_mul_card_eq_sum_card_fixedBy`, `CommGroup.escCount_eq_burnside_sum`,
    `CommGroup.escCount_rat_eq_burnside_sum`.
  - Definition 1.3:
    `Group.ESC`, `CommGroup.mkESC`, `Group.ESC.Isomorphic`, `Group.ESC.isomorphicSetoid`.
  - Equation (1.1) and orbit-class correspondence:
    `Group.ESC.instMulActionProdMulAutPerm`, `Group.ESC.orbitRel_iff_isomorphic`,
    `CommGroup.escCount`, `CommGroup.escCount_eq_card_orbits`.
  - Fixed-point cycle factorization and dual-fixed-point count (Section 1/4/5 preliminaries):
    `CommGroup.fixedByESCEquiv`, `CommGroup.fixedFunEquivPiFixedBy`,
    `CommGroup.card_fixedBy_esc_eq_prod_cycles`, `CommGroup.card_fixedBy_esc_eq_prod_fullCycleType`,
    `CommGroup.card_fixedChar_eq_card_fixedElem`.
-/

@[expose] public section

namespace Papers.arxiv_math_0612500

namespace Group

/-- An element system with characters (`ESC`) over a group `G`, field `F`, and index type `J`:
a `J`-indexed family of central elements of `G` paired with a `J`-indexed family of
multiplicative characters `G →* Fˣ`. -/
@[ext]
structure ESC (G F J : Type*) [Group G] [Field F] where
  /-- The indexed family of elements in `G`. -/
  elem : J → G
  /-- Every element in the system lies in the center of `G`. -/
  elem_mem_center : ∀ j : J, elem j ∈ Subgroup.center G
  /-- The indexed family of multiplicative characters `G →* Fˣ`. -/
  char : J → (G →* Fˣ)

namespace ESC

/-- Equivalence between `Group.ESC G F J` and pairs of families of central elements and
characters. -/
def equivProd (G F J : Type*) [Group G] [Field F] :
    ESC G F J ≃ (J → Subgroup.center G) × (J → (G →* Fˣ)) where
  toFun e := (fun j ↦ ⟨e.elem j, e.elem_mem_center j⟩, e.char)
  invFun p :=
    { elem := fun j ↦ (p.1 j).1
      elem_mem_center := fun j ↦ (p.1 j).2
      char := p.2 }
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equivProd_apply (G F J : Type*) [Group G] [Field F] (e : ESC G F J) :
    equivProd G F J e = (fun j ↦ ⟨e.elem j, e.elem_mem_center j⟩, e.char) :=
  rfl

@[simp]
theorem equivProd_symm_apply (G F J : Type*) [Group G] [Field F]
    (p : (J → Subgroup.center G) × (J → (G →* Fˣ))) :
    (equivProd G F J).symm p =
      { elem := fun j ↦ (p.1 j).1, elem_mem_center := fun j ↦ (p.1 j).2, char := p.2 } :=
  rfl

/-- Over a finite group `G` and finite index type `J`, the type `Group.ESC G F J` is finite. -/
instance instFinite (G F J : Type*) [Group G] [Field F] [Finite G] [Finite J] :
    Finite (ESC G F J) :=
  Finite.of_equiv _ (equivProd G F J).symm

/-- Two element systems with characters `e₁` and `e₂` over the same field `F` are isomorphic if
there exist a group isomorphism `φ : G₁ ≃* G₂` and a bijection `σ : J₁ ≃ J₂` satisfying
`φ (e₁.elem i) = e₂.elem (σ i)` and `(e₂.char (σ i)).comp φ.toMonoidHom = e₁.char i` for all
`i : J₁`. -/
def Isomorphic {G₁ G₂ F J₁ J₂ : Type*} [Group G₁] [Group G₂] [Field F]
    (e₁ : ESC G₁ F J₁) (e₂ : ESC G₂ F J₂) : Prop :=
  ∃ (φ : G₁ ≃* G₂) (σ : J₁ ≃ J₂),
    (∀ i, φ (e₁.elem i) = e₂.elem (σ i)) ∧
    (∀ i, (e₂.char (σ i)).comp φ.toMonoidHom = e₁.char i)

/-- Unfolding characterization of `Group.ESC.Isomorphic`. -/
theorem isomorphic_iff {G₁ G₂ F J₁ J₂ : Type*} [Group G₁] [Group G₂] [Field F]
    (e₁ : ESC G₁ F J₁) (e₂ : ESC G₂ F J₂) :
    e₁.Isomorphic e₂ ↔
      ∃ (φ : G₁ ≃* G₂) (σ : J₁ ≃ J₂),
        (∀ i, φ (e₁.elem i) = e₂.elem (σ i)) ∧
        (∀ i, (e₂.char (σ i)).comp φ.toMonoidHom = e₁.char i) :=
  Iff.rfl

/-- Reflexivity of `Group.ESC.Isomorphic`. -/
theorem Isomorphic.refl {G F J : Type*} [Group G] [Field F] (e : ESC G F J) :
    e.Isomorphic e :=
  ⟨MulEquiv.refl G, Equiv.refl J, fun _ ↦ rfl, fun _ ↦ by ext; rfl⟩

/-- Symmetry of `Group.ESC.Isomorphic`. -/
theorem Isomorphic.symm {G₁ G₂ F J₁ J₂ : Type*} [Group G₁] [Group G₂] [Field F]
    {e₁ : ESC G₁ F J₁} {e₂ : ESC G₂ F J₂} (h : e₁.Isomorphic e₂) :
    e₂.Isomorphic e₁ := by
  obtain ⟨φ, σ, he, hc⟩ := h
  refine ⟨φ.symm, σ.symm, fun j ↦ ?_, fun j ↦ ?_⟩
  · simpa only [Equiv.apply_symm_apply, MulEquiv.symm_apply_eq] using (he (σ.symm j)).symm
  · refine MonoidHom.ext fun g ↦ ?_
    simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply,
      Equiv.apply_symm_apply] using (DFunLike.congr_fun (hc (σ.symm j)) (φ.symm g)).symm

/-- Transitivity of `Group.ESC.Isomorphic`. -/
theorem Isomorphic.trans {G₁ G₂ G₃ F J₁ J₂ J₃ : Type*} [Group G₁] [Group G₂] [Group G₃]
    [Field F] {e₁ : ESC G₁ F J₁} {e₂ : ESC G₂ F J₂} {e₃ : ESC G₃ F J₃}
    (h₁₂ : e₁.Isomorphic e₂) (h₂₃ : e₂.Isomorphic e₃) :
    e₁.Isomorphic e₃ := by
  obtain ⟨φ₁, σ₁, he₁, hc₁⟩ := h₁₂
  obtain ⟨φ₂, σ₂, he₂, hc₂⟩ := h₂₃
  refine ⟨φ₁.trans φ₂, σ₁.trans σ₂, fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [MulEquiv.trans_apply, Equiv.trans_apply, he₁, he₂]
  · refine MonoidHom.ext fun g ↦ ?_
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply,
      Equiv.trans_apply]
    have h2 : (e₃.char (σ₂ (σ₁ i))) (φ₂ (φ₁ g)) = (e₂.char (σ₁ i)) (φ₁ g) :=
      DFunLike.congr_fun (hc₂ (σ₁ i)) (φ₁ g)
    exact h2.trans (DFunLike.congr_fun (hc₁ i) g)

/-- The setoid on `Group.ESC G F J` given by `Group.ESC.Isomorphic`. -/
def isomorphicSetoid (G F J : Type*) [Group G] [Field F] : Setoid (ESC G F J) where
  r := Isomorphic
  iseqv := ⟨Isomorphic.refl, Isomorphic.symm, Isomorphic.trans⟩

@[simp]
theorem isomorphicSetoid_iff {G F J : Type*} [Group G] [Field F] (e₁ e₂ : ESC G F J) :
    (isomorphicSetoid G F J).r e₁ e₂ ↔ e₁.Isomorphic e₂ :=
  Iff.rfl

end ESC

end Group

namespace CommGroup

/-- Construct a `Group.ESC G F J` over a commutative group `G` from `elem : J → G` and
`char : J → (G →* Fˣ)`, using commutativity of `G` for centrality. -/
def mkESC {G F J : Type*} [CommGroup G] [Field F] (g : J → G) (χ : J → (G →* Fˣ)) :
    Group.ESC G F J where
  elem := g
  elem_mem_center _ := Subgroup.mem_center_iff.mpr fun _ ↦ mul_comm _ _
  char := χ

@[simp]
theorem mkESC_elem {G F J : Type*} [CommGroup G] [Field F] (g : J → G) (χ : J → (G →* Fˣ)) :
    (mkESC g χ).elem = g :=
  rfl

@[simp]
theorem mkESC_char {G F J : Type*} [CommGroup G] [Field F] (g : J → G) (χ : J → (G →* Fˣ)) :
    (mkESC g χ).char = χ :=
  rfl

/-- Eta rule for `CommGroup.mkESC`. -/
theorem mkESC_eta {G F J : Type*} [CommGroup G] [Field F] (e : Group.ESC G F J) :
    mkESC e.elem e.char = e :=
  rfl

/-- Equivalence between `Group.ESC G F J` and `(J → G) × (J → (G →* Fˣ))` for a commutative
group `G`. -/
def escEquivProd (G F J : Type*) [CommGroup G] [Field F] :
    Group.ESC G F J ≃ (J → G) × (J → (G →* Fˣ)) where
  toFun e := (e.elem, e.char)
  invFun p := mkESC p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem escEquivProd_apply (G F J : Type*) [CommGroup G] [Field F] (e : Group.ESC G F J) :
    escEquivProd G F J e = (e.elem, e.char) :=
  rfl

@[simp]
theorem escEquivProd_symm_apply (G F J : Type*) [CommGroup G] [Field F]
    (p : (J → G) × (J → (G →* Fˣ))) :
    (escEquivProd G F J).symm p = mkESC p.1 p.2 :=
  rfl

end CommGroup

namespace Group.ESC

section MulAction

variable {G F J : Type*} [CommGroup G] [Field F]

/-- Left group action of `MulAut G × Equiv.Perm J` on `Group.ESC G F J` for commutative `G`,
sending `(φ, σ)` and `e` to the system whose `j`-th element is `φ (e.elem (σ⁻¹ j))` and whose
`j`-th character is `(e.char (σ⁻¹ j)).comp φ.symm.toMonoidHom`. -/
instance instMulActionProdMulAutPerm :
    MulAction (MulAut G × Equiv.Perm J) (ESC G F J) where
  smul a e :=
    CommGroup.mkESC
      (fun j ↦ a.1 (e.elem (a.2⁻¹ j)))
      (fun j ↦ (e.char (a.2⁻¹ j)).comp a.1.symm.toMonoidHom)
  one_smul e := by
    apply Group.ESC.ext
    · funext j
      change (1 : MulAut G) (e.elem ((1 : Equiv.Perm J)⁻¹ j)) = e.elem j
      simp
    · funext j
      refine MonoidHom.ext fun g ↦ ?_
      change e.char ((1 : Equiv.Perm J)⁻¹ j) ((1 : MulAut G).symm g) = e.char j g
      rw [inv_one, Equiv.Perm.coe_one, id_eq, ← MulAut.inv_def, inv_one]
      rfl
  mul_smul a b e := by
    apply Group.ESC.ext
    · funext j
      change (a.1 * b.1) (e.elem ((a.2 * b.2)⁻¹ j)) = a.1 (b.1 (e.elem (b.2⁻¹ (a.2⁻¹ j))))
      simp [MulAut.mul_apply, mul_inv_rev]
    · funext j
      refine MonoidHom.ext fun g ↦ ?_
      change e.char ((a.2 * b.2)⁻¹ j) ((a.1 * b.1).symm g) =
        e.char (b.2⁻¹ (a.2⁻¹ j)) (b.1.symm (a.1.symm g))
      rw [mul_inv_rev, Equiv.Perm.mul_apply, ← MulAut.inv_def, mul_inv_rev, MulAut.mul_apply,
        MulAut.inv_apply, MulAut.inv_apply]

@[simp]
theorem smul_elem (a : MulAut G × Equiv.Perm J) (e : ESC G F J) (j : J) :
    (a • e).elem j = a.1 (e.elem (a.2⁻¹ j)) :=
  rfl

@[simp]
theorem smul_char (a : MulAut G × Equiv.Perm J) (e : ESC G F J) (j : J) :
    (a • e).char j = (e.char (a.2⁻¹ j)).comp a.1.symm.toMonoidHom :=
  rfl

/-- Evaluation of the element family of `(φ, σ) • e` at `σ j`. -/
theorem smul_elem_apply_perm (φ : MulAut G) (σ : Equiv.Perm J) (e : ESC G F J) (j : J) :
    ((φ, σ) • e).elem (σ j) = φ (e.elem j) := by
  simp

/-- Evaluation of the character family of `(φ, σ) • e` at `σ j`. -/
theorem smul_char_apply_perm (φ : MulAut G) (σ : Equiv.Perm J) (e : ESC G F J) (j : J) :
    ((φ, σ) • e).char (σ j) = (e.char j).comp φ.symm.toMonoidHom := by
  simp

/-- Two element systems with characters lie in the same `(MulAut G × Equiv.Perm J)`-orbit if and
only if they are isomorphic in the sense of `Group.ESC.Isomorphic`. -/
theorem orbitRel_iff_isomorphic (e₁ e₂ : ESC G F J) :
    MulAction.orbitRel (MulAut G × Equiv.Perm J) (ESC G F J) e₁ e₂ ↔ e₁.Isomorphic e₂ := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, isomorphic_iff]
  constructor
  · rintro ⟨⟨φ, σ⟩, rfl⟩
    refine ⟨φ.symm, σ.symm, fun i ↦ ?_, fun i ↦ ?_⟩
    · simp
    · refine MonoidHom.ext fun g ↦ ?_
      simp
  · rintro ⟨φ, σ, he, hc⟩
    refine ⟨(φ.symm, σ.symm), ?_⟩
    have hσ : (σ.symm : Equiv.Perm J)⁻¹ = σ := inv_inv (σ : Equiv.Perm J)
    apply Group.ESC.ext
    · funext j
      rw [smul_elem, hσ, ← he j, MulEquiv.symm_apply_apply]
    · funext j
      refine MonoidHom.ext fun g ↦ ?_
      rw [smul_char, hσ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.symm_symm, ← hc j, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]

/-- Membership of `e` in `MulAction.fixedBy (Group.ESC G F J) (φ, σ)` expressed componentwise. -/
theorem mem_fixedBy_iff (φ : MulAut G) (σ : Equiv.Perm J) (e : ESC G F J) :
    e ∈ MulAction.fixedBy (ESC G F J) (φ, σ) ↔
      (∀ j, φ (e.elem j) = e.elem (σ j)) ∧
      (∀ j, (e.char j).comp φ.symm.toMonoidHom = e.char (σ j)) := by
  rw [MulAction.mem_fixedBy, ESC.ext_iff, funext_iff, funext_iff]
  constructor
  · rintro ⟨he, hc⟩
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · simpa [smul_elem_apply_perm] using he (σ j)
    · simpa [smul_char_apply_perm] using hc (σ j)
  · rintro ⟨he, hc⟩
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · simpa using he (σ⁻¹ j)
    · simpa using hc (σ⁻¹ j)

end MulAction

end Group.ESC

namespace CommGroup

/-- The number of isomorphism classes of `n`-element systems with characters over a commutative
group `G` and field `F`. -/
noncomputable def escCount (G F : Type*) [CommGroup G] [Field F] (n : ℕ) : ℕ :=
  Nat.card (Quotient (Group.ESC.isomorphicSetoid G F (Fin n)))

/-- Defining formula for `CommGroup.escCount`. -/
theorem escCount_def (G F : Type*) [CommGroup G] [Field F] (n : ℕ) :
    escCount G F n = Nat.card (Quotient (Group.ESC.isomorphicSetoid G F (Fin n))) :=
  rfl

/-- `CommGroup.escCount G F n` equals the number of `(MulAut G × Equiv.Perm (Fin n))`-orbits on
`Group.ESC G F (Fin n)`. -/
theorem escCount_eq_card_orbits (G F : Type*) [CommGroup G] [Field F] (n : ℕ) :
    escCount G F n =
      Nat.card (MulAction.orbitRel.Quotient (MulAut G × Equiv.Perm (Fin n))
        (Group.ESC G F (Fin n))) := by
  rw [escCount_def]
  exact Nat.card_congr <| Quotient.congrRight fun e₁ e₂ ↦
    (Group.ESC.orbitRel_iff_isomorphic e₁ e₂).symm

private def mapESC {G₁ G₂ F J : Type*} [CommGroup G₁] [CommGroup G₂] [Field F]
    (e : G₁ ≃* G₂) (s : Group.ESC G₁ F J) : Group.ESC G₂ F J :=
  mkESC (fun j ↦ e (s.elem j)) (fun j ↦ (s.char j).comp e.symm.toMonoidHom)

private theorem isomorphic_mapESC {G₁ G₂ F J : Type*} [CommGroup G₁] [CommGroup G₂] [Field F]
    (e : G₁ ≃* G₂) (s : Group.ESC G₁ F J) :
    s.Isomorphic (mapESC e s) :=
  ⟨e, Equiv.refl J, fun _ ↦ rfl, fun i ↦ by ext g; simp [mapESC]⟩

/-- Transporting element systems along a group isomorphism `G₁ ≃* G₂` preserves `escCount`. -/
theorem escCount_congr {G₁ G₂ : Type*} (F : Type*) [CommGroup G₁] [CommGroup G₂] [Field F]
    (n : ℕ) (e : G₁ ≃* G₂) :
    escCount G₁ F n = escCount G₂ F n := by
  rw [escCount_def, escCount_def]
  let equivESC : Group.ESC G₁ F (Fin n) ≃ Group.ESC G₂ F (Fin n) :=
    { toFun := mapESC e
      invFun := mapESC e.symm
      left_inv := fun s ↦ by
        ext j <;> simp [mapESC]
      right_inv := fun s ↦ by
        ext j <;> simp [mapESC] }
  refine Nat.card_congr <| Quotient.congr equivESC fun s₁ s₂ ↦ ?_
  change s₁.Isomorphic s₂ ↔ (mapESC e s₁).Isomorphic (mapESC e s₂)
  exact ⟨fun h ↦ (isomorphic_mapESC e s₁).symm.trans (h.trans (isomorphic_mapESC e s₂)),
    fun h ↦ (isomorphic_mapESC e s₁).trans (h.trans (isomorphic_mapESC e s₂).symm)⟩

/-- If `F` contains a primitive `|G|`-th root of unity, then `F` has enough
`Monoid.exponent G`-th roots of unity. -/
theorem hasEnoughRootsOfUnity_of_exists_isPrimitiveRoot {G F : Type*} [Group G] [Fintype G]
    [Field F] (hF : ∃ ω : F, IsPrimitiveRoot ω (Fintype.card G)) :
    HasEnoughRootsOfUnity F (Monoid.exponent G) := by
  have hcard : HasEnoughRootsOfUnity F (Fintype.card G) :=
    ⟨hF, rootsOfUnity.isCyclic F (Fintype.card G)⟩
  exact @HasEnoughRootsOfUnity.of_dvd F _ (Monoid.exponent G) (Fintype.card G)
    ⟨Fintype.card_ne_zero⟩ Group.exponent_dvd_card hcard

/-- If `F` contains a primitive `|G|`-th root of unity for a finite commutative group `G`, then
the character group `G →* Fˣ` has the same cardinality as `G`. -/
theorem card_monoidHom_eq_card {G F : Type*} [CommGroup G] [Fintype G] [Field F]
    (hF : ∃ ω : F, IsPrimitiveRoot ω (Fintype.card G)) :
    Nat.card (G →* Fˣ) = Fintype.card G := by
  have h := hasEnoughRootsOfUnity_of_exists_isPrimitiveRoot hF
  simpa only [Nat.card_eq_fintype_card] using
    @CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G F _ _ _ h

/-- Burnside's lemma (multiplicative form) for element systems with characters over a finite
commutative group `G`. -/
theorem escCount_mul_card_eq_sum_card_fixedBy {G F : Type*} [CommGroup G] [Finite G]
    [Field F] (n : ℕ) :
    escCount G F n * Nat.card (MulAut G × Equiv.Perm (Fin n)) =
      ∑ᶠ x : MulAut G × Equiv.Perm (Fin n),
        Nat.card (MulAction.fixedBy (Group.ESC G F (Fin n)) x) := by
  classical
  have := Fintype.ofFinite (MulAut G × Equiv.Perm (Fin n))
  have := Fintype.ofFinite (Group.ESC G F (Fin n))
  have := Fintype.ofFinite
    (MulAction.orbitRel.Quotient (MulAut G × Equiv.Perm (Fin n)) (Group.ESC G F (Fin n)))
  rw [escCount_eq_card_orbits, finsum_eq_sum_of_fintype]
  simpa only [Nat.card_eq_fintype_card] using
    (MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
      (MulAut G × Equiv.Perm (Fin n)) (Group.ESC G F (Fin n))).symm

/-- Burnside's counting formula for `CommGroup.escCount G F n` in `ℕ`. -/
theorem escCount_eq_burnside_sum {G F : Type*} [CommGroup G] [Finite G] [Field F] (n : ℕ) :
    escCount G F n =
      (∑ᶠ x : MulAut G × Equiv.Perm (Fin n),
        Nat.card (MulAction.fixedBy (Group.ESC G F (Fin n)) x)) /
        Nat.card (MulAut G × Equiv.Perm (Fin n)) :=
  Nat.eq_div_of_mul_eq_left Nat.card_pos.ne' (escCount_mul_card_eq_sum_card_fixedBy n)

/-- Burnside's counting formula for `CommGroup.escCount G F n` in `ℚ`. -/
theorem escCount_rat_eq_burnside_sum {G F : Type*} [CommGroup G] [Finite G] [Field F] (n : ℕ) :
    (escCount G F n : ℚ) =
      (∑ᶠ x : MulAut G × Equiv.Perm (Fin n),
        (Nat.card (MulAction.fixedBy (Group.ESC G F (Fin n)) x) : ℚ)) /
        (Nat.card (MulAut G × Equiv.Perm (Fin n)) : ℚ) := by
  have hpos : (Nat.card (MulAut G × Equiv.Perm (Fin n)) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [eq_div_iff hpos, ← Nat.cast_finsum, ← Nat.cast_mul, escCount_mul_card_eq_sum_card_fixedBy]

/-- Burnside's counting formula for `CommGroup.escCount G F n` in `ℚ`, split as a double sum
over `φ : MulAut G` and `σ : Equiv.Perm (Fin n)` with denominator `Nat.card (MulAut G) * n!`. -/
theorem escCount_rat_eq_burnside_double_sum {G F : Type*} [CommGroup G] [Finite G] [Field F]
    (n : ℕ) :
    (escCount G F n : ℚ) =
      (∑ᶠ φ : MulAut G, ∑ σ : Equiv.Perm (Fin n),
        (Nat.card (MulAction.fixedBy (Group.ESC G F (Fin n)) (φ, σ)) : ℚ)) /
        ((Nat.card (MulAut G) * n.factorial : ℕ) : ℚ) := by
  classical
  have := Fintype.ofFinite (MulAut G)
  rw [escCount_rat_eq_burnside_sum, Nat.card_prod, Nat.card_perm, Nat.card_fin]
  congr 1
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]

/-- Decomposition of the fixed-point set of `(φ, σ)` on `Group.ESC G F J` into the fixed-point
sets on element tuples and character tuples. -/
def fixedByESCEquiv {G F J : Type*} [CommGroup G] [Field F]
    (φ : MulAut G) (σ : Equiv.Perm J) :
    MulAction.fixedBy (Group.ESC G F J) (φ, σ) ≃
      {g : J → G // ∀ j, φ (g j) = g (σ j)} ×
      {χ : J → (G →* Fˣ) // ∀ j, (χ j).comp (φ.symm : G →* G) = χ (σ j)} where
  toFun e :=
    (⟨e.1.elem, ((Group.ESC.mem_fixedBy_iff φ σ e.1).mp e.2).1⟩,
     ⟨e.1.char, ((Group.ESC.mem_fixedBy_iff φ σ e.1).mp e.2).2⟩)
  invFun p :=
    ⟨mkESC p.1.1 p.2.1, (Group.ESC.mem_fixedBy_iff φ σ (mkESC p.1.1 p.2.1)).mpr ⟨p.1.2, p.2.2⟩⟩
  left_inv e := by ext <;> rfl
  right_inv p := by ext <;> rfl

@[simp]
theorem fixedByESCEquiv_apply {G F J : Type*} [CommGroup G] [Field F]
    (φ : MulAut G) (σ : Equiv.Perm J) (e : MulAction.fixedBy (Group.ESC G F J) (φ, σ)) :
    fixedByESCEquiv φ σ e =
      (⟨e.1.elem, ((Group.ESC.mem_fixedBy_iff φ σ e.1).mp e.2).1⟩,
       ⟨e.1.char, ((Group.ESC.mem_fixedBy_iff φ σ e.1).mp e.2).2⟩) :=
  rfl

@[simp]
theorem fixedByESCEquiv_symm_apply {G F J : Type*} [CommGroup G] [Field F]
    (φ : MulAut G) (σ : Equiv.Perm J)
    (p : {g : J → G // ∀ j, φ (g j) = g (σ j)} ×
      {χ : J → (G →* Fˣ) // ∀ j, (χ j).comp (φ.symm : G →* G) = χ (σ j)}) :
    ((fixedByESCEquiv φ σ).symm p).1 = mkESC p.1.1 p.2.1 :=
  rfl

private theorem iterate_perm_eq_iterate_apply {X J : Type*} {f : Equiv.Perm X} {σ : Equiv.Perm J}
    {u : J → X} (hu : ∀ j, f (u j) = u (σ j)) (k : ℕ) (j : J) :
    (f ^ k) (u j) = u ((σ ^ k) j) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, hu, ← Equiv.Perm.mul_apply, ← pow_succ']

/-- Cycle-by-cycle identification of `σ`-equivariant functions `u : J → X` (satisfying
`f (u j) = u (σ j)`) with choices of one `(f ^ minimalPeriod σ q.out)`-fixed point per cycle `q`
of `σ`. -/
noncomputable def fixedFunEquivPiFixedBy {X J : Type*} [Finite J]
    (f : Equiv.Perm X) (σ : Equiv.Perm J) :
    {u : J → X // ∀ j, f (u j) = u (σ j)} ≃
      ∀ q : Quotient (Equiv.Perm.SameCycle.setoid σ),
        {x : X // (f ^ (Function.minimalPeriod σ q.out)) x = x} :=
  let e := σ.sigmaCycleEquiv Quotient.out σ.existsUnique_sameCycle_out
  { toFun := fun u q ↦
      ⟨u.1 q.out, by
        rw [iterate_perm_eq_iterate_apply u.2]
        have hper : (σ ^ Function.minimalPeriod σ q.out) q.out = q.out :=
          (Function.isPeriodicPt_minimalPeriod σ q.out).eq
        rw [hper]⟩
    invFun := fun v ↦
      ⟨fun j ↦ (f ^ ((e.symm j).2 : ℕ)) (v (e.symm j).1).1, fun j ↦ by
        obtain ⟨⟨q, i⟩, rfl⟩ := e.surjective j
        dsimp only
        rw [Equiv.symm_apply_apply, ← Equiv.Perm.sigmaCycleEquiv_finRotate,
          Equiv.symm_apply_apply]
        dsimp only
        rw [← Equiv.Perm.mul_apply, ← pow_succ', coe_finRotate]
        split_ifs with hi
        · simp only [hi, Fin.val_last, Equiv.Perm.minimalPeriod_sub_one_add_one,
            pow_zero, Equiv.Perm.coe_one, id_eq]
          exact (v q).2
        · rfl⟩
    left_inv := fun u ↦ by
      ext j
      obtain ⟨⟨q, i⟩, rfl⟩ := e.surjective j
      dsimp only
      rw [Equiv.symm_apply_apply, iterate_perm_eq_iterate_apply u.2,
        ← Equiv.Perm.sigmaCycleEquiv_apply]
    right_inv := fun v ↦ by
      ext q
      have h0 : e ⟨q, 0⟩ = q.out := by
        simp [e, Equiv.Perm.sigmaCycleEquiv_apply]
      have hsymm : e.symm q.out = ⟨q, 0⟩ := (Equiv.symm_apply_eq e).mpr h0.symm
      dsimp only
      rw [hsymm]
      simp }

@[simp]
theorem fixedFunEquivPiFixedBy_apply {X J : Type*} [Finite J]
    (f : Equiv.Perm X) (σ : Equiv.Perm J) (u : {u : J → X // ∀ j, f (u j) = u (σ j)})
    (q : Quotient (Equiv.Perm.SameCycle.setoid σ)) :
    (fixedFunEquivPiFixedBy f σ u q).1 = u.1 q.out :=
  rfl

@[simp]
theorem fixedFunEquivPiFixedBy_symm_apply_out {X J : Type*} [Finite J]
    (f : Equiv.Perm X) (σ : Equiv.Perm J)
    (v : ∀ q : Quotient (Equiv.Perm.SameCycle.setoid σ),
      {x : X // (f ^ (Function.minimalPeriod σ q.out)) x = x})
    (q : Quotient (Equiv.Perm.SameCycle.setoid σ)) :
    ((fixedFunEquivPiFixedBy f σ).symm v).1 q.out = (v q).1 := by
  exact congrArg Subtype.val
    (congrFun ((fixedFunEquivPiFixedBy f σ).apply_symm_apply v) q)

private theorem perm_pow_toEquiv_apply {G : Type*} [Group G] (φ : MulAut G) (k : ℕ) (g : G) :
    ((φ.toEquiv : Equiv.Perm G) ^ k) g = (φ ^ k) g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, MulAut.mul_apply, ih]
    rfl

private def charPrecompPerm {G F : Type*} [Group G] [Field F] (φ : MulAut G) :
    Equiv.Perm (G →* Fˣ) where
  toFun χ := χ.comp φ.symm.toMonoidHom
  invFun χ := χ.comp φ.toMonoidHom
  left_inv χ := by ext g; simp
  right_inv χ := by ext g; simp

private theorem pow_charPrecompPerm_apply {G F : Type*} [Group G] [Field F] (φ : MulAut G)
    (k : ℕ) (χ : G →* Fˣ) :
    (charPrecompPerm φ ^ k) χ = χ.comp ((φ.symm ^ k).toMonoidHom) := by
  induction k with
  | zero => ext g; simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    ext g
    simp only [charPrecompPerm, Equiv.coe_fn_mk, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      pow_succ, MulAut.mul_apply]

/-- Cycle-by-cycle product formula for the number of element systems with characters fixed by
`(φ, σ) ∈ MulAut G × Equiv.Perm (Fin n)`. -/
theorem card_fixedBy_esc_eq_prod_cycles {G F : Type*} [CommGroup G] [Field F] {n : ℕ}
    (φ : MulAut G) (σ : Equiv.Perm (Fin n)) :
    Nat.card (MulAction.fixedBy (Group.ESC G F (Fin n)) (φ, σ)) =
      ∏ᶠ q : Quotient (Equiv.Perm.SameCycle.setoid σ),
        Nat.card {g : G // (φ ^ Function.minimalPeriod σ q.out) g = g} *
        Nat.card {χ : G →* Fˣ //
          χ.comp ((φ.symm ^ Function.minimalPeriod σ q.out).toMonoidHom) = χ} := by
  classical
  have := Fintype.ofFinite (Quotient (Equiv.Perm.SameCycle.setoid σ))
  rw [Nat.card_congr (fixedByESCEquiv φ σ), Nat.card_prod]
  have he1 :
      Nat.card {g : Fin n → G // ∀ j, φ (g j) = g (σ j)} =
        ∏ q : Quotient (Equiv.Perm.SameCycle.setoid σ),
          Nat.card {g : G // (φ ^ Function.minimalPeriod σ q.out) g = g} := by
    have hfun :
        {g : Fin n → G // ∀ j, φ (g j) = g (σ j)} ≃
          {g : Fin n → G // ∀ j, (φ.toEquiv : Equiv.Perm G) (g j) = g (σ j)} :=
      Equiv.subtypeEquivRight fun _ ↦ Iff.rfl
    rw [Nat.card_congr (hfun.trans (fixedFunEquivPiFixedBy
        (φ.toEquiv : Equiv.Perm G) σ)), Nat.card_pi]
    refine Finset.prod_congr rfl fun q _ ↦ Nat.card_congr <| Equiv.subtypeEquivRight fun g ↦ ?_
    rw [perm_pow_toEquiv_apply]
  have he2 :
      Nat.card {χ : Fin n → (G →* Fˣ) // ∀ j, (χ j).comp (φ.symm : G →* G) = χ (σ j)} =
        ∏ q : Quotient (Equiv.Perm.SameCycle.setoid σ),
          Nat.card {χ : G →* Fˣ //
            χ.comp ((φ.symm ^ Function.minimalPeriod σ q.out).toMonoidHom) = χ} := by
    have hfun :
        {χ : Fin n → (G →* Fˣ) // ∀ j, (χ j).comp (φ.symm : G →* G) = χ (σ j)} ≃
          {χ : Fin n → (G →* Fˣ) // ∀ j, charPrecompPerm φ (χ j) = χ (σ j)} :=
      Equiv.subtypeEquivRight fun _ ↦ Iff.rfl
    rw [Nat.card_congr (hfun.trans (fixedFunEquivPiFixedBy
        (charPrecompPerm (F := F) φ) σ)), Nat.card_pi]
    refine Finset.prod_congr rfl fun q _ ↦ Nat.card_congr <| Equiv.subtypeEquivRight fun χ ↦ ?_
    rw [pow_charPrecompPerm_apply]
  rw [he1, he2, ← Finset.prod_mul_distrib, finprod_eq_prod_of_fintype]

private theorem prod_cycles_eq_prod_fullCycleType {n : ℕ} (f : ℕ → ℕ)
    (σ : Equiv.Perm (Fin n)) :
    ∏ᶠ q : Quotient (Equiv.Perm.SameCycle.setoid σ), f (Function.minimalPeriod σ q.out) =
      ∏ r ∈ Finset.Icc 1 n, (f r) ^ (σ.fullCycleType.count r) := by
  classical
  have := Fintype.ofFinite (Quotient (Equiv.Perm.SameCycle.setoid σ))
  have hfull :
      σ.fullCycleType =
        (Finset.univ : Finset (Quotient (Equiv.Perm.SameCycle.setoid σ))).val.map
          (fun q ↦ Function.minimalPeriod σ q.out) := by
    refine Equiv.Perm.fullCycleType_eq_map_univ σ (Equiv.refl _) fun x ↦ ?_
    exact Equiv.Perm.SameCycle.minimalPeriod_eq ((σ.sameCycle_out_iff).mpr rfl)
  have hprod :
      (σ.fullCycleType.map f).prod =
        ∏ q : Quotient (Equiv.Perm.SameCycle.setoid σ), f (Function.minimalPeriod σ q.out) := by
    rw [hfull, Multiset.map_map]
    change (Finset.univ.val.map fun q : Quotient (Equiv.Perm.SameCycle.setoid σ) ↦
      f (Function.minimalPeriod σ q.out)).prod = _
    rw [← Finset.prod_eq_multiset_prod]
  rw [finprod_eq_prod_of_fintype, ← hprod, Finset.prod_multiset_map_count]
  refine Finset.prod_subset (fun r hr ↦ ?_) (fun r _ hr ↦ ?_)
  · rw [Multiset.mem_toFinset] at hr
    refine Finset.mem_Icc.mpr ⟨Equiv.Perm.pos_of_mem_fullCycleType hr, ?_⟩
    calc r ≤ σ.fullCycleType.sum := Multiset.le_sum_of_mem hr
      _ = n := by rw [Equiv.Perm.sum_fullCycleType, Fintype.card_fin]
  · rw [Multiset.mem_toFinset] at hr
    rw [Multiset.count_eq_zero_of_notMem hr, pow_zero]

/-- Cycle-type product formula for `Nat.card (MulAction.fixedBy (Group.ESC G F (Fin n)) (φ, σ))`
in terms of `σ.fullCycleType.count r` for `r ∈ Finset.Icc 1 n`. -/
theorem card_fixedBy_esc_eq_prod_fullCycleType {G F : Type*} [CommGroup G] [Field F] {n : ℕ}
    (φ : MulAut G) (σ : Equiv.Perm (Fin n)) :
    Nat.card (MulAction.fixedBy (Group.ESC G F (Fin n)) (φ, σ)) =
      ∏ r ∈ Finset.Icc 1 n,
        (Nat.card {g : G // (φ ^ r) g = g} *
          Nat.card {χ : G →* Fˣ // χ.comp ((φ.symm ^ r).toMonoidHom) = χ}) ^
            (σ.fullCycleType.count r) := by
  rw [card_fixedBy_esc_eq_prod_cycles]
  exact prod_cycles_eq_prod_fullCycleType
    (fun r ↦ Nat.card {g : G // (φ ^ r) g = g} *
      Nat.card {χ : G →* Fˣ // χ.comp ((φ.symm ^ r).toMonoidHom) = χ}) σ

private def diffHom {G : Type*} [CommGroup G] (ψ : MulAut G) : G →* G where
  toFun g := ψ g * g⁻¹
  map_one' := by simp
  map_mul' a b := by
    simp only [map_mul, mul_inv]
    ac_rfl

private theorem diffHom_apply {G : Type*} [CommGroup G] (ψ : MulAut G) (g : G) :
    diffHom ψ g = ψ g * g⁻¹ :=
  rfl

/-- Under character duality (when `F` has a primitive `|G|`-th root of unity), for any
automorphism `ψ : MulAut G`, the number of characters `χ : G →* Fˣ` satisfying
`χ.comp ψ.toMonoidHom = χ` equals the number of elements `g : G` fixed by `ψ`. -/
theorem card_fixedChar_eq_card_fixedElem {G F : Type*} [CommGroup G] [Fintype G] [Field F]
    (hF : ∃ ω : F, IsPrimitiveRoot ω (Fintype.card G)) (ψ : MulAut G) :
    Nat.card {χ : G →* Fˣ // χ.comp ψ.toMonoidHom = χ} = Nat.card {g : G // ψ g = g} := by
  have hroots := hasEnoughRootsOfUnity_of_exists_isPrimitiveRoot hF
  have hker_equiv : (diffHom ψ).ker ≃ {g : G // ψ g = g} :=
    Equiv.subtypeEquivRight fun g ↦ by
      rw [MonoidHom.mem_ker, diffHom_apply, mul_inv_eq_one]
  have hchar_equiv :
      {χ : G →* Fˣ // χ.comp ψ.toMonoidHom = χ} ≃
        (MonoidHom.domRestrictHom (diffHom ψ).range Fˣ).ker :=
    Equiv.subtypeEquivRight fun χ ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.domRestrictHom_apply, MonoidHom.domRestrict_eq_one_iff]
      constructor
      · intro hχ h hh
        obtain ⟨g, rfl⟩ := hh
        have hg := DFunLike.congr_fun hχ g
        rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at hg
        rw [diffHom_apply, map_mul, map_inv, hg, mul_inv_cancel]
      · intro hχ
        refine MonoidHom.ext fun g ↦ ?_
        have hg := hχ (diffHom ψ g) ⟨g, rfl⟩
        rw [diffHom_apply, map_mul, map_inv, mul_inv_eq_one] at hg
        rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hg]
  have hcard_dual :
      Nat.card (MonoidHom.domRestrictHom (diffHom ψ).range Fˣ).ker =
        Nat.card (G ⧸ (diffHom ψ).range) :=
    @CommGroup.card_domRestrictHom_ker G F _ _ _ hroots (diffHom ψ).range
  have hcard_range : Nat.card (G ⧸ (diffHom ψ).ker) = Nat.card (diffHom ψ).range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange (diffHom ψ)).toEquiv
  have hlagrange₁ : Nat.card (G ⧸ (diffHom ψ).range) * Nat.card (diffHom ψ).range = Nat.card G := by
    rw [← Subgroup.index_eq_card, Subgroup.index_mul_card]
  have hlagrange₂ : Nat.card (G ⧸ (diffHom ψ).ker) * Nat.card (diffHom ψ).ker = Nat.card G := by
    rw [← Subgroup.index_eq_card, Subgroup.index_mul_card]
  have hrange_pos : 0 < Nat.card (diffHom ψ).range := Nat.card_pos
  have hquot : Nat.card (G ⧸ (diffHom ψ).range) = Nat.card (diffHom ψ).ker := by
    refine mul_right_cancel₀ hrange_pos.ne' ?_
    calc
      Nat.card (G ⧸ (diffHom ψ).range) * Nat.card (diffHom ψ).range = Nat.card G := hlagrange₁
      _ = Nat.card (G ⧸ (diffHom ψ).ker) * Nat.card (diffHom ψ).ker := hlagrange₂.symm
      _ = Nat.card (diffHom ψ).ker * Nat.card (diffHom ψ).range := by rw [hcard_range, mul_comm]
  rw [Nat.card_congr hchar_equiv, hcard_dual, hquot, Nat.card_congr hker_equiv]

/-- Fixed-element count is invariant under replacing an automorphism by its inverse. -/
theorem card_fixedElem_symm_pow {G : Type*} [Group G] (φ : MulAut G) (r : ℕ) :
    Nat.card {g : G // (φ.symm ^ r) g = g} = Nat.card {g : G // (φ ^ r) g = g} := by
  refine Nat.card_congr <| Equiv.subtypeEquivRight fun g ↦ ?_
  have hinv : φ.symm ^ r = (φ ^ r)⁻¹ := by
    rw [← MulAut.inv_def, inv_pow]
  rw [hinv, MulAut.inv_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc (φ ^ r) g = (φ ^ r) ((φ ^ r).symm g) := by rw [h]
      _ = g := MulEquiv.apply_symm_apply _ _
  · calc (φ ^ r).symm g = (φ ^ r).symm ((φ ^ r) g) := by rw [h]
      _ = g := MulEquiv.symm_apply_apply _ _

/-- Cycle-type product formula for `Nat.card (MulAction.fixedBy (Group.ESC G F (Fin n)) (φ, σ))`
simplified via character duality when `F` contains a primitive `|G|`-th root of unity. -/
theorem card_fixedBy_esc_eq_prod_fullCycleType_of_exists_isPrimitiveRoot {G F : Type*}
    [CommGroup G] [Fintype G] [Field F]
    (hF : ∃ ω : F, IsPrimitiveRoot ω (Fintype.card G)) {n : ℕ}
    (φ : MulAut G) (σ : Equiv.Perm (Fin n)) :
    Nat.card (MulAction.fixedBy (Group.ESC G F (Fin n)) (φ, σ)) =
      ∏ r ∈ Finset.Icc 1 n,
        (Nat.card {g : G // (φ ^ r) g = g}) ^ (2 * σ.fullCycleType.count r) := by
  rw [card_fixedBy_esc_eq_prod_fullCycleType]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [card_fixedChar_eq_card_fixedElem hF, card_fixedElem_symm_pow, ← sq, pow_mul]

-- Joint non-vacuity check on `G = Multiplicative (ZMod 3)` and `F = ZMod 7` with primitive
-- cube root of unity `2 : ZMod 7`.
example :
    ∃ ω : ZMod 7, IsPrimitiveRoot ω (Fintype.card (Multiplicative (ZMod 3))) := by
  refine ⟨2, ?_⟩
  rw [Fintype.card_multiplicative, ZMod.card, IsPrimitiveRoot.iff_def]
  refine ⟨by decide, fun l hl ↦ ?_⟩
  have hmod : (2 : ZMod 7) ^ (l % 3) = 1 := by
    nth_rw 1 [← Nat.div_add_mod l 3] at hl
    rwa [pow_add, pow_mul, show (2 : ZMod 7) ^ 3 = 1 from by decide, one_pow, one_mul] at hl
  have hlt : l % 3 < 3 := Nat.mod_lt l (by decide)
  rcases h : l % 3 with _ | _ | _ | k
  · exact Nat.dvd_of_mod_eq_zero h
  · rw [h] at hmod; exact absurd hmod (by decide)
  · rw [h] at hmod; exact absurd hmod (by decide)
  · omega

end CommGroup

end Papers.arxiv_math_0612500
