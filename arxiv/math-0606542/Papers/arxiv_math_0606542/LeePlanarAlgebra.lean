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
public import Papers.arxiv_math_0606542.PlanarDiagram

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Abstract Lee Planar Algebras and Section 4 Local Reductions

This module defines the abstract interface `LeePlanarAlgebra R` for any `R`-linear planar algebra
of preadditive categories (over a commutative ring `R` with `2` invertible) carrying:

- planar smoothing objects `obj S` for `S : BoundarySmoothing k`,
- dot involutions `dotBoundary S b` and `dotCircle S i` (`b^2 = 1`, sliding along arcs and
  commuting on distinct components),
- single-crossing saddles `saddle b : obj (crossingSmoothing b) ⟶ obj (crossingSmoothing (!b))`
  satisfying dot-sliding (`dotBoundary_comp_saddle`) and the double-saddle neck-cutting identity
  (`saddle_neck_cutting`, Footnote 3 of Bar-Natan and Morrison), and
- `R`-multilinear functorial planar wiring operations `planarObj D` / `planarMap D` compatible
  with dot-sliding along glued strands and closed circles (`planarMap_dotBoundary`,
  `planarMap_dotCircle`).

From ONLY these axioms and **Lemma 4.1** (`ElementaryAlgebra.lean`: `redProj`, `greenProj`, and
its four identities), this module derives:

1. Complete orthogonal colouring projections `P.coloringProj S c` (`coloringProj_idem`,
   `coloringProj_mul_ne`, `sum_coloringProj`) and their dot eigenvalues
   (`dotBoundary_comp_coloringProj`, `dotCircle_comp_coloringProj`).
2. Vanishing of mixed-colour saddles (`saddle_sandwiched_eq_zero`) via dot-sliding and `r * g = 0`.
3. Invertibility of monochromatic saddles (`mono_saddle_comp_inv`, `monoSaddleIso`) via
   `saddle_neck_cutting` and Lemma 4.1.
4. Horizontal cancellation of mismatched colouring projections
   (`planarMap_coloringProj_eq_zero_of_mismatch`) and global decomposition
   (`planarSmoothMap_coloringProj_eq_sum_global`) via `planarMap_dotBoundary` and
   `planarMap_dotCircle`.
5. Planar algebra lifts to `Karoubi (P.Cat _)`, `Mat_ (P.Cat _)`, and `Mat_ (Karoubi (P.Cat _))`.
-/

public section

namespace Papers.arxiv_math_0606542

open CategoryTheory CategoryTheory.Idempotents Cob1 TauCeti.PDCode

/-! ### `Invertible (2 : End X)` and Lemma 4.1 Applied to Endomorphisms -/

section EndAlgebra

variable (R : Type*) [CommRing R] [Invertible (2 : R)]
variable {C : Type*} [Category C] [Preadditive C] [Linear R C]

/-- In any `R`-linear category with `2` invertible in `R`, `2` is invertible in `End X` via
`⅟2 • 𝟙 X`. -/
@[implicit_reducible]
def endInvertibleTwo (X : C) : Invertible (2 : End X) where
  invOf := End.of ((⅟2 : R) • 𝟙 X)
  invOf_mul_self := by
    apply End.ext
    -- unfold End multiplication and ⅟2 to category composition
    change (2 : End X).asHom ≫ ((⅟2 : R) • 𝟙 X) = 𝟙 X
    have h2 : (2 : End X).asHom = (2 : R) • 𝟙 X := by
      have : (2 : End X) = 1 + 1 := one_add_one_eq_two.symm
      rw [this, show (1 + 1 : End X).asHom = 𝟙 X + 𝟙 X from rfl, ← two_smul R (𝟙 X)]
    rw [h2, Linear.comp_smul, Linear.smul_comp, Category.id_comp, smul_smul, invOf_mul_self,
      one_smul]
  mul_invOf_self := by
    apply End.ext
    -- unfold End multiplication and ⅟2 to category composition
    change ((⅟2 : R) • 𝟙 X) ≫ (2 : End X).asHom = 𝟙 X
    have h2 : (2 : End X).asHom = (2 : R) • 𝟙 X := by
      have : (2 : End X) = 1 + 1 := one_add_one_eq_two.symm
      rw [this, show (1 + 1 : End X).asHom = 𝟙 X + 𝟙 X from rfl, ← two_smul R (𝟙 X)]
    rw [h2, Linear.comp_smul, Linear.smul_comp, Category.id_comp, smul_smul, mul_invOf_self,
      one_smul]

/-- The red (`(1 + d) / 2`) or green (`(1 - d) / 2`) eigenprojection of an endomorphism
`d : X ⟶ X`, defined directly via Lemma 4.1 (`redProj` and `greenProj`) in `End X`. -/
def colorProjOfDot {X : C} (d : X ⟶ X) : Color → (X ⟶ X)
  | .red => (@redProj (End X) _ (endInvertibleTwo R X) (End.of d)).asHom
  | .green => (@greenProj (End X) _ (endInvertibleTwo R X) (End.of d)).asHom

theorem colorProjOfDot_red_eq {X : C} (d : X ⟶ X) :
    colorProjOfDot R d .red = (⅟2 : R) • (𝟙 X + d) := by
  let _ : Invertible (2 : End X) := endInvertibleTwo R X
  -- unfold colorProjOfDot on .red using the local Invertible instance
  change (redProj (End.of d)).asHom = (⅟2 : R) • (𝟙 X + d)
  rw [redProj_def]
  -- unfold End multiplication and ⅟2 in End X to category composition
  change (𝟙 X + d) ≫ ((⅟2 : R) • 𝟙 X) = (⅟2 : R) • (𝟙 X + d)
  rw [Linear.comp_smul, Category.comp_id]

theorem colorProjOfDot_green_eq {X : C} (d : X ⟶ X) :
    colorProjOfDot R d .green = (⅟2 : R) • (𝟙 X - d) := by
  let _ : Invertible (2 : End X) := endInvertibleTwo R X
  -- unfold colorProjOfDot on .green using the local Invertible instance
  change (greenProj (End.of d)).asHom = (⅟2 : R) • (𝟙 X - d)
  rw [greenProj_def]
  -- unfold End multiplication and ⅟2 in End X to category composition
  change (𝟙 X - d) ≫ ((⅟2 : R) • 𝟙 X) = (⅟2 : R) • (𝟙 X - d)
  rw [Linear.comp_smul, Category.comp_id]

theorem colorProjOfDot_comp_self {X : C} {d : X ⟶ X} (hd : d ≫ d = 𝟙 X) (κ : Color) :
    colorProjOfDot R d κ ≫ colorProjOfDot R d κ = colorProjOfDot R d κ := by
  let _ : Invertible (2 : End X) := endInvertibleTwo R X
  have hd' : End.of d * End.of d = 1 := End.ext hd
  cases κ
  · exact congrArg End.asHom (redProj_idem hd')
  · exact congrArg End.asHom (greenProj_idem hd')

theorem colorProjOfDot_comp_ne {X : C} {d : X ⟶ X} (hd : d ≫ d = 𝟙 X) {κ₁ κ₂ : Color}
    (hne : κ₁ ≠ κ₂) :
    colorProjOfDot R d κ₁ ≫ colorProjOfDot R d κ₂ = 0 := by
  let _ : Invertible (2 : End X) := endInvertibleTwo R X
  have hd' : End.of d * End.of d = 1 := End.ext hd
  cases κ₁ <;> cases κ₂
  · exact absurd rfl hne
  · exact congrArg End.asHom (greenProj_mul_redProj hd')
  · exact congrArg End.asHom (redProj_mul_greenProj hd')
  · exact absurd rfl hne

theorem colorProjOfDot_red_add_green {X : C} (d : X ⟶ X) :
    colorProjOfDot R d .red + colorProjOfDot R d .green = 𝟙 X := by
  let _ : Invertible (2 : End X) := endInvertibleTwo R X
  exact congrArg End.asHom (redProj_add_greenProj (End.of d))

theorem dot_comp_colorProjOfDot {X : C} {d : X ⟶ X} (hd : d ≫ d = 𝟙 X) (κ : Color) :
    d ≫ colorProjOfDot R d κ = (κ.sign : R) • colorProjOfDot R d κ := by
  let _ : Invertible (2 : End X) := endInvertibleTwo R X
  have hd' : End.of d * End.of d = 1 := End.ext hd
  cases κ
  · simp only [Color.sign_red, one_smul]
    exact congrArg End.asHom (redProj_mul hd')
  · simp only [Color.sign_green, neg_smul, one_smul]
    exact congrArg End.asHom (greenProj_mul hd')

theorem colorProjOfDot_comp_dot {X : C} {d : X ⟶ X} (hd : d ≫ d = 𝟙 X) (κ : Color) :
    colorProjOfDot R d κ ≫ d = (κ.sign : R) • colorProjOfDot R d κ := by
  let _ : Invertible (2 : End X) := endInvertibleTwo R X
  have hd' : End.of d * End.of d = 1 := End.ext hd
  cases κ
  · simp only [Color.sign_red, one_smul]
    exact congrArg End.asHom (mul_redProj hd')
  · simp only [Color.sign_green, neg_smul, one_smul]
    exact congrArg End.asHom (mul_greenProj hd')

theorem colorProjOfDot_comm {X : C} {d₁ d₂ : X ⟶ X} (hcomm : d₁ ≫ d₂ = d₂ ≫ d₁)
    (κ₁ κ₂ : Color) :
    colorProjOfDot R d₁ κ₁ ≫ colorProjOfDot R d₂ κ₂ =
      colorProjOfDot R d₂ κ₂ ≫ colorProjOfDot R d₁ κ₁ := by
  cases κ₁ <;> cases κ₂ <;>
    simp only [colorProjOfDot_red_eq, colorProjOfDot_green_eq, Linear.smul_comp, Linear.comp_smul,
      Preadditive.add_comp, Preadditive.comp_add, Preadditive.sub_comp, Preadditive.comp_sub,
      smul_add, smul_sub, Category.id_comp, Category.comp_id, hcomm] <;>
    abel

theorem colorProjOfDot_comp_of_dot_comp {X Y : C} {d₁ : X ⟶ X} {d₂ : Y ⟶ Y} {f : X ⟶ Y}
    (hslide : d₁ ≫ f = f ≫ d₂) (κ : Color) :
    colorProjOfDot R d₁ κ ≫ f = f ≫ colorProjOfDot R d₂ κ := by
  cases κ <;>
    simp only [colorProjOfDot_red_eq, colorProjOfDot_green_eq, Linear.smul_comp, Linear.comp_smul,
      Preadditive.add_comp, Preadditive.comp_add, Preadditive.sub_comp, Preadditive.comp_sub,
      Category.id_comp, Category.comp_id, hslide]

/-- Commutative product of a finite family of pairwise-commuting endomorphisms in `X ⟶ X`. -/
def commEndProd {X : C} {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ X))
    (hcomm : ∀ i ∈ s, ∀ j ∈ s, f i ≫ f j = f j ≫ f i) : X ⟶ X :=
  (s.noncommProd (fun i => End.of (f i))
    (fun i hi j hj _ => End.ext (hcomm j (Finset.mem_coe.mp hj) i (Finset.mem_coe.mp hi)))).asHom

omit [Preadditive C] in
theorem commEndProd_empty {X : C} {ι : Type*} (f : ι → (X ⟶ X)) :
    commEndProd (∅ : Finset ι) f (fun _ h => absurd h (Finset.notMem_empty _)) = 𝟙 X :=
  congrArg End.asHom (Finset.noncommProd_empty _ _)

omit [Preadditive C] in
theorem commEndProd_insert {X : C} {ι : Type*} [DecidableEq ι] {a : ι} {s : Finset ι}
    (ha : a ∉ s) (f : ι → (X ⟶ X))
    (hcomm : ∀ i ∈ insert a s, ∀ j ∈ insert a s, f i ≫ f j = f j ≫ f i) :
    commEndProd (insert a s) f hcomm =
      commEndProd s f (fun i hi j hj =>
        hcomm i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)) ≫ f a :=
  congrArg End.asHom (Finset.noncommProd_insert_of_notMem s a (fun i => End.of (f i))
    (fun i hi j hj _ => End.ext (hcomm j (Finset.mem_coe.mp hj) i (Finset.mem_coe.mp hi))) ha)

omit [Preadditive C] in
theorem commEndProd_eq_comp_erase {X : C} {ι : Type*} [DecidableEq ι] {a : ι} {s : Finset ι}
    (ha : a ∈ s) (f : ι → (X ⟶ X))
    (hcomm : ∀ i ∈ s, ∀ j ∈ s, f i ≫ f j = f j ≫ f i) :
    commEndProd s f hcomm =
      commEndProd (s.erase a) f (fun i hi j hj =>
        hcomm i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj)) ≫ f a := by
  have hins : insert a (s.erase a) = s := Finset.insert_erase ha
  have hnot : a ∉ s.erase a := Finset.notMem_erase a s
  have h1 := commEndProd_insert hnot f (by simpa only [hins] using hcomm)
  simpa only [hins] using h1

omit [Preadditive C] in
theorem comp_commEndProd_comm {X : C} {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ X)) (g : X ⟶ X)
    (hcomm : ∀ i ∈ s, ∀ j ∈ s, f i ≫ f j = f j ≫ f i)
    (hg : ∀ i ∈ s, g ≫ f i = f i ≫ g) :
    g ≫ commEndProd s f hcomm = commEndProd s f hcomm ≫ g := by
  classical
  induction s using Finset.induction with
  | empty => rw [commEndProd_empty, Category.comp_id, Category.id_comp]
  | insert a s ha ih =>
    rw [commEndProd_insert ha f hcomm, ← Category.assoc,
      ih (fun i hi j hj => hcomm i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
        (fun i hi => hg i (Finset.mem_insert_of_mem hi)),
      Category.assoc, hg a (Finset.mem_insert_self a s), ← Category.assoc]

omit [Preadditive C] in
theorem commEndProd_map {X : C} {ι ι' : Type*} (s : Finset ι) (e : ι ↪ ι')
    (f : ι' → (X ⟶ X)) (hcomm : ∀ i ∈ s.map e, ∀ j ∈ s.map e, f i ≫ f j = f j ≫ f i) :
    commEndProd (s.map e) f hcomm =
      commEndProd s (fun i => f (e i))
        (fun i hi j hj => hcomm (e i) (Finset.mem_map_of_mem e hi)
          (e j) (Finset.mem_map_of_mem e hj)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [commEndProd_empty]
  | insert a s ha ih =>
    have hnot : e a ∉ s.map e := fun h => by
      rcases Finset.mem_map.mp h with ⟨b, hb, hab⟩
      exact ha (e.injective hab ▸ hb)
    have hmap : (insert a s).map e = insert (e a) (s.map e) := Finset.map_insert e a s
    have h1 := commEndProd_insert hnot f (by simpa only [hmap] using hcomm)
    have h2 : commEndProd ((insert a s).map e) f hcomm =
        commEndProd (s.map e) f (fun i hi j hj =>
          hcomm i (by rw [hmap]; exact Finset.mem_insert_of_mem hi)
            j (by rw [hmap]; exact Finset.mem_insert_of_mem hj)) ≫ f (e a) := by
      simpa only [hmap] using h1
    rw [h2, ih, commEndProd_insert ha]

omit [Preadditive C] in
theorem commEndProd_congr {X : C} {ι : Type*} {s t : Finset ι} (hst : s = t)
    {f g : ι → (X ⟶ X)} (hfg : ∀ i ∈ t, f i = g i)
    (hf : ∀ i ∈ s, ∀ j ∈ s, f i ≫ f j = f j ≫ f i)
    (hg : ∀ i ∈ t, ∀ j ∈ t, g i ≫ g j = g j ≫ g i) :
    commEndProd s f hf = commEndProd t g hg := by
  subst hst
  exact congrArg End.asHom (Finset.noncommProd_congr rfl (fun i hi => End.ext (hfg i hi)) _)

theorem sum_commEndProd_colorProj {X : C} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → (X ⟶ X)) (hcomm : ∀ i j, d i ≫ d j = d j ≫ d i) :
    ∑ c : ι → Color,
      commEndProd (Finset.univ : Finset ι) (fun i => colorProjOfDot R (d i) (c i))
        (fun i _ j _ => colorProjOfDot_comm R (hcomm i j) (c i) (c j)) = 𝟙 X := by
  suffices h : ∀ s : Finset ι,
      ∑ c : {i // i ∈ s} → Color,
        commEndProd s.attach (fun i => colorProjOfDot R (d i.val) (c i))
          (fun i _ j _ => colorProjOfDot_comm R (hcomm i.val j.val) (c i) (c j)) = 𝟙 X by
    have hu := h Finset.univ
    let e : (ι → Color) ≃ ({i : ι // i ∈ (Finset.univ : Finset ι)} → Color) :=
      { toFun := fun c i => c i.val
        invFun := fun c i => c ⟨i, Finset.mem_univ i⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← hu, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun c _ => ?_
    let emb : {i : ι // i ∈ (Finset.univ : Finset ι)} ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
    have hmap : (Finset.univ : Finset ι) = Finset.univ.attach.map emb := by ext i; simp [emb]
    have hc_map : ∀ i ∈ Finset.univ.attach.map emb, ∀ j ∈ Finset.univ.attach.map emb,
        colorProjOfDot R (d i) (c i) ≫ colorProjOfDot R (d j) (c j) =
          colorProjOfDot R (d j) (c j) ≫ colorProjOfDot R (d i) (c i) :=
      fun i _ j _ => colorProjOfDot_comm R (hcomm i j) (c i) (c j)
    exact (commEndProd_congr hmap (fun _ _ => rfl) _ hc_map).trans
      (commEndProd_map Finset.univ.attach emb (fun i => colorProjOfDot R (d i) (c i)) hc_map)
  intro s
  induction s using Finset.induction with
  | empty =>
    have huniq : Unique ({i : ι // i ∈ (∅ : Finset ι)} → Color) :=
      ⟨⟨fun i => absurd i.property (Finset.notMem_empty _)⟩,
       fun f => funext fun i => absurd i.property (Finset.notMem_empty _)⟩
    rw [Finset.univ_unique, Finset.sum_singleton]
    exact commEndProd_empty _
  | insert a s ha ih =>
    let e : (Color × ({i // i ∈ s} → Color)) ≃ ({i // i ∈ insert a s} → Color) :=
      { toFun := fun ⟨κ, c⟩ x =>
          if h : x.val = a then κ
          else c ⟨x.val, (Finset.mem_insert.mp x.property).resolve_left h⟩
        invFun := fun f =>
          (f ⟨a, Finset.mem_insert_self a s⟩,
           fun x => f ⟨x.val, Finset.mem_insert_of_mem x.property⟩)
        left_inv := fun ⟨κ, c⟩ => by
          apply Prod.ext
          · simp
          · funext x
            have hne : x.val ≠ a := fun h => ha (h ▸ x.property)
            simp [hne]
        right_inv := fun f => by
          funext x
          by_cases h : x.val = a
          · simp only [h, ↓reduceDIte]
            congr 1; exact Subtype.ext h.symm
          · simp [h] }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hterm : ∀ (κ : Color) (c : {i // i ∈ s} → Color),
        commEndProd (insert a s).attach
          (fun i => colorProjOfDot R (d i.val) (e (κ, c) i))
          (fun i _ j _ => colorProjOfDot_comm R (hcomm i.val j.val) _ _) =
        commEndProd s.attach
          (fun i => colorProjOfDot R (d i.val) (c i))
          (fun i _ j _ => colorProjOfDot_comm R (hcomm i.val j.val) _ _) ≫
          colorProjOfDot R (d a) κ := by
      intro κ c
      let a' : {i // i ∈ insert a s} := ⟨a, Finset.mem_insert_self a s⟩
      have ha'_mem : a' ∈ (insert a s).attach := Finset.mem_attach _ a'
      rw [commEndProd_eq_comp_erase ha'_mem]
      have ha_val : e (κ, c) a' = κ := by simp [e, a']
      rw [ha_val]
      congr 1
      let emb : {i // i ∈ s} ↪ {i // i ∈ insert a s} :=
        ⟨fun x => ⟨x.val, Finset.mem_insert_of_mem x.property⟩,
         fun x y h => Subtype.ext (congrArg (fun z : {i // i ∈ insert a s} => z.val) h)⟩
      have herase : (insert a s).attach.erase a' = s.attach.map emb := by
        ext ⟨x, hx⟩
        simp only [Finset.mem_erase, Finset.mem_attach, and_true, Finset.mem_map,
          emb, a', ne_eq, Subtype.mk.injEq]
        constructor
        · intro hne
          exact ⟨⟨x, (Finset.mem_insert.mp hx).resolve_left hne⟩, trivial, rfl⟩
        · rintro ⟨⟨y, hy⟩, _, heq⟩
          intro hxa
          have hyx : y = x := congrArg Subtype.val heq
          exact ha (hxa ▸ hyx ▸ hy)
      have hcomm_map : ∀ i ∈ s.attach.map emb, ∀ j ∈ s.attach.map emb,
          colorProjOfDot R (d i.val) (e (κ, c) i) ≫ colorProjOfDot R (d j.val) (e (κ, c) j) =
            colorProjOfDot R (d j.val) (e (κ, c) j) ≫ colorProjOfDot R (d i.val) (e (κ, c) i) :=
        fun i _ j _ => colorProjOfDot_comm R (hcomm i.val j.val) _ _
      refine (commEndProd_congr herase (fun _ _ => rfl) _ hcomm_map).trans ?_
      rw [commEndProd_map]
      refine commEndProd_congr rfl (fun x _ => ?_) _ _
      have hne : x.val ≠ a := fun h => ha (h ▸ x.property)
      -- unfold e and emb on x
      change colorProjOfDot R (d x.val) (if h : x.val = a then κ else c x) = _
      rw [dite_eq_right hne]
    simp_rw [hterm, ← Preadditive.sum_comp, ih, Category.id_comp]
    have huniv : (Finset.univ : Finset Color) = {.red, .green} := rfl
    rw [huniv, Finset.sum_pair (by decide : Color.red ≠ Color.green)]
    exact colorProjOfDot_red_add_green R (d a)

end EndAlgebra

/-! ### The Abstract `LeePlanarAlgebra` Interface -/

universe u v w

/-- An abstract `R`-linear planar algebra of preadditive categories (with `2` invertible in `R`)
satisfying Bar-Natan and Morrison's local Lee relations:

- `dotBoundary` and `dotCircle` are pairwise-commuting involutions (`b^2 = 1`) invariant along
  arcs of a smoothing;
- `saddle b` intertwines dots on the 4 boundary points (`dotBoundary_comp_saddle`) and satisfies
  the double-saddle neck-cutting identity (`saddle_neck_cutting`, Footnote 3 of the paper);
- `planarObj D` / `planarMap D` is an `R`-multilinear planar functor compatible with dot-sliding
  along glued arcs and closed circles (`planarMap_dotBoundary`, `planarMap_dotCircle`).

Every result in `CrossingComplex.lean`, `PlanarComplex.lean`, and Theorem 1.2 in `Main.lean` is
proved universally for any `P : LeePlanarAlgebra R`, with `Cob1` verified as a concrete instance.
-/
structure LeePlanarAlgebra (R : Type u) [CommRing R] [Invertible (2 : R)] where
  /-- The category of smoothings and cobordisms with `2 * k` boundary points. -/
  Cat : ℕ → Type v
  /-- Category structure on `Cat k`. -/
  [instCategory : ∀ k, Category.{w} (Cat k)]
  /-- Preadditive structure on `Cat k`. -/
  [instPreadditive : ∀ k, Preadditive (Cat k)]
  /-- `R`-linear structure on `Cat k`. -/
  [instLinear : ∀ k, Linear R (Cat k)]
  /-- The object of `Cat k` represented by a planar smoothing `S : BoundarySmoothing k`. -/
  obj : ∀ {k : ℕ}, BoundarySmoothing k → Cat k
  /-- Dot endomorphism on the arc incident to boundary point `b`. -/
  dotBoundary : ∀ {k : ℕ} (S : BoundarySmoothing k), Fin (2 * k) → (obj S ⟶ obj S)
  /-- Dot endomorphism on closed circle `i`. -/
  dotCircle : ∀ {k : ℕ} (S : BoundarySmoothing k), Fin S.circles → (obj S ⟶ obj S)
  /-- Single-crossing saddle morphism from `crossingSmoothing b` to `crossingSmoothing (!b)`. -/
  saddle : ∀ (b : Bool), obj (crossingSmoothing b) ⟶ obj (crossingSmoothing (!b))
  /-- Planar horizontal composition on objects. -/
  planarObj : ∀ {k n : ℕ}, PlanarDiagram k n → (Fin n → Cat 2) → Cat k
  /-- On smoothing objects, `planarObj D` is canonically isomorphic to `obj (D.applySmoothing S)`
  (in a skeletal cobordism category this is `Iso.refl _`, while in an embedded cobordism model it
  is the planar-isotopy cylinder). -/
  planarObjIso : ∀ {k n : ℕ} (D : PlanarDiagram k n) (S : Fin n → BoundarySmoothing 2),
    planarObj D (fun i => obj (S i)) ≅ obj (D.applySmoothing S)
  /-- Planar horizontal composition on morphisms. -/
  planarMap : ∀ {k n : ℕ} (D : PlanarDiagram k n) {X Y : Fin n → Cat 2},
    (∀ i, X i ⟶ Y i) → (planarObj D X ⟶ planarObj D Y)
  /-- Dots slide along an arc of a smoothing (`b` and `S.matching b` lie on the same arc). -/
  dotBoundary_matching : ∀ {k : ℕ} (S : BoundarySmoothing k) (b : Fin (2 * k)),
    dotBoundary S (S.matching b) = dotBoundary S b
  /-- Lee relation `b^2 = 1` on boundary arcs. -/
  dotBoundary_sq : ∀ {k : ℕ} (S : BoundarySmoothing k) (b : Fin (2 * k)),
    dotBoundary S b ≫ dotBoundary S b = 𝟙 (obj S)
  /-- Lee relation `b^2 = 1` on closed circles. -/
  dotCircle_sq : ∀ {k : ℕ} (S : BoundarySmoothing k) (i : Fin S.circles),
    dotCircle S i ≫ dotCircle S i = 𝟙 (obj S)
  /-- Dots on boundary arcs commute pairwise. -/
  dotBoundary_comm : ∀ {k : ℕ} (S : BoundarySmoothing k) (b₁ b₂ : Fin (2 * k)),
    dotBoundary S b₁ ≫ dotBoundary S b₂ = dotBoundary S b₂ ≫ dotBoundary S b₁
  /-- Dots on closed circles commute pairwise. -/
  dotCircle_comm : ∀ {k : ℕ} (S : BoundarySmoothing k) (i₁ i₂ : Fin S.circles),
    dotCircle S i₁ ≫ dotCircle S i₂ = dotCircle S i₂ ≫ dotCircle S i₁
  /-- Dots on boundary arcs commute with dots on closed circles. -/
  dotBoundary_dotCircle_comm : ∀ {k : ℕ} (S : BoundarySmoothing k) (b : Fin (2 * k))
    (i : Fin S.circles),
    dotBoundary S b ≫ dotCircle S i = dotCircle S i ≫ dotBoundary S b
  /-- Dots slide through a single-crossing saddle. -/
  dotBoundary_comp_saddle : ∀ (b : Bool) (s : Fin 4),
    dotBoundary (crossingSmoothing b) s ≫ saddle b =
      saddle b ≫ dotBoundary (crossingSmoothing (!b)) s
  /-- Double-saddle neck-cutting identity (Footnote 3 of Bar-Natan and Morrison):
  `saddle b ≫ saddle (!b) = dot_0 + dot_2`. -/
  saddle_neck_cutting : ∀ (b : Bool),
    saddle b ≫ saddle (!b) ≫ eqToHom (congrArg obj (congrArg crossingSmoothing (Bool.not_not b))) =
      dotBoundary (crossingSmoothing b) 0 + dotBoundary (crossingSmoothing b) 2
  /-- Planar functoriality (identities). -/
  planarMap_id : ∀ {k n : ℕ} (D : PlanarDiagram k n) (X : Fin n → Cat 2),
    planarMap D (fun i => 𝟙 (X i)) = 𝟙 (planarObj D X)
  /-- Planar functoriality (composition). -/
  planarMap_comp : ∀ {k n : ℕ} (D : PlanarDiagram k n) {X Y Z : Fin n → Cat 2}
    (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i),
    planarMap D (fun i => f i ≫ g i) = planarMap D f ≫ planarMap D g
  /-- Planar multilinearity (zero in slot `j`). -/
  planarMap_zero : ∀ {k n : ℕ} (D : PlanarDiagram k n) {X Y : Fin n → Cat 2} (j : Fin n)
    (f : ∀ i, X i ⟶ Y i), f j = 0 → planarMap D f = 0
  /-- Planar multilinearity (addition in slot `j`). -/
  planarMap_add_update : ∀ {k n : ℕ} (D : PlanarDiagram k n) {X Y : Fin n → Cat 2} (j : Fin n)
    (f : ∀ i, X i ⟶ Y i) (g₁ g₂ : X j ⟶ Y j),
    planarMap D (Function.update f j (g₁ + g₂)) =
      planarMap D (Function.update f j g₁) + planarMap D (Function.update f j g₂)
  /-- Planar multilinearity (scalar multiplication in slot `j`). -/
  planarMap_smul_update : ∀ {k n : ℕ} (D : PlanarDiagram k n) {X Y : Fin n → Cat 2} (j : Fin n)
    (f : ∀ i, X i ⟶ Y i) (r : R) (g : X j ⟶ Y j),
    planarMap D (Function.update f j (r • g)) =
      r • planarMap D (Function.update f j g)
  /-- Dot-sliding from input disk slot `(i, s)` to its target component in `D.applySmoothing S`. -/
  planarMap_dotBoundary : ∀ {k n : ℕ} (D : PlanarDiagram k n) (S : Fin n → BoundarySmoothing 2)
    (i : Fin n) (s : Fin 4),
    (planarObjIso D S).inv ≫
      planarMap D (Function.update (fun j => 𝟙 (obj (S j))) i (dotBoundary (S i) s)) ≫
      (planarObjIso D S).hom =
    match D.dotTarget S (.inr (i, s)) with
    | .inl b => dotBoundary (D.applySmoothing S) b
    | .inr r => dotCircle (D.applySmoothing S) r
  /-- Dot-sliding from closed circle `(i, r)` of input disk `i` to its target circle in
  `D.applySmoothing S`. -/
  planarMap_dotCircle : ∀ {k n : ℕ} (D : PlanarDiagram k n) (S : Fin n → BoundarySmoothing 2)
    (i : Fin n) (r : Fin (S i).circles),
    (planarObjIso D S).inv ≫
      planarMap D (Function.update (fun j => 𝟙 (obj (S j))) i (dotCircle (S i) r)) ≫
      (planarObjIso D S).hom =
    dotCircle (D.applySmoothing S) (D.inputCircleTarget S i r)

attribute [instance] LeePlanarAlgebra.instCategory LeePlanarAlgebra.instPreadditive
  LeePlanarAlgebra.instLinear

namespace LeePlanarAlgebra

variable {R : Type u} [CommRing R] [Invertible (2 : R)]
variable (P : LeePlanarAlgebra.{u, v, w} R)

/-! ### Colouring Projections via Lemma 4.1 -/

/-- The index type of independent components of `S : BoundarySmoothing k`: even boundary points
(one per arc) plus closed circles. -/
abbrev CompIdx {k : ℕ} (S : BoundarySmoothing k) : Type :=
  {b : Fin (2 * k) // boundaryParity b = false} ⊕ Fin S.circles

/-- The dot endomorphism on component `x : CompIdx S`. -/
def compDot {k : ℕ} (S : BoundarySmoothing k) : CompIdx S → (P.obj S ⟶ P.obj S)
  | .inl b => P.dotBoundary S b.val
  | .inr i => P.dotCircle S i

theorem compDot_sq {k : ℕ} (S : BoundarySmoothing k) (x : CompIdx S) :
    P.compDot S x ≫ P.compDot S x = 𝟙 (P.obj S) := by
  rcases x with b | i
  · exact P.dotBoundary_sq S b.val
  · exact P.dotCircle_sq S i

theorem compDot_comm {k : ℕ} (S : BoundarySmoothing k) (x y : CompIdx S) :
    P.compDot S x ≫ P.compDot S y = P.compDot S y ≫ P.compDot S x := by
  rcases x with b₁ | i₁ <;> rcases y with b₂ | i₂
  · exact P.dotBoundary_comm S b₁.val b₂.val
  · exact P.dotBoundary_dotCircle_comm S b₁.val i₂
  · exact (P.dotBoundary_dotCircle_comm S b₂.val i₁).symm
  · exact P.dotCircle_comm S i₁ i₂

/-- Bijection between `S.Coloring` and arbitrary colour assignments `CompIdx S → Color`. -/
def coloringEquivCompFun {k : ℕ} (S : BoundarySmoothing k) :
    S.Coloring ≃ (CompIdx S → Color) where
  toFun c
    | .inl b => c.bd b.val
    | .inr i => c.circ i
  invFun f :=
    { bd := fun b =>
        if hp : boundaryParity b = false then f (.inl ⟨b, hp⟩)
        else f (.inl ⟨S.matching b, by
          rw [S.matching_parity]; cases h : boundaryParity b <;> simp_all⟩)
      hbd := fun b => by
        dsimp only
        by_cases hp : boundaryParity b = false
        · have hpm : boundaryParity (S.matching b) ≠ false := by
            rw [S.matching_parity, hp]; decide
          rw [dite_eq_right hpm, dite_eq_left hp]
          congr 2; exact Subtype.ext (S.matching_matching b)
        · have hpt : boundaryParity b = true := by cases h : boundaryParity b <;> simp_all
          have hpm : boundaryParity (S.matching b) = false := by
            rw [S.matching_parity, hpt]; rfl
          rw [dite_eq_left hpm, dite_eq_right hp]
      circ := fun i => f (.inr i) }
  left_inv c := by
    ext b
    · dsimp only
      by_cases hp : boundaryParity b = false
      · simp [hp]
      · rw [dite_eq_right hp]; exact c.hbd b
    · rfl
  right_inv f := by
    funext x
    rcases x with ⟨b, hp⟩ | i
    · dsimp only; rw [dite_eq_left hp]
    · rfl

/-- The colouring projection `P.coloringProj S c : P.obj S ⟶ P.obj S`, defined as the commuting
product of the Lemma 4.1 eigenprojections `redProj` / `greenProj` over every arc and closed circle
of `S`. -/
def coloringProj {k : ℕ} (S : BoundarySmoothing k) (c : S.Coloring) : P.obj S ⟶ P.obj S :=
  commEndProd (Finset.univ : Finset (CompIdx S))
    (fun x => colorProjOfDot R (P.compDot S x) (coloringEquivCompFun S c x))
    (fun x _ y _ => colorProjOfDot_comm R (P.compDot_comm S x y) _ _)

/-- Resolution of the identity `∑ c, P.coloringProj S c = 𝟙 (P.obj S)`, derived from Lemma 4.1(2)
`r + g = 1`. -/
theorem sum_coloringProj {k : ℕ} (S : BoundarySmoothing k) :
    ∑ c : S.Coloring, P.coloringProj S c = 𝟙 (P.obj S) := by
  unfold coloringProj
  rw [← Equiv.sum_comp (coloringEquivCompFun S).symm]
  simpa only [Equiv.apply_symm_apply] using
    sum_commEndProd_colorProj R (P.compDot S) (P.compDot_comm S)

theorem colorProjOfDot_compDot_comp_coloringProj {k : ℕ} (S : BoundarySmoothing k)
    (c : S.Coloring) (x : CompIdx S) (κ : Color) :
    colorProjOfDot R (P.compDot S x) κ ≫ P.coloringProj S c =
      if κ = coloringEquivCompFun S c x then P.coloringProj S c else 0 := by
  unfold coloringProj
  rw [commEndProd_eq_comp_erase (Finset.mem_univ x), ← Category.assoc,
    comp_commEndProd_comm _ _ _ _ (fun y _ => colorProjOfDot_comm R (P.compDot_comm S x y) _ _),
    Category.assoc]
  by_cases hκ : κ = coloringEquivCompFun S c x
  · subst hκ
    rw [colorProjOfDot_comp_self R (P.compDot_sq S x), ite_eq_left rfl,
      ← commEndProd_eq_comp_erase (Finset.mem_univ x)]
  · rw [colorProjOfDot_comp_ne R (P.compDot_sq S x) hκ, Limits.comp_zero, ite_eq_right hκ]

theorem coloringProj_comp_colorProjOfDot_compDot {k : ℕ} (S : BoundarySmoothing k)
    (c : S.Coloring) (x : CompIdx S) (κ : Color) :
    P.coloringProj S c ≫ colorProjOfDot R (P.compDot S x) κ =
      if κ = coloringEquivCompFun S c x then P.coloringProj S c else 0 := by
  have hcomm : colorProjOfDot R (P.compDot S x) κ ≫ P.coloringProj S c =
      P.coloringProj S c ≫ colorProjOfDot R (P.compDot S x) κ :=
    comp_commEndProd_comm _ _ _ _
      (fun y _ => colorProjOfDot_comm R (P.compDot_comm S x y) _ _)
  rw [← hcomm]
  exact P.colorProjOfDot_compDot_comp_coloringProj S c x κ

theorem colorProjOfDot_dotBoundary_comp_coloringProj {k : ℕ} (S : BoundarySmoothing k)
    (c : S.Coloring) (b : Fin (2 * k)) (κ : Color) :
    colorProjOfDot R (P.dotBoundary S b) κ ≫ P.coloringProj S c =
      if κ = c.bd b then P.coloringProj S c else 0 := by
  by_cases hp : boundaryParity b = false
  · exact P.colorProjOfDot_compDot_comp_coloringProj S c (.inl ⟨b, hp⟩) κ
  · have hpm : boundaryParity (S.matching b) = false := by
      rw [S.matching_parity]; cases h : boundaryParity b <;> simp_all
    rw [← P.dotBoundary_matching S b, ← c.hbd b]
    exact P.colorProjOfDot_compDot_comp_coloringProj S c (.inl ⟨S.matching b, hpm⟩) κ

theorem coloringProj_comp_colorProjOfDot_dotBoundary {k : ℕ} (S : BoundarySmoothing k)
    (c : S.Coloring) (b : Fin (2 * k)) (κ : Color) :
    P.coloringProj S c ≫ colorProjOfDot R (P.dotBoundary S b) κ =
      if κ = c.bd b then P.coloringProj S c else 0 := by
  by_cases hp : boundaryParity b = false
  · exact P.coloringProj_comp_colorProjOfDot_compDot S c (.inl ⟨b, hp⟩) κ
  · have hpm : boundaryParity (S.matching b) = false := by
      rw [S.matching_parity]; cases h : boundaryParity b <;> simp_all
    rw [← P.dotBoundary_matching S b, ← c.hbd b]
    exact P.coloringProj_comp_colorProjOfDot_compDot S c (.inl ⟨S.matching b, hpm⟩) κ

theorem colorProjOfDot_dotCircle_comp_coloringProj {k : ℕ} (S : BoundarySmoothing k)
    (c : S.Coloring) (i : Fin S.circles) (κ : Color) :
    colorProjOfDot R (P.dotCircle S i) κ ≫ P.coloringProj S c =
      if κ = c.circ i then P.coloringProj S c else 0 :=
  P.colorProjOfDot_compDot_comp_coloringProj S c (.inr i) κ

theorem coloringProj_comp_colorProjOfDot_dotCircle {k : ℕ} (S : BoundarySmoothing k)
    (c : S.Coloring) (i : Fin S.circles) (κ : Color) :
    P.coloringProj S c ≫ colorProjOfDot R (P.dotCircle S i) κ =
      if κ = c.circ i then P.coloringProj S c else 0 :=
  P.coloringProj_comp_colorProjOfDot_compDot S c (.inr i) κ

/-- Dot eigenvalue on a boundary arc:
`dotBoundary S b ≫ coloringProj S c = (c.bd b).sign • coloringProj S c`. -/
theorem dotBoundary_comp_coloringProj {k : ℕ} (S : BoundarySmoothing k)
    (c : S.Coloring) (b : Fin (2 * k)) :
    P.dotBoundary S b ≫ P.coloringProj S c = ((c.bd b).sign : R) • P.coloringProj S c := by
  have h1 : P.coloringProj S c =
      colorProjOfDot R (P.dotBoundary S b) (c.bd b) ≫ P.coloringProj S c := by
    rw [P.colorProjOfDot_dotBoundary_comp_coloringProj, ite_eq_left rfl]
  conv_lhs => rw [h1]
  rw [← Category.assoc, dot_comp_colorProjOfDot R (P.dotBoundary_sq S b),
    Linear.smul_comp, ← h1]

theorem coloringProj_comp_dotBoundary {k : ℕ} (S : BoundarySmoothing k)
    (c : S.Coloring) (b : Fin (2 * k)) :
    P.coloringProj S c ≫ P.dotBoundary S b = ((c.bd b).sign : R) • P.coloringProj S c := by
  have h1 : P.coloringProj S c =
      P.coloringProj S c ≫ colorProjOfDot R (P.dotBoundary S b) (c.bd b) := by
    rw [P.coloringProj_comp_colorProjOfDot_dotBoundary, ite_eq_left rfl]
  conv_lhs => rw [h1]
  rw [Category.assoc, colorProjOfDot_comp_dot R (P.dotBoundary_sq S b),
    Linear.comp_smul, ← h1]

/-- Dot eigenvalue on a closed circle:
`dotCircle S i ≫ coloringProj S c = (c.circ i).sign • coloringProj S c`. -/
theorem dotCircle_comp_coloringProj {k : ℕ} (S : BoundarySmoothing k)
    (c : S.Coloring) (i : Fin S.circles) :
    P.dotCircle S i ≫ P.coloringProj S c = ((c.circ i).sign : R) • P.coloringProj S c := by
  have h1 : P.coloringProj S c =
      colorProjOfDot R (P.dotCircle S i) (c.circ i) ≫ P.coloringProj S c := by
    rw [P.colorProjOfDot_dotCircle_comp_coloringProj, ite_eq_left rfl]
  conv_lhs => rw [h1]
  rw [← Category.assoc, dot_comp_colorProjOfDot R (P.dotCircle_sq S i),
    Linear.smul_comp, ← h1]

/-- Idempotence of `P.coloringProj S c` (`IsProjection`), derived from Lemma 4.1(1). -/
theorem coloringProj_idem {k : ℕ} (S : BoundarySmoothing k) (c : S.Coloring) :
    IsProjection (P.coloringProj S c) := by
  have h : ∀ (s : Finset (CompIdx S)),
      commEndProd s (fun x => colorProjOfDot R (P.compDot S x)
          (coloringEquivCompFun S c x))
        (fun x _ y _ => colorProjOfDot_comm R (P.compDot_comm S x y) _ _) ≫
        P.coloringProj S c = P.coloringProj S c := by
    intro s
    induction s using Finset.induction with
    | empty => rw [commEndProd_empty, Category.id_comp]
    | insert a s ha ih =>
      rw [commEndProd_insert ha, Category.assoc, P.colorProjOfDot_compDot_comp_coloringProj,
        ite_eq_left rfl, ih]
  exact h Finset.univ

/-- Orthogonality of distinct colouring projections, derived from Lemma 4.1(3) (`r * g = 0`). -/
theorem coloringProj_mul_ne {k : ℕ} (S : BoundarySmoothing k) {c c' : S.Coloring} (hne : c ≠ c') :
    P.coloringProj S c ≫ P.coloringProj S c' = 0 := by
  have hne_f : coloringEquivCompFun S c ≠ coloringEquivCompFun S c' :=
    fun h => hne ((coloringEquivCompFun S).injective h)
  obtain ⟨x, hx⟩ : ∃ x : CompIdx S, coloringEquivCompFun S c x ≠ coloringEquivCompFun S c' x := by
    by_contra hall; push Not at hall; exact hne_f (funext hall)
  have h1 : P.coloringProj S c =
      P.coloringProj S c ≫
        colorProjOfDot R (P.compDot S x) (coloringEquivCompFun S c x) := by
    rw [P.coloringProj_comp_colorProjOfDot_compDot, ite_eq_left rfl]
  rw [h1, Category.assoc, P.colorProjOfDot_compDot_comp_coloringProj, ite_eq_right hx,
    Limits.comp_zero]

/-! ### Saddle Vanishing and Monochromatic Invertibility (Section 4 & Footnote 3) -/

/-- Any saddle sandwiched between colourings `c₁` and `c₂` vanishes unless both equal the same
monochromatic colouring `monoColoring _ κ`. Proved directly from dot-sliding across the saddle
and Lemma 4.1 (`r * g = 0`). -/
theorem saddle_sandwiched_eq_zero (b : Bool)
    (c₁ : (crossingSmoothing b).Coloring) (c₂ : (crossingSmoothing (!b)).Coloring)
    (h : ¬ ∃ κ : Color, c₁ = monoColoring b κ ∧ c₂ = monoColoring (!b) κ) :
    P.coloringProj (crossingSmoothing b) c₁ ≫ P.saddle b ≫
      P.coloringProj (crossingSmoothing (!b)) c₂ = 0 := by
  obtain ⟨s, hs⟩ : ∃ s : Fin 4, c₁.bd s ≠ c₂.bd s := by
    by_contra hall
    push Not at hall
    apply h
    refine ⟨c₁.bd 0, ?_, ?_⟩
    · have hconst : ∀ s : Fin 4, c₁.bd s = c₁.bd 0 := by
        have h0 : c₁.bd (slotSmoothing b 0) = c₁.bd 0 := c₁.hbd 0
        have h1 : c₁.bd (slotSmoothing (!b) 0) = c₁.bd 0 := by
          rw [hall (slotSmoothing (!b) 0), c₂.hbd 0, ← hall 0]
        have h2 : c₁.bd (slotSmoothing b (slotSmoothing (!b) 0)) =
            c₁.bd (slotSmoothing (!b) 0) :=
          c₁.hbd (slotSmoothing (!b) 0)
        cases b <;> simp only [Bool.not_false, Bool.not_true, slotSmoothing_false,
          slotSmoothing_true, Equiv.Perm.mul_apply, Equiv.swap_apply_def] at h0 h1 h2 <;>
          intro s <;> fin_cases s <;> simp_all
      ext s
      · rw [Cob1.monoColoring_bd]; exact hconst s
      · exact Fin.elim0 s
    · have hconst : ∀ s : Fin 4, c₂.bd s = c₁.bd 0 := by
        have h0 : c₁.bd (slotSmoothing b 0) = c₁.bd 0 := c₁.hbd 0
        have h1 : c₁.bd (slotSmoothing (!b) 0) = c₁.bd 0 := by
          rw [hall (slotSmoothing (!b) 0), c₂.hbd 0, ← hall 0]
        have h2 : c₁.bd (slotSmoothing b (slotSmoothing (!b) 0)) =
            c₁.bd (slotSmoothing (!b) 0) :=
          c₁.hbd (slotSmoothing (!b) 0)
        cases b <;> simp only [Bool.not_false, Bool.not_true, slotSmoothing_false,
          slotSmoothing_true, Equiv.Perm.mul_apply, Equiv.swap_apply_def] at h0 h1 h2 <;>
          intro s <;> rw [← hall s] <;> fin_cases s <;> simp_all
      ext s
      · rw [Cob1.monoColoring_bd]; exact hconst s
      · exact Fin.elim0 s
  have hleft : P.coloringProj (crossingSmoothing b) c₁ =
      P.coloringProj (crossingSmoothing b) c₁ ≫
        colorProjOfDot R (P.dotBoundary (crossingSmoothing b) s) (c₁.bd s) := by
    rw [P.coloringProj_comp_colorProjOfDot_dotBoundary, ite_eq_left rfl]
  calc P.coloringProj (crossingSmoothing b) c₁ ≫ P.saddle b ≫
        P.coloringProj (crossingSmoothing (!b)) c₂
      = (P.coloringProj (crossingSmoothing b) c₁ ≫
          colorProjOfDot R (P.dotBoundary (crossingSmoothing b) s) (c₁.bd s)) ≫
        P.saddle b ≫ P.coloringProj (crossingSmoothing (!b)) c₂ := by rw [← hleft]
    _ = P.coloringProj (crossingSmoothing b) c₁ ≫
        (colorProjOfDot R (P.dotBoundary (crossingSmoothing b) s) (c₁.bd s) ≫
          P.saddle b) ≫ P.coloringProj (crossingSmoothing (!b)) c₂ := by
        simp only [Category.assoc]
    _ = P.coloringProj (crossingSmoothing b) c₁ ≫
        (P.saddle b ≫
          colorProjOfDot R (P.dotBoundary (crossingSmoothing (!b)) s) (c₁.bd s)) ≫
        P.coloringProj (crossingSmoothing (!b)) c₂ := by
        rw [colorProjOfDot_comp_of_dot_comp R (P.dotBoundary_comp_saddle b s)]
    _ = P.coloringProj (crossingSmoothing b) c₁ ≫ P.saddle b ≫
        (colorProjOfDot R (P.dotBoundary (crossingSmoothing (!b)) s) (c₁.bd s) ≫
          P.coloringProj (crossingSmoothing (!b)) c₂) := by
        simp only [Category.assoc]
    _ = 0 := by
        rw [P.colorProjOfDot_dotBoundary_comp_coloringProj, ite_eq_right hs,
          Limits.comp_zero, Limits.comp_zero]

/-- On the monochromatic projection `monoColoring b κ`, the saddle lands automatically inside
`monoColoring (!b) κ`. -/
theorem mono_coloringProj_comp_saddle (b : Bool) (κ : Color) :
    P.coloringProj (crossingSmoothing b) (monoColoring b κ) ≫ P.saddle b ≫
      P.coloringProj (crossingSmoothing (!b)) (monoColoring (!b) κ) =
    P.coloringProj (crossingSmoothing b) (monoColoring b κ) ≫ P.saddle b := by
  conv_rhs => rw [← Category.comp_id (P.saddle b), ← P.sum_coloringProj (crossingSmoothing (!b)),
    Preadditive.comp_sum, Preadditive.comp_sum]
  symm
  refine Finset.sum_eq_single (monoColoring (!b) κ) ?_ (fun h => absurd (Finset.mem_univ _) h)
  intro c₂ _ hne
  exact P.saddle_sandwiched_eq_zero b (monoColoring b κ) c₂ (by
    rintro ⟨κ', h1, h2⟩
    have hκ : κ' = κ := by
      have := congrFun (congrArg BoundarySmoothing.Coloring.bd h1) 0
      simpa only [monoColoring_bd] using this.symm
    subst hκ
    exact hne h2)

/-- Invertibility of the monochromatic saddle (Section 4 & Footnote 3 of Bar-Natan and Morrison):
derived directly from `saddle_neck_cutting` (`saddle b ≫ saddle (!b) = dot_0 + dot_2`) and
Lemma 4.1 (`dot ≫ r = r`, `dot ≫ g = -g`). -/
theorem mono_saddle_comp_inv (b : Bool) (κ : Color) :
    (P.coloringProj (crossingSmoothing b) (monoColoring b κ) ≫ P.saddle b) ≫
      ((⅟2 * κ.sign : R) •
        (P.coloringProj (crossingSmoothing (!b)) (monoColoring (!b) κ) ≫
          P.saddle (!b) ≫
          eqToHom (congrArg P.obj (congrArg crossingSmoothing (Bool.not_not b))))) =
      P.coloringProj (crossingSmoothing b) (monoColoring b κ) := by
  rw [Linear.comp_smul, ← Category.assoc, Category.assoc (P.coloringProj _ _),
    P.mono_coloringProj_comp_saddle b κ, Category.assoc, P.saddle_neck_cutting b,
    Preadditive.comp_add, P.coloringProj_comp_dotBoundary, P.coloringProj_comp_dotBoundary]
  simp only [monoColoring_bd, ← add_smul, smul_smul]
  have hcoef : (⅟2 * κ.sign : R) * (κ.sign + κ.sign) = 1 := by
    calc (⅟2 * κ.sign : R) * (κ.sign + κ.sign)
        = (⅟2 * 2) * (κ.sign * κ.sign) := by ring
      _ = 1 := by rw [invOf_mul_self, Color.sign_mul_sign, mul_one]
  rw [hcoef, one_smul]

/-- The `Karoubi (P.Cat k)` object corresponding to a colouring `c` of a smoothing `S`. -/
def karoubiObj {k : ℕ} (S : BoundarySmoothing k) (c : S.Coloring) : Karoubi (P.Cat k) :=
  karoubiImage (P.coloringProj S c) (P.coloringProj_idem S c)

/-- The `Karoubi (P.Cat 2)` object corresponding to a colouring of `crossingSmoothing b`. -/
abbrev crossingKaroubiObj (b : Bool) (c : (crossingSmoothing b).Coloring) : Karoubi (P.Cat 2) :=
  P.karoubiObj (crossingSmoothing b) c

/-- In `Karoubi (P.Cat 2)`, the monochromatic saddle between `monoColoring b κ` and
`monoColoring (!b) κ` is an isomorphism, with explicit inverse `(⅟2 * κ.sign) • saddle (!b)`. -/
def monoSaddleIso (b : Bool) (κ : Color) :
    P.crossingKaroubiObj b (monoColoring b κ) ≅
      P.crossingKaroubiObj (!b) (monoColoring (!b) κ) where
  hom :=
    ⟨P.coloringProj (crossingSmoothing b) (monoColoring b κ) ≫
        P.saddle b ≫
        P.coloringProj (crossingSmoothing (!b)) (monoColoring (!b) κ),
      by
        dsimp only [crossingKaroubiObj, karoubiObj]
        rw [← Category.assoc, ← Category.assoc, P.coloringProj_idem, Category.assoc, Category.assoc,
          P.coloringProj_idem]⟩
  inv :=
    ⟨(⅟2 * κ.sign : R) •
        (P.coloringProj (crossingSmoothing (!b)) (monoColoring (!b) κ) ≫
          P.saddle (!b) ≫
          eqToHom (congrArg P.obj (congrArg crossingSmoothing (Bool.not_not b))) ≫
          P.coloringProj (crossingSmoothing b) (monoColoring b κ)),
      by
        dsimp only [crossingKaroubiObj, karoubiObj]
        rw [Linear.smul_comp, Linear.comp_smul]
        congr 1
        rw [← Category.assoc, ← Category.assoc, P.coloringProj_idem, Category.assoc, Category.assoc,
          Category.assoc, P.coloringProj_idem]⟩
  hom_inv_id := by
    apply Karoubi.hom_ext
    simp only [Karoubi.comp_f, Karoubi.id_f, crossingKaroubiObj, karoubiObj]
    rw [Linear.comp_smul]
    have h1 := P.mono_saddle_comp_inv b κ
    have hcomm :
        (P.coloringProj (crossingSmoothing b) (monoColoring b κ) ≫
          P.saddle b ≫
          P.coloringProj (crossingSmoothing (!b)) (monoColoring (!b) κ)) ≫
          (P.coloringProj (crossingSmoothing (!b)) (monoColoring (!b) κ) ≫
          P.saddle (!b) ≫
          eqToHom (congrArg P.obj (congrArg crossingSmoothing (Bool.not_not b))) ≫
          P.coloringProj (crossingSmoothing b) (monoColoring b κ)) =
        ((P.coloringProj (crossingSmoothing b) (monoColoring b κ) ≫ P.saddle b) ≫
          (P.coloringProj (crossingSmoothing (!b)) (monoColoring (!b) κ) ≫
          P.saddle (!b) ≫
          eqToHom (congrArg P.obj (congrArg crossingSmoothing (Bool.not_not b))))) ≫
          P.coloringProj (crossingSmoothing b) (monoColoring b κ) := by
      simp only [Category.assoc]
      congr 2
      rw [← Category.assoc (P.coloringProj (crossingSmoothing (!b)) _), P.coloringProj_idem]
    rw [hcomm, ← Linear.smul_comp, ← Linear.comp_smul, h1, P.coloringProj_idem]
  inv_hom_id := by
    apply Karoubi.hom_ext
    simp only [Karoubi.comp_f, Karoubi.id_f, crossingKaroubiObj, karoubiObj]
    rw [Linear.smul_comp]
    have h1 := P.mono_saddle_comp_inv (!b) κ
    have hcomm :
        (P.coloringProj (crossingSmoothing (!b)) (monoColoring (!b) κ) ≫
          P.saddle (!b) ≫
          eqToHom (congrArg P.obj (congrArg crossingSmoothing (Bool.not_not b))) ≫
          P.coloringProj (crossingSmoothing b) (monoColoring b κ)) ≫
          (P.coloringProj (crossingSmoothing b) (monoColoring b κ) ≫
          P.saddle b ≫
          P.coloringProj (crossingSmoothing (!b)) (monoColoring (!b) κ)) =
        ((P.coloringProj (crossingSmoothing (!b)) (monoColoring (!b) κ) ≫ P.saddle (!b)) ≫
          (P.coloringProj (crossingSmoothing (!!b)) (monoColoring (!!b) κ) ≫
          P.saddle (!!b) ≫
          eqToHom (congrArg P.obj (congrArg crossingSmoothing (Bool.not_not (!b)))))) ≫
          P.coloringProj (crossingSmoothing (!b)) (monoColoring (!b) κ) := by
      cases b
      · -- reduce !false and !!false on the right-hand side
        change _ = ((P.coloringProj (crossingSmoothing true) (monoColoring true κ) ≫
            P.saddle true) ≫
            (P.coloringProj (crossingSmoothing false) (monoColoring false κ) ≫
            P.saddle false ≫ 𝟙 (P.obj (crossingSmoothing true)))) ≫
            P.coloringProj (crossingSmoothing true) (monoColoring true κ)
        simp only [eqToHom_refl, Category.id_comp, Category.assoc]
        congr 2
        rw [← Category.assoc (P.coloringProj (crossingSmoothing false) _), P.coloringProj_idem]
        congr 2
        exact (Category.id_comp _).symm
      · -- reduce !true and !!true on the right-hand side
        change _ = ((P.coloringProj (crossingSmoothing false) (monoColoring false κ) ≫
            P.saddle false) ≫
            (P.coloringProj (crossingSmoothing true) (monoColoring true κ) ≫
            P.saddle true ≫ 𝟙 (P.obj (crossingSmoothing false)))) ≫
            P.coloringProj (crossingSmoothing false) (monoColoring false κ)
        simp only [eqToHom_refl, Category.id_comp, Category.assoc]
        congr 2
        rw [← Category.assoc (P.coloringProj (crossingSmoothing true) _), P.coloringProj_idem]
        congr 2
        exact (Category.id_comp _).symm
    rw [hcomm, ← Linear.smul_comp, ← Linear.comp_smul, h1, P.coloringProj_idem]

/-! ### Planar Horizontal Gluing of Colouring Projections via Dot-Sliding -/

section PlanarGluing

variable {k n : ℕ} (D : PlanarDiagram k n)

/-- Planar composition on smoothing objects, conjugated to land in `P.obj (D.applySmoothing S)`. -/
noncomputable def planarSmoothMap {S S' : Fin n → BoundarySmoothing 2}
    (f : ∀ i, P.obj (S i) ⟶ P.obj (S' i)) :
    P.obj (D.applySmoothing S) ⟶ P.obj (D.applySmoothing S') :=
  (P.planarObjIso D S).inv ≫ P.planarMap D f ≫ (P.planarObjIso D S').hom

theorem planarSmoothMap_def {S S' : Fin n → BoundarySmoothing 2}
    (f : ∀ i, P.obj (S i) ⟶ P.obj (S' i)) :
    P.planarSmoothMap D f =
      (P.planarObjIso D S).inv ≫ P.planarMap D f ≫ (P.planarObjIso D S').hom := by
  rfl

theorem planarSmoothMap_id (S : Fin n → BoundarySmoothing 2) :
    P.planarSmoothMap D (fun i => 𝟙 (P.obj (S i))) = 𝟙 (P.obj (D.applySmoothing S)) := by
  simp [planarSmoothMap, P.planarMap_id]

theorem planarSmoothMap_comp {S₁ S₂ S₃ : Fin n → BoundarySmoothing 2}
    (f : ∀ i, P.obj (S₁ i) ⟶ P.obj (S₂ i)) (g : ∀ i, P.obj (S₂ i) ⟶ P.obj (S₃ i)) :
    P.planarSmoothMap D (fun i => f i ≫ g i) =
      P.planarSmoothMap D f ≫ P.planarSmoothMap D g := by
  simp [planarSmoothMap, P.planarMap_comp]

theorem planarSmoothMap_add_update {S S' : Fin n → BoundarySmoothing 2} (j : Fin n)
    (f : ∀ i, P.obj (S i) ⟶ P.obj (S' i)) (g₁ g₂ : P.obj (S j) ⟶ P.obj (S' j)) :
    P.planarSmoothMap D (Function.update f j (g₁ + g₂)) =
      P.planarSmoothMap D (Function.update f j g₁) +
        P.planarSmoothMap D (Function.update f j g₂) := by
  simp [planarSmoothMap, P.planarMap_add_update]

theorem planarSmoothMap_smul_update {S S' : Fin n → BoundarySmoothing 2} (j : Fin n)
    (f : ∀ i, P.obj (S i) ⟶ P.obj (S' i)) (r : R) (g : P.obj (S j) ⟶ P.obj (S' j)) :
    P.planarSmoothMap D (Function.update f j (r • g)) =
      r • P.planarSmoothMap D (Function.update f j g) := by
  simp [planarSmoothMap, P.planarMap_smul_update]

theorem planarSmoothMap_sub_update {S S' : Fin n → BoundarySmoothing 2} (j : Fin n)
    (f : ∀ i, P.obj (S i) ⟶ P.obj (S' i)) (g₁ g₂ : P.obj (S j) ⟶ P.obj (S' j)) :
    P.planarSmoothMap D (Function.update f j (g₁ - g₂)) =
      P.planarSmoothMap D (Function.update f j g₁) -
        P.planarSmoothMap D (Function.update f j g₂) := by
  rw [sub_eq_add_neg, ← neg_one_smul R g₂, P.planarSmoothMap_add_update,
    P.planarSmoothMap_smul_update, neg_one_smul, ← sub_eq_add_neg]

/-- Dot endomorphism on the target component of `h : HalfEdge k n` in `D.applySmoothing S`. -/
noncomputable def dotAtTarget (S : Fin n → BoundarySmoothing 2) (h : HalfEdge k n) :
    P.obj (D.applySmoothing S) ⟶ P.obj (D.applySmoothing S) :=
  match D.dotTarget S h with
  | .inl b => P.dotBoundary (D.applySmoothing S) b
  | .inr r => P.dotCircle (D.applySmoothing S) r

theorem planarSmoothMap_colorProj_dotBoundary (S : Fin n → BoundarySmoothing 2)
    (i : Fin n) (s : Fin 4) (κ : Color) :
    P.planarSmoothMap D
      (Function.update (fun j => 𝟙 (P.obj (S j))) i
        (colorProjOfDot R (P.dotBoundary (S i) s) κ)) =
    colorProjOfDot R (P.dotAtTarget D S (.inr (i, s))) κ := by
  cases κ
  · rw [colorProjOfDot_red_eq, colorProjOfDot_red_eq, P.planarSmoothMap_smul_update,
      P.planarSmoothMap_add_update]
    have hid : Function.update (fun j => 𝟙 (P.obj (S j))) i (𝟙 (P.obj (S i))) =
        fun j => 𝟙 (P.obj (S j)) := Function.update_eq_self i _
    rw [hid, P.planarSmoothMap_id, planarSmoothMap, dotAtTarget, P.planarMap_dotBoundary]
  · rw [colorProjOfDot_green_eq, colorProjOfDot_green_eq, P.planarSmoothMap_smul_update,
      P.planarSmoothMap_sub_update]
    have hid : Function.update (fun j => 𝟙 (P.obj (S j))) i (𝟙 (P.obj (S i))) =
        fun j => 𝟙 (P.obj (S j)) := Function.update_eq_self i _
    rw [hid, P.planarSmoothMap_id, planarSmoothMap, dotAtTarget, P.planarMap_dotBoundary]

theorem planarSmoothMap_colorProj_dotCircle (S : Fin n → BoundarySmoothing 2)
    (i : Fin n) (r : Fin (S i).circles) (κ : Color) :
    P.planarSmoothMap D
      (Function.update (fun j => 𝟙 (P.obj (S j))) i
        (colorProjOfDot R (P.dotCircle (S i) r) κ)) =
    colorProjOfDot R (P.dotCircle (D.applySmoothing S) (D.inputCircleTarget S i r)) κ := by
  cases κ
  · rw [colorProjOfDot_red_eq, colorProjOfDot_red_eq, P.planarSmoothMap_smul_update,
      P.planarSmoothMap_add_update]
    have hid : Function.update (fun j => 𝟙 (P.obj (S j))) i (𝟙 (P.obj (S i))) =
        fun j => 𝟙 (P.obj (S j)) := Function.update_eq_self i _
    rw [hid, P.planarSmoothMap_id, planarSmoothMap, P.planarMap_dotCircle]
  · rw [colorProjOfDot_green_eq, colorProjOfDot_green_eq, P.planarSmoothMap_smul_update,
      P.planarSmoothMap_sub_update]
    have hid : Function.update (fun j => 𝟙 (P.obj (S j))) i (𝟙 (P.obj (S i))) =
        fun j => 𝟙 (P.obj (S j)) := Function.update_eq_self i _
    rw [hid, P.planarSmoothMap_id, planarSmoothMap, P.planarMap_dotCircle]

/-- Action of a single-slot colouring projection on a global colouring projection `C` of
`D.applySmoothing S`. -/
theorem planarSmoothMap_single_coloringProj_comp_global (S : Fin n → BoundarySmoothing 2)
    (i : Fin n) (c : (S i).Coloring) (C : (D.applySmoothing S).Coloring) :
    P.planarSmoothMap D
      (Function.update (fun j => 𝟙 (P.obj (S j))) i (P.coloringProj (S i) c)) ≫
        P.coloringProj (D.applySmoothing S) C =
    if (∀ s : Fin 4,
          D.fullColor S C.bd (fun nc => C.circ ((D.circleIdxEquiv S).symm (.inr (.inr nc))))
            (.inr (i, s)) = c.bd s) ∧
        (∀ r : Fin (S i).circles, C.circ (D.inputCircleTarget S i r) = c.circ r) then
      P.coloringProj (D.applySmoothing S) C
    else 0 := by
  let targetCol : CompIdx (S i) → Color
    | .inl b => D.fullColor S C.bd
        (fun nc => C.circ ((D.circleIdxEquiv S).symm (.inr (.inr nc)))) (.inr (i, b.val))
    | .inr r => C.circ (D.inputCircleTarget S i r)
  have hsingle : ∀ (x : CompIdx (S i)),
      P.planarSmoothMap D
        (Function.update (fun j => 𝟙 (P.obj (S j))) i
          (colorProjOfDot R (P.compDot (S i) x) (coloringEquivCompFun (S i) c x))) ≫
        P.coloringProj (D.applySmoothing S) C =
      if targetCol x = coloringEquivCompFun (S i) c x then
        P.coloringProj (D.applySmoothing S) C
      else 0 := by
    intro x
    rcases x with ⟨b, hb⟩ | r
    · simp only [targetCol, compDot, coloringEquivCompFun, Equiv.coe_fn_mk]
      rw [P.planarSmoothMap_colorProj_dotBoundary]
      simp only [D.fullColor_eq_dotTarget S C, dotAtTarget]
      cases ht : D.dotTarget S (.inr (i, b)) with
      | inl b₀ =>
        rw [P.colorProjOfDot_dotBoundary_comp_coloringProj]
        simp only [eq_comm]
      | inr r₀ =>
        rw [P.colorProjOfDot_dotCircle_comp_coloringProj]
        simp only [eq_comm]
    · simp only [targetCol, compDot, coloringEquivCompFun, Equiv.coe_fn_mk]
      rw [P.planarSmoothMap_colorProj_dotCircle,
        P.colorProjOfDot_dotCircle_comp_coloringProj]
      simp only [eq_comm]
  have hfin : ∀ (t : Finset (CompIdx (S i))),
      P.planarSmoothMap D
        (Function.update (fun j => 𝟙 (P.obj (S j))) i
          (commEndProd t
            (fun x => colorProjOfDot R (P.compDot (S i) x) (coloringEquivCompFun (S i) c x))
            (fun x _ y _ => colorProjOfDot_comm R (P.compDot_comm (S i) x y) _ _))) ≫
        P.coloringProj (D.applySmoothing S) C =
      if ∀ x ∈ t, targetCol x = coloringEquivCompFun (S i) c x then
        P.coloringProj (D.applySmoothing S) C
      else 0 := by
    intro t
    induction t using Finset.induction with
    | empty =>
      rw [commEndProd_empty]
      have hid : Function.update (fun j => 𝟙 (P.obj (S j))) i (𝟙 (P.obj (S i))) =
          fun j => 𝟙 (P.obj (S j)) := Function.update_eq_self i _
      rw [hid, P.planarSmoothMap_id, Category.id_comp]
      simp
    | insert a t ha ih =>
      rw [commEndProd_insert ha]
      have hupd : ∀ (u v : P.obj (S i) ⟶ P.obj (S i)),
          Function.update (fun j => 𝟙 (P.obj (S j))) i (u ≫ v) =
            fun j => Function.update (fun j => 𝟙 (P.obj (S j))) i u j ≫
              Function.update (fun j => 𝟙 (P.obj (S j))) i v j := by
        intro u v; funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      rw [hupd, P.planarSmoothMap_comp, Category.assoc, hsingle a]
      by_cases ha_eq : targetCol a = coloringEquivCompFun (S i) c a
      · rw [ite_eq_left ha_eq, ih]
        by_cases ht : ∀ x ∈ t, targetCol x = coloringEquivCompFun (S i) c x
        · rw [ite_eq_left ht, ite_eq_left (by
            intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact ha_eq
            · exact ht x hx')]
        · rw [ite_eq_right ht, ite_eq_right (fun hall =>
            ht (fun x hx => hall x (Finset.mem_insert_of_mem hx)))]
      · rw [ite_eq_right ha_eq, Limits.comp_zero,
          ite_eq_right (fun hall => ha_eq (hall a (Finset.mem_insert_self a t)))]
  have hfull := hfin Finset.univ
  -- unfold coloringProj on S i to commEndProd over Finset.univ
  change P.planarSmoothMap D
    (Function.update (fun j => 𝟙 (P.obj (S j))) i
      (commEndProd (Finset.univ : Finset (CompIdx (S i)))
        (fun x => colorProjOfDot R (P.compDot (S i) x) (coloringEquivCompFun (S i) c x))
        (fun x _ y _ => colorProjOfDot_comm R (P.compDot_comm (S i) x y) _ _))) ≫
    P.coloringProj (D.applySmoothing S) C = _
  rw [hfull]
  have hiff : (∀ x ∈ (Finset.univ : Finset (CompIdx (S i))),
        targetCol x = coloringEquivCompFun (S i) c x) ↔
      ((∀ s : Fin 4,
          D.fullColor S C.bd (fun nc => C.circ ((D.circleIdxEquiv S).symm (.inr (.inr nc))))
            (.inr (i, s)) = c.bd s) ∧
        (∀ r : Fin (S i).circles, C.circ (D.inputCircleTarget S i r) = c.circ r)) := by
    constructor
    · intro hall
      refine ⟨fun s => ?_, fun r => hall (.inr r) (Finset.mem_univ _)⟩
      by_cases hp : boundaryParity (k := 2) s = false
      · exact hall (.inl ⟨s, hp⟩) (Finset.mem_univ _)
      · have hpm : boundaryParity (k := 2) ((S i).matching s) = false := by
          rw [(S i).matching_parity]; cases h : boundaryParity (k := 2) s <;> simp_all
        have h1 := hall (.inl ⟨(S i).matching s, hpm⟩) (Finset.mem_univ _)
        dsimp only [targetCol, coloringEquivCompFun, Equiv.coe_fn_mk] at h1
        rw [c.hbd s] at h1
        have h2 := D.fullColor_compat_inner S C.bd
          (fun nc => C.circ ((D.circleIdxEquiv S).symm (.inr (.inr nc)))) i s
        exact h2.symm.trans h1
    · rintro ⟨h1, h2⟩ x _
      rcases x with ⟨b, _⟩ | r
      · exact h1 b
      · exact h2 r
  by_cases hcond : (∀ s : Fin 4,
      D.fullColor S C.bd (fun nc => C.circ ((D.circleIdxEquiv S).symm (.inr (.inr nc))))
        (.inr (i, s)) = c.bd s) ∧
      (∀ r : Fin (S i).circles, C.circ (D.inputCircleTarget S i r) = c.circ r)
  · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond]
  · rw [ite_eq_right (fun h => hcond (hiff.mp h)), ite_eq_right hcond]

/-- Global colouring decomposition of `P.planarSmoothMap D (fun i => P.coloringProj (S i) (col i))`,
proved purely from Lemma 4.1 (`sum_coloringProj`) and dot-sliding (`planarMap_dotBoundary`,
`planarMap_dotCircle`). -/
theorem planarSmoothMap_coloringProj_eq_sum_global (S : Fin n → BoundarySmoothing 2)
    (col : ∀ i : Fin n, (S i).Coloring) :
    P.planarSmoothMap D (fun i => P.coloringProj (S i) (col i)) =
      ∑ C : (D.applySmoothing S).Coloring,
        if ∀ i : Fin n,
            (∀ s : Fin 4,
              D.fullColor S C.bd (fun nc => C.circ ((D.circleIdxEquiv S).symm (.inr (.inr nc))))
                (.inr (i, s)) = (col i).bd s) ∧
            (∀ r : Fin (S i).circles, C.circ (D.inputCircleTarget S i r) = (col i).circ r) then
          P.coloringProj (D.applySmoothing S) C
        else 0 := by
  have hfactor : ∀ (m : ℕ) (hm : m ≤ n) (C : (D.applySmoothing S).Coloring),
      P.planarSmoothMap D (fun i =>
        if i.val < m then P.coloringProj (S i) (col i) else 𝟙 (P.obj (S i))) ≫
        P.coloringProj (D.applySmoothing S) C =
      if ∀ i : Fin n, i.val < m →
          (∀ s : Fin 4,
            D.fullColor S C.bd (fun nc => C.circ ((D.circleIdxEquiv S).symm (.inr (.inr nc))))
              (.inr (i, s)) = (col i).bd s) ∧
          (∀ r : Fin (S i).circles, C.circ (D.inputCircleTarget S i r) = (col i).circ r) then
        P.coloringProj (D.applySmoothing S) C
      else 0 := by
    intro m
    induction m with
    | zero =>
      intro _ C
      have hid : (fun i : Fin n =>
          if i.val < 0 then P.coloringProj (S i) (col i) else 𝟙 (P.obj (S i))) =
          fun i => 𝟙 (P.obj (S i)) := by funext i; simp
      rw [hid, P.planarSmoothMap_id, Category.id_comp]
      simp
    | succ m ihm =>
      intro hm C
      let im : Fin n := ⟨m, hm⟩
      have hsplit : (fun i : Fin n =>
            if i.val < m + 1 then P.coloringProj (S i) (col i) else 𝟙 (P.obj (S i))) =
          fun i =>
            (if i.val < m then P.coloringProj (S i) (col i) else 𝟙 (P.obj (S i))) ≫
            Function.update (fun j => 𝟙 (P.obj (S j))) im (P.coloringProj (S im) (col im)) i := by
        funext i
        by_cases him : i = im
        · subst him
          simp [im]
        · have hne : i.val ≠ m := fun h => him (Fin.ext h)
          have hlt : (i.val < m + 1) ↔ (i.val < m) := by omega
          simp [him, hlt]
      rw [hsplit, P.planarSmoothMap_comp, Category.assoc,
        P.planarSmoothMap_single_coloringProj_comp_global D S im (col im) C]
      by_cases hcur : (∀ s : Fin 4,
            D.fullColor S C.bd (fun nc => C.circ ((D.circleIdxEquiv S).symm (.inr (.inr nc))))
              (.inr (im, s)) = (col im).bd s) ∧
          (∀ r : Fin (S im).circles, C.circ (D.inputCircleTarget S im r) = (col im).circ r)
      · rw [ite_eq_left hcur, ihm (by omega) C]
        by_cases hprev : ∀ i : Fin n, i.val < m →
            (∀ s : Fin 4,
              D.fullColor S C.bd (fun nc => C.circ ((D.circleIdxEquiv S).symm (.inr (.inr nc))))
                (.inr (i, s)) = (col i).bd s) ∧
            (∀ r : Fin (S i).circles, C.circ (D.inputCircleTarget S i r) = (col i).circ r)
        · rw [ite_eq_left hprev, ite_eq_left (fun i hi => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
            · exact hprev i hlt
            · have hi' : i = im := Fin.ext heq; subst hi'; exact hcur)]
        · rw [ite_eq_right hprev, ite_eq_right (fun hall =>
            hprev (fun i hi => hall i (Nat.lt_succ_of_lt hi)))]
      · rw [ite_eq_right hcur, Limits.comp_zero,
          ite_eq_right (fun hall => hcur (hall im (Nat.lt_succ_self m)))]
  calc P.planarSmoothMap D (fun i => P.coloringProj (S i) (col i))
      = P.planarSmoothMap D (fun i => P.coloringProj (S i) (col i)) ≫
          𝟙 (P.obj (D.applySmoothing S)) := (Category.comp_id _).symm
    _ = ∑ C : (D.applySmoothing S).Coloring,
          P.planarSmoothMap D (fun i => P.coloringProj (S i) (col i)) ≫
            P.coloringProj (D.applySmoothing S) C := by
        rw [← P.sum_coloringProj (D.applySmoothing S), Preadditive.comp_sum]
    _ = _ := by
        refine Finset.sum_congr rfl fun C _ => ?_
        have hn := hfactor n le_rfl C
        have heq : (fun i : Fin n =>
            if i.val < n then P.coloringProj (S i) (col i) else 𝟙 (P.obj (S i))) =
            fun i => P.coloringProj (S i) (col i) := by funext i; simp [i.isLt]
        rw [heq] at hn
        rw [hn]
        by_cases hall : ∀ i : Fin n,
            (∀ s : Fin 4,
              D.fullColor S C.bd (fun nc => C.circ ((D.circleIdxEquiv S).symm (.inr (.inr nc))))
                (.inr (i, s)) = (col i).bd s) ∧
            (∀ r : Fin (S i).circles, C.circ (D.inputCircleTarget S i r) = (col i).circ r)
        · rw [ite_eq_left (fun i _ => hall i), ite_eq_left hall]
        · rw [ite_eq_right (fun h => hall (fun i => h i i.isLt)), ite_eq_right hall]

/-- Horizontal `r * g = 0` cancellation in any `LeePlanarAlgebra R`: if local colourings `col`
disagree across some arc of `D.wiring`, then their planar composition vanishes. -/
theorem planarMap_coloringProj_eq_zero_of_mismatch (S : Fin n → BoundarySmoothing 2)
    (col : ∀ i : Fin n, (S i).Coloring)
    (hmis : ∃ (i j : Fin n) (s t : Fin 4),
      D.wiring (.inr (i, s)) = .inr (j, t) ∧ (col i).bd s ≠ (col j).bd t) :
    P.planarMap D (fun i => P.coloringProj (S i) (col i)) = 0 := by
  rcases hmis with ⟨i₀, j₀, s₀, t₀, hwire, hne⟩
  have hsm : P.planarSmoothMap D (fun i => P.coloringProj (S i) (col i)) = 0 := by
    rw [P.planarSmoothMap_coloringProj_eq_sum_global D S col]
    refine Finset.sum_eq_zero fun C _ => ?_
    rw [ite_eq_right]
    intro hall
    have h1 := (hall i₀).left s₀
    have h2 := (hall j₀).left t₀
    have hsame : D.fullColor S C.bd
        (fun nc => C.circ ((D.circleIdxEquiv S).symm (.inr (.inr nc)))) (.inr (i₀, s₀)) =
      D.fullColor S C.bd
        (fun nc => C.circ ((D.circleIdxEquiv S).symm (.inr (.inr nc)))) (.inr (j₀, t₀)) := by
      rw [← hwire, D.fullColor_wiring]
    exact hne (h1.symm.trans (hsame.trans h2))
  calc P.planarMap D (fun i => P.coloringProj (S i) (col i))
      = (P.planarObjIso D S).hom ≫
          P.planarSmoothMap D (fun i => P.coloringProj (S i) (col i)) ≫
          (P.planarObjIso D S).inv := by simp [planarSmoothMap]
    _ = 0 := by rw [hsm, Limits.zero_comp, Limits.comp_zero]

/-! ### Planar Algebra Lifts to `Karoubi`, `Mat_`, and `Mat_ (Karoubi _)` -/

/-- Planar horizontal composition on objects of `Karoubi (P.Cat _)`. -/
@[expose] def planarKaroubiObj (X : Fin n → Karoubi (P.Cat 2)) : Karoubi (P.Cat k) where
  X := P.planarObj D (fun i => (X i).X)
  p := P.planarMap D (fun i => (X i).p)
  idem := by rw [← P.planarMap_comp]; congr 1; funext i; exact (X i).idem

@[simp]
theorem planarKaroubiObj_X (X : Fin n → Karoubi (P.Cat 2)) :
    (P.planarKaroubiObj D X).X = P.planarObj D (fun i => (X i).X) := rfl

@[simp]
theorem planarKaroubiObj_p (X : Fin n → Karoubi (P.Cat 2)) :
    (P.planarKaroubiObj D X).p = P.planarMap D (fun i => (X i).p) := rfl

/-- Planar horizontal composition on morphisms of `Karoubi (P.Cat _)`. -/
def planarKaroubiMap {X Y : Fin n → Karoubi (P.Cat 2)} (f : ∀ i, X i ⟶ Y i) :
    P.planarKaroubiObj D X ⟶ P.planarKaroubiObj D Y where
  f := P.planarMap D (fun i => (f i).f)
  comm := by
    dsimp [planarKaroubiObj]
    rw [← P.planarMap_comp, ← P.planarMap_comp]
    congr 1; funext i; exact (f i).comm

@[simp]
theorem planarKaroubiMap_f {X Y : Fin n → Karoubi (P.Cat 2)} (f : ∀ i, X i ⟶ Y i) :
    (P.planarKaroubiMap D f).f = P.planarMap D (fun i => (f i).f) := by rfl

theorem planarKaroubiMap_id (X : Fin n → Karoubi (P.Cat 2)) :
    P.planarKaroubiMap D (fun i => 𝟙 (X i)) = 𝟙 (P.planarKaroubiObj D X) := by
  apply Karoubi.hom_ext; rfl

theorem planarKaroubiMap_comp {X Y Z : Fin n → Karoubi (P.Cat 2)}
    (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i) :
    P.planarKaroubiMap D (fun i => f i ≫ g i) =
      P.planarKaroubiMap D f ≫ P.planarKaroubiMap D g := by
  apply Karoubi.hom_ext; exact P.planarMap_comp D (fun i => (f i).f) (fun i => (g i).f)

theorem planarKaroubiMap_zero {X Y : Fin n → Karoubi (P.Cat 2)} (j : Fin n)
    (f : ∀ i, X i ⟶ Y i) (hf : f j = 0) :
    P.planarKaroubiMap D f = 0 := by
  apply Karoubi.hom_ext
  exact P.planarMap_zero D j (fun i => (f i).f) (by rw [hf]; rfl)

private theorem multilinear_neg_update {M : Fin n → Type*} {N : Type*}
    [∀ i, AddCommGroup (M i)] [AddCommGroup N]
    (F : (∀ i, M i) → N)
    (hzero : ∀ j f, f j = 0 → F f = 0)
    (hadd : ∀ j f g₁ g₂, F (Function.update f j (g₁ + g₂)) =
      F (Function.update f j g₁) + F (Function.update f j g₂))
    (j : Fin n) (f : ∀ i, M i) (g : M j) :
    F (Function.update f j (-g)) = -F (Function.update f j g) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← hadd, neg_add_cancel]
  exact hzero j _ (Function.update_self j 0 f)

private theorem multilinear_zsmul_update {M : Fin n → Type*} {N : Type*}
    [∀ i, AddCommGroup (M i)] [AddCommGroup N]
    (F : (∀ i, M i) → N)
    (hzero : ∀ j f, f j = 0 → F f = 0)
    (hadd : ∀ j f g₁ g₂, F (Function.update f j (g₁ + g₂)) =
      F (Function.update f j g₁) + F (Function.update f j g₂))
    (j : Fin n) (f : ∀ i, M i) (m : ℤ) (g : M j) :
    F (Function.update f j (m • g)) = m • F (Function.update f j g) := by
  induction m using Int.induction_on with
  | zero =>
    rw [zero_zsmul, zero_zsmul]
    exact hzero j _ (Function.update_self j 0 f)
  | succ k ih =>
    rw [add_zsmul, one_zsmul, hadd, ih, add_zsmul, one_zsmul]
  | pred k ih =>
    rw [sub_eq_add_neg, add_zsmul, neg_one_zsmul, hadd,
      multilinear_neg_update F hzero hadd, ih, add_zsmul, neg_one_zsmul]

private theorem multilinear_sum_update {M : Fin n → Type*} {N : Type*}
    [∀ i, AddCommGroup (M i)] [AddCommGroup N]
    (F : (∀ i, M i) → N)
    (hzero : ∀ j f, f j = 0 → F f = 0)
    (hadd : ∀ j f g₁ g₂, F (Function.update f j (g₁ + g₂)) =
      F (Function.update f j g₁) + F (Function.update f j g₂))
    (j : Fin n) (f : ∀ i, M i) {α : Type*} (s : Finset α) (g : α → M j) :
    F (Function.update f j (∑ x ∈ s, g x)) = ∑ x ∈ s, F (Function.update f j (g x)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact hzero j _ (Function.update_self j 0 f)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]

private theorem multilinear_pi_sum {M : Fin n → Type*} {N : Type*}
    [∀ i, AddCommGroup (M i)] [AddCommGroup N]
    (F : (∀ i, M i) → N)
    (hzero : ∀ j f, f j = 0 → F f = 0)
    (hadd : ∀ j f g₁ g₂, F (Function.update f j (g₁ + g₂)) =
      F (Function.update f j g₁) + F (Function.update f j g₂))
    {α : Fin n → Type*} [∀ i, Fintype (α i)]
    (g : ∀ i : Fin n, α i → M i) :
    F (fun i => ∑ x : α i, g i x) = ∑ c : (∀ i : Fin n, α i), F (fun i => g i (c i)) := by
  classical
  suffices h : ∀ (m : ℕ) (hm : m ≤ n),
      F (fun i => ∑ x : α i, g i x) =
        ∑ c : (∀ j : Fin m, α (Fin.castLE hm j)),
          F (fun i => if hi : i.val < m then g i (c ⟨i.val, hi⟩) else ∑ x : α i, g i x) by
    rw [h n le_rfl]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1; funext i; simp [i.isLt]
  intro m hm
  induction m with
  | zero =>
    have huniq : Unique (∀ j : Fin 0, α (Fin.castLE hm j)) :=
      ⟨⟨fun j => Fin.elim0 j⟩, fun f => funext fun j => Fin.elim0 j⟩
    rw [Finset.univ_unique, Finset.sum_singleton]; simp
  | succ m ih =>
    have hm' : m ≤ n := Nat.le_of_succ_le hm
    rw [ih hm']
    let jm : Fin n := ⟨m, hm⟩
    let eSucc : ((∀ j : Fin m, α (Fin.castLE hm' j)) × α jm) ≃
        (∀ j : Fin (m + 1), α (Fin.castLE hm j)) :=
      { toFun := fun ⟨c, x⟩ j =>
          if hj : j.val < m then c ⟨j.val, hj⟩
          else cast (by congr 1; apply Fin.ext; change m = j.val; have := j.isLt; omega) x
        invFun := fun d => (fun j => d ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, d ⟨m, Nat.lt_succ_self m⟩)
        left_inv := fun ⟨c, x⟩ => by
          apply Prod.ext
          · funext j; simp [j.isLt]
          · simp
        right_inv := fun d => by
          funext j
          by_cases hj : j.val < m
          · simp [hj]
          · have hjm : j = ⟨m, Nat.lt_succ_self m⟩ :=
              Fin.ext (by change j.val = m; have := j.isLt; omega)
            subst hjm; simp }
    rw [← Equiv.sum_comp eSucc, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    let f₀ : ∀ i : Fin n, M i := fun i =>
      if hi : i.val < m then g i (c ⟨i.val, hi⟩) else ∑ x : α i, g i x
    have hf₀ : f₀ = Function.update f₀ jm (∑ x : α jm, g jm x) := by
      funext i
      by_cases hij : i = jm
      · subst hij; simp [f₀, jm]
      · simp [hij]
    -- rewrite LHS using local abbreviation f₀
    change F f₀ = _
    rw [hf₀, multilinear_sum_update F hzero hadd jm f₀ Finset.univ (g jm)]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1; funext i
    by_cases hij : i = jm
    · subst hij; simp [eSucc, jm]
    · simp only [Function.update_of_ne hij, f₀, eSucc]
      by_cases hi : i.val < m
      · have hi' : i.val < m + 1 := Nat.lt_succ_of_lt hi; simp [hi, hi']
      · have hi' : ¬ (i.val < m + 1) := fun hlt => hij (Fin.ext (by dsimp [jm]; omega))
        simp [hi, hi']

theorem planarMap_zsmul_update {X Y : Fin n → P.Cat 2} (j : Fin n)
    (f : ∀ i, X i ⟶ Y i) (m : ℤ) (g : X j ⟶ Y j) :
    P.planarMap D (Function.update f j (m • g)) = m • P.planarMap D (Function.update f j g) :=
  multilinear_zsmul_update (P.planarMap D) (P.planarMap_zero D) (P.planarMap_add_update D) j f m g

theorem planarMap_pi_sum {X Y : Fin n → P.Cat 2}
    {α : Fin n → Type*} [∀ i, Fintype (α i)]
    (g : ∀ i : Fin n, α i → (X i ⟶ Y i)) :
    P.planarMap D (fun i => ∑ x : α i, g i x) =
      ∑ c : (∀ i : Fin n, α i), P.planarMap D (fun i => g i (c i)) :=
  multilinear_pi_sum (P.planarMap D) (P.planarMap_zero D) (P.planarMap_add_update D) g

theorem planarKaroubiMap_add_update {X Y : Fin n → Karoubi (P.Cat 2)} (j : Fin n)
    (f : ∀ i, X i ⟶ Y i) (g₁ g₂ : X j ⟶ Y j) :
    P.planarKaroubiMap D (Function.update f j (g₁ + g₂)) =
      P.planarKaroubiMap D (Function.update f j g₁) +
        P.planarKaroubiMap D (Function.update f j g₂) := by
  apply Karoubi.hom_ext
  have hupd : ∀ (g : X j ⟶ Y j),
      (fun i => (Function.update f j g i).f) = Function.update (fun i => (f i).f) j g.f := by
    intro g; funext i
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  -- unfold Karoubi morphism composition and planarKaroubiMap to underlying planarMap
  change P.planarMap D (fun i => (Function.update f j (g₁ + g₂) i).f) =
    P.planarMap D (fun i => (Function.update f j g₁ i).f) +
    P.planarMap D (fun i => (Function.update f j g₂ i).f)
  rw [hupd (g₁ + g₂), hupd g₁, hupd g₂]
  exact P.planarMap_add_update D j (fun i => (f i).f) g₁.f g₂.f

theorem planarKaroubiMap_zsmul_update {X Y : Fin n → Karoubi (P.Cat 2)} (j : Fin n)
    (f : ∀ i, X i ⟶ Y i) (m : ℤ) (g : X j ⟶ Y j) :
    P.planarKaroubiMap D (Function.update f j (m • g)) =
      m • P.planarKaroubiMap D (Function.update f j g) :=
  multilinear_zsmul_update (P.planarKaroubiMap D) (P.planarKaroubiMap_zero D)
    (P.planarKaroubiMap_add_update D) j f m g

theorem planarKaroubiMap_pi_sum {X Y : Fin n → Karoubi (P.Cat 2)}
    {α : Fin n → Type*} [∀ i, Fintype (α i)]
    (g : ∀ i : Fin n, α i → (X i ⟶ Y i)) :
    P.planarKaroubiMap D (fun i => ∑ x : α i, g i x) =
      ∑ c : (∀ i : Fin n, α i), P.planarKaroubiMap D (fun i => g i (c i)) :=
  multilinear_pi_sum (P.planarKaroubiMap D) (P.planarKaroubiMap_zero D)
    (P.planarKaroubiMap_add_update D) g

end PlanarGluing

end LeePlanarAlgebra

end Papers.arxiv_math_0606542
