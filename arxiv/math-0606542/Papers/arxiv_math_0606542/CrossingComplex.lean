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

public import Papers.arxiv_math_0606542.PlanarComplex

/-!
# Single-Crossing Khovanov-Lee Complex and Karoubi Reduction (Section 4)

For any `P : LeePlanarAlgebra R` (over any commutative ring `R` with `2` invertible), this module
constructs:

1. the base-level single-crossing complex `crossingBaseComplex P overPair lo` in
   `CochainComplex (Mat_ (P.Cat 2)) ℤ`,
2. its Karoubi-envelope image `crossingKaroubiComplex P overPair lo` in
   `CochainComplex (Mat_ (Karoubi (P.Cat 2))) ℤ`,
3. the 4-generator zero-differential alternating-colouring complex
   `crossingReducedComplex P overPair lo`, and
4. the explicit homotopy equivalence `crossingHomotopyEquiv P overPair lo` between them, proved
   purely from Lemma 4.1 (`P.sum_coloringProj`, `P.coloringProj_idem`, `P.coloringProj_mul_ne`),
   dot-sliding (`P.saddle_sandwiched_eq_zero`), and the double-saddle neck-cutting identity
   (`P.mono_saddle_comp_inv`).
-/

public section

namespace Papers.arxiv_math_0606542

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits HomologicalComplex

section CrossingComplex

/-! ### Single-Crossing Saddle & Colouring Identities in Any `LeePlanarAlgebra R` -/

section Helpers

variable {R : Type*} [CommRing R] [Invertible (2 : R)] (P : LeePlanarAlgebra R)

/-- Helper: `P.saddle b` is annihilated on the right by any alternating colouring projection. -/
theorem saddle_comp_altColoringProj (b : Bool) (κ : Color) :
    P.saddle b ≫ P.coloringProj (Cob1.crossingSmoothing (!b)) (Cob1.altColoring (!b) κ) = 0 := by
  rw [← Category.id_comp (P.saddle b), ← P.sum_coloringProj, Preadditive.sum_comp,
    Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [Category.assoc]
  apply P.saddle_sandwiched_eq_zero
  intro hmono
  rcases hmono with ⟨κ', _, h2⟩
  have h0 := congrFun (congrArg BoundarySmoothing.Coloring.bd h2) 0
  have h2' := congrFun (congrArg BoundarySmoothing.Coloring.bd h2) 2
  rw [Cob1.monoColoring_bd] at h0 h2'
  have hne : (Cob1.altColoring (!b) κ).bd 0 ≠ (Cob1.altColoring (!b) κ).bd 2 := by
    cases b <;> cases κ <;> simp [Equiv.swap_apply_def]
  exact hne (h0.trans h2'.symm)

/-- Helper: `P.saddle b` is annihilated on the left by any alternating colouring projection. -/
theorem altColoringProj_comp_saddle (b : Bool) (κ : Color) :
    P.coloringProj (Cob1.crossingSmoothing b) (Cob1.altColoring b κ) ≫ P.saddle b = 0 := by
  rw [← Category.comp_id (P.saddle b), ← P.sum_coloringProj, Preadditive.comp_sum,
    Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  apply P.saddle_sandwiched_eq_zero
  intro hmono
  rcases hmono with ⟨κ', h1, _⟩
  have h0 := congrFun (congrArg BoundarySmoothing.Coloring.bd h1) 0
  have h2' := congrFun (congrArg BoundarySmoothing.Coloring.bd h1) 2
  rw [Cob1.monoColoring_bd] at h0 h2'
  have hne : (Cob1.altColoring b κ).bd 0 ≠ (Cob1.altColoring b κ).bd 2 := by
    cases b <;> cases κ <;> simp [Equiv.swap_apply_def]
  exact hne (h0.trans h2'.symm)

/-- Helper: `P.saddle b` intertwines monochromatic colouring projections of the same colour `κ`. -/
theorem saddle_comp_monoColoringProj (b : Bool) (κ : Color) :
    P.saddle b ≫ P.coloringProj (Cob1.crossingSmoothing (!b)) (Cob1.monoColoring (!b) κ) =
      P.coloringProj (Cob1.crossingSmoothing b) (Cob1.monoColoring b κ) ≫ P.saddle b ≫
        P.coloringProj (Cob1.crossingSmoothing (!b)) (Cob1.monoColoring (!b) κ) := by
  conv_lhs => rw [← Category.id_comp (P.saddle b), ← P.sum_coloringProj]
  rw [Preadditive.sum_comp, Preadditive.sum_comp]
  rw [Finset.sum_eq_single (Cob1.monoColoring b κ)]
  · rw [Category.assoc]
  · intro c _ hne
    rw [Category.assoc]
    apply P.saddle_sandwiched_eq_zero
    rintro ⟨κ', h1, h2⟩
    have hκ : κ' = κ := by
      have h0 := congrFun (congrArg BoundarySmoothing.Coloring.bd h2) 0
      simpa using h0.symm
    subst hκ
    exact hne h1
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Helper: monochromatic projection on the left of `P.saddle b` picks out the same monochromatic
projection on the right. -/
theorem monoColoringProj_comp_saddle (b : Bool) (κ : Color) :
    P.coloringProj (Cob1.crossingSmoothing b) (Cob1.monoColoring b κ) ≫ P.saddle b =
      P.coloringProj (Cob1.crossingSmoothing b) (Cob1.monoColoring b κ) ≫ P.saddle b ≫
        P.coloringProj (Cob1.crossingSmoothing (!b)) (Cob1.monoColoring (!b) κ) := by
  conv_lhs => rw [← Category.comp_id (P.saddle b), ← P.sum_coloringProj]
  rw [Preadditive.comp_sum, Preadditive.comp_sum]
  rw [Finset.sum_eq_single (Cob1.monoColoring (!b) κ)]
  · intro c _ hne
    apply P.saddle_sandwiched_eq_zero
    rintro ⟨κ', h1, h2⟩
    have hκ : κ' = κ := by
      have h0 := congrFun (congrArg BoundarySmoothing.Coloring.bd h1) 0
      simpa using h0.symm
    subst hκ
    exact hne h2
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Partition of `𝟙 (P.obj (crossingSmoothing b))` into the two alternating and two monochromatic
colouring projections. -/
theorem crossing_id_eq_alt_add_mono (b : Bool) :
    𝟙 (P.obj (Cob1.crossingSmoothing b)) =
      (∑ κ : Color, P.coloringProj (Cob1.crossingSmoothing b) (Cob1.altColoring b κ)) +
      (∑ κ : Color, P.coloringProj (Cob1.crossingSmoothing b) (Cob1.monoColoring b κ)) := by
  let e : (Color ⊕ Color) ≃ (Cob1.crossingSmoothing b).Coloring :=
    { toFun := fun x => match x with
        | .inl κ => Cob1.altColoring b κ
        | .inr κ => Cob1.monoColoring b κ
      invFun := fun c => if c.bd 0 = c.bd 2 then .inr (c.bd 0) else .inl (c.bd 0)
      left_inv := fun x => by
        rcases x with κ | κ
        · cases b <;> cases κ <;> simp [Equiv.swap_apply_def]
        · simp
      right_inv := fun c => by
        have h0 := c.hbd 0
        have h2 := c.hbd 2
        have hsm : (Cob1.crossingSmoothing b).matching = TauCeti.PDCode.slotSmoothing b := rfl
        rw [hsm] at h0 h2
        by_cases h02 : c.bd 0 = c.bd 2
        · simp only [ite_eq_left h02]
          ext s
          · rw [Cob1.monoColoring_bd]
            cases b
            · have h0' : c.bd 3 = c.bd 0 := by simpa [Equiv.swap_apply_def] using h0
              have h2' : c.bd 1 = c.bd 2 := by simpa [Equiv.swap_apply_def] using h2
              fin_cases s <;> simp_all
            · have h0' : c.bd 1 = c.bd 0 := by simpa [Equiv.swap_apply_def] using h0
              have h2' : c.bd 3 = c.bd 2 := by simpa [Equiv.swap_apply_def] using h2
              fin_cases s <;> simp_all
          · exact Fin.elim0 s
        · simp only [ite_eq_right h02]
          have hflip : c.bd 2 = (c.bd 0).flip := by
            cases hc0 : c.bd 0 <;> cases hc2 : c.bd 2 <;> simp_all
          ext s
          · rw [Cob1.altColoring_bd]
            cases b
            · have h0' : c.bd 3 = c.bd 0 := by simpa [Equiv.swap_apply_def] using h0
              have h2' : c.bd 1 = c.bd 2 := by simpa [Equiv.swap_apply_def] using h2
              fin_cases s <;> simp_all [Equiv.swap_apply_def]
            · have h0' : c.bd 1 = c.bd 0 := by simpa [Equiv.swap_apply_def] using h0
              have h2' : c.bd 3 = c.bd 2 := by simpa [Equiv.swap_apply_def] using h2
              fin_cases s <;> simp_all [Equiv.swap_apply_def]
          · exact Fin.elim0 s }
  rw [← P.sum_coloringProj, ← Equiv.sum_comp e, Fintype.sum_sum_type]
  rfl

/-- `altColoring b` is injective in `κ`. -/
theorem altColoring_injective (b : Bool) : Function.Injective (Cob1.altColoring b) := by
  intro κ₁ κ₂ h
  have h0 := congrFun (congrArg BoundarySmoothing.Coloring.bd h) 0
  simpa using h0

end Helpers

/-! ### Base-Level and Karoubi-Level Single-Crossing Complexes -/

section Complexes

variable {R : Type*} [CommRing R] [Invertible (2 : R)] (P : LeePlanarAlgebra R)

/-- Base-level single-summand object in `Mat_ (P.Cat 2)` for smoothing `b`. -/
abbrev crossingBaseObj0 (b : Bool) : Mat_ (P.Cat 2) :=
  ⟨PUnit, fun _ => P.obj (Cob1.crossingSmoothing b)⟩

/-- The base-level single-crossing Khovanov-Lee complex in `Mat_ (P.Cat 2)` (before applying the
Karoubi envelope): object `P.obj (crossingSmoothing overPair)` in degree `lo`,
`P.obj (crossingSmoothing (!overPair))` in degree `lo + 1`, with differential `P.saddle overPair`.
-/
noncomputable def crossingBaseComplex (overPair : Bool) (lo : ℤ) :
    CochainComplex (Mat_ (P.Cat 2)) ℤ where
  X d :=
    if d = lo then crossingBaseObj0 P overPair
    else if d = lo + 1 then crossingBaseObj0 P (!overPair)
    else ⟨PEmpty, fun x => x.elim⟩
  d d₁ d₂ :=
    if h1 : d₁ = lo then
      if h2 : d₂ = lo + 1 then
        eqToHom (by simp [h1]) ≫
          ((fun _ _ => P.saddle overPair) :
            crossingBaseObj0 P overPair ⟶ crossingBaseObj0 P (!overPair)) ≫
          eqToHom (by simp [h2, show lo + 1 ≠ lo by omega])
      else 0
    else 0
  shape d₁ d₂ hrel := by
    simp only [ComplexShape.up_Rel] at hrel
    by_cases h1 : d₁ = lo
    · by_cases h2 : d₂ = lo + 1
      · exfalso; exact hrel (by omega)
      · simp only [dite_eq_left h1, dite_eq_right h2]
    · simp only [dite_eq_right h1]
  d_comp_d' d₁ d₂ d₃ h12 h23 := by
    simp only [ComplexShape.up_Rel] at h12 h23
    by_cases h1 : d₁ = lo
    · have h2ne : d₂ ≠ lo := by omega
      simp only [dite_eq_right h2ne, comp_zero]
    · simp only [dite_eq_right h1, zero_comp]

theorem crossingBaseComplex_supported (overPair : Bool) (lo : ℤ) :
    SupportedIn lo (lo + 1) (crossingBaseComplex P overPair lo) := by
  intro d hd
  have h1 : d ≠ lo := fun h => hd (by rw [h]; exact Finset.left_mem_Icc.mpr (by omega))
  have h2 : d ≠ lo + 1 := fun h => hd (by rw [h]; exact Finset.right_mem_Icc.mpr (by omega))
  dsimp only [crossingBaseComplex]
  rw [ite_eq_right h1, ite_eq_right h2]
  infer_instance

/-- Karoubi-level single-summand object in `Mat_ (Karoubi (P.Cat 2))` for smoothing `b`. -/
abbrev crossingKaroubiObj0 (b : Bool) : Mat_ (Karoubi (P.Cat 2)) :=
  ⟨PUnit, fun _ => (toKaroubi (P.Cat 2)).obj (P.obj (Cob1.crossingSmoothing b))⟩

/-- The two-summand alternating-colouring object in `Mat_ (Karoubi (P.Cat 2))` for smoothing `b`.
-/
noncomputable abbrev crossingReducedObj0 (b : Bool) : Mat_ (Karoubi (P.Cat 2)) :=
  ⟨Color, fun κ =>
    karoubiImage (P.coloringProj (Cob1.crossingSmoothing b) (Cob1.altColoring b κ))
      (P.coloringProj_idem _ _)⟩

private theorem hom_eq_of_eqToHom {C : Type*} [Category C] {A A' B B' : C}
    (hA : A = A') (hB : B = B') {f g : A ⟶ B}
    (h : eqToHom hA.symm ≫ f ≫ eqToHom hB = eqToHom hA.symm ≫ g ≫ eqToHom hB) : f = g := by
  subst hA; subst hB; simpa using h

/-- The single-crossing Khovanov-Lee complex in `Mat_ (Karoubi (P.Cat 2))`:
object `(P.obj (crossingSmoothing overPair), 𝟙)` in degree `lo`,
`(P.obj (crossingSmoothing (!overPair)), 𝟙)` in degree `lo + 1`, with differential
`(toKaroubi (P.Cat 2)).map (P.saddle overPair)`. -/
noncomputable def crossingKaroubiComplex (overPair : Bool) (lo : ℤ) :
    CochainComplex (Mat_ (Karoubi (P.Cat 2))) ℤ where
  X d :=
    if d = lo then crossingKaroubiObj0 P overPair
    else if d = lo + 1 then crossingKaroubiObj0 P (!overPair)
    else ⟨PEmpty, fun x => x.elim⟩
  d d₁ d₂ :=
    if h1 : d₁ = lo then
      if h2 : d₂ = lo + 1 then
        eqToHom (by simp [h1]) ≫
          ((fun _ _ => (toKaroubi (P.Cat 2)).map (P.saddle overPair)) :
            crossingKaroubiObj0 P overPair ⟶ crossingKaroubiObj0 P (!overPair)) ≫
          eqToHom (by simp [h2, show lo + 1 ≠ lo by omega])
      else 0
    else 0
  shape d₁ d₂ hrel := by
    simp only [ComplexShape.up_Rel] at hrel
    by_cases h1 : d₁ = lo
    · by_cases h2 : d₂ = lo + 1
      · exfalso; exact hrel (by omega)
      · simp only [dite_eq_left h1, dite_eq_right h2]
    · simp only [dite_eq_right h1]
  d_comp_d' d₁ d₂ d₃ h12 h23 := by
    simp only [ComplexShape.up_Rel] at h12 h23
    by_cases h1 : d₁ = lo
    · have h2ne : d₂ ≠ lo := by omega
      simp only [dite_eq_right h2ne, comp_zero]
    · simp only [dite_eq_right h1, zero_comp]

theorem crossingKaroubiComplex_supported (overPair : Bool) (lo : ℤ) :
    SupportedIn lo (lo + 1) (crossingKaroubiComplex P overPair lo) := by
  intro d hd
  have h1 : d ≠ lo := fun h => hd (by rw [h]; exact Finset.left_mem_Icc.mpr (by omega))
  have h2 : d ≠ lo + 1 := fun h => hd (by rw [h]; exact Finset.right_mem_Icc.mpr (by omega))
  dsimp only [crossingKaroubiComplex]
  rw [ite_eq_right h1, ite_eq_right h2]
  infer_instance

/-- The reduced 4-generator zero-differential single-crossing complex in
`Mat_ (Karoubi (P.Cat 2))`: in degree `lo`, the direct sum of the two alternating colouring
projections of `crossingSmoothing overPair`; in degree `lo + 1`, the direct sum of the two
alternating colouring projections of `crossingSmoothing (!overPair)`; differential `0`. -/
noncomputable def crossingReducedComplex (overPair : Bool) (lo : ℤ) :
    CochainComplex (Mat_ (Karoubi (P.Cat 2))) ℤ where
  X d :=
    if d = lo then crossingReducedObj0 P overPair
    else if d = lo + 1 then crossingReducedObj0 P (!overPair)
    else ⟨PEmpty, fun x => x.elim⟩
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := zero_comp

theorem crossingReducedComplex_supported (overPair : Bool) (lo : ℤ) :
    SupportedIn lo (lo + 1) (crossingReducedComplex P overPair lo) := by
  intro d hd
  have h1 : d ≠ lo := fun h => hd (by rw [h]; exact Finset.left_mem_Icc.mpr (by omega))
  have h2 : d ≠ lo + 1 := fun h => hd (by rw [h]; exact Finset.right_mem_Icc.mpr (by omega))
  dsimp only [crossingReducedComplex]
  rw [ite_eq_right h1, ite_eq_right h2]
  infer_instance

private theorem karoubi_add_f {C : Type*} [Category C] [Preadditive C]
    {X Y : Karoubi C} (f g : X ⟶ Y) : (f + g).f = f.f + g.f := rfl

private theorem karoubi_sum_f {C : Type*} [Category C] [Preadditive C]
    {X Y : Karoubi C} {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).f = ∑ i ∈ s, (f i).f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private noncomputable def crossingProjHom (b : Bool) :
    crossingKaroubiObj0 P b ⟶ crossingReducedObj0 P b :=
  fun _ κ =>
    ⟨P.coloringProj (Cob1.crossingSmoothing b) (Cob1.altColoring b κ), by
      -- Unfold `crossingKaroubiObj0` and `crossingReducedObj0` idempotents.
      change 𝟙 (P.obj (Cob1.crossingSmoothing b)) ≫
          P.coloringProj _ _ ≫ P.coloringProj _ _ = _
      rw [Category.id_comp]
      exact P.coloringProj_idem _ _⟩

private noncomputable def crossingInclHom (b : Bool) :
    crossingReducedObj0 P b ⟶ crossingKaroubiObj0 P b :=
  fun κ _ =>
    ⟨P.coloringProj (Cob1.crossingSmoothing b) (Cob1.altColoring b κ), by
      -- Unfold `crossingReducedObj0` and `crossingKaroubiObj0` idempotents.
      change P.coloringProj _ _ ≫ P.coloringProj _ _ ≫
          𝟙 (P.obj (Cob1.crossingSmoothing b)) = _
      rw [Category.comp_id]
      exact P.coloringProj_idem _ _⟩

/-- Single-entry matrix morphism in `Mat_ (Karoubi (P.Cat 2))` given by `P.saddle b`. -/
noncomputable def crossingSaddleMat (b : Bool) :
    crossingKaroubiObj0 P b ⟶ crossingKaroubiObj0 P (!b) :=
  fun _ _ => (toKaroubi (P.Cat 2)).map (P.saddle b)

theorem crossingSaddleMat_apply (b : Bool) (u v : PUnit) :
    (crossingSaddleMat P b u v).f = P.saddle b := by rfl

private noncomputable def crossingNegMonoInv (b : Bool) :
    crossingKaroubiObj0 P (!b) ⟶ crossingKaroubiObj0 P b :=
  fun _ _ =>
    ⟨-(∑ κ : Color, (⅟2 * κ.sign : R) •
        (P.coloringProj (Cob1.crossingSmoothing (!b)) (Cob1.monoColoring (!b) κ) ≫
          P.saddle (!b) ≫
          eqToHom (congrArg P.obj (congrArg Cob1.crossingSmoothing (Bool.not_not b))))), by simp⟩

theorem crossingBaseComplex_X_lo (overPair : Bool) (lo : ℤ) :
    (crossingBaseComplex P overPair lo).X lo = crossingBaseObj0 P overPair := by
  simp [crossingBaseComplex]

theorem crossingBaseComplex_X_hi (overPair : Bool) (lo : ℤ) :
    (crossingBaseComplex P overPair lo).X (lo + 1) = crossingBaseObj0 P (!overPair) := by
  simp [crossingBaseComplex, show lo + 1 ≠ lo by omega]

theorem crossingBaseComplex_X_ne (overPair : Bool) (lo d : ℤ) (h1 : d ≠ lo) (h2 : d ≠ lo + 1) :
    (crossingBaseComplex P overPair lo).X d = ⟨PEmpty, fun x => x.elim⟩ := by
  dsimp only [crossingBaseComplex]; rw [ite_eq_right h1, ite_eq_right h2]

/-- Base-level saddle matrix morphism in `Mat_ (P.Cat 2)`. -/
def crossingBaseSaddleMat (b : Bool) :
    crossingBaseObj0 P b ⟶ crossingBaseObj0 P (!b) :=
  fun _ _ => P.saddle b

theorem crossingBaseComplex_d_lo (overPair : Bool) (lo : ℤ) :
    (crossingBaseComplex P overPair lo).d lo (lo + 1) =
      eqToHom (crossingBaseComplex_X_lo P overPair lo) ≫
        crossingBaseSaddleMat P overPair ≫
        eqToHom (crossingBaseComplex_X_hi P overPair lo).symm := by
  dsimp only [crossingBaseComplex, crossingBaseSaddleMat]; simp only [↓reduceDIte]; rfl

theorem crossingBaseComplex_d_ne (overPair : Bool) (lo d₁ d₂ : ℤ)
    (h : ¬ (d₁ = lo ∧ d₂ = lo + 1)) :
    (crossingBaseComplex P overPair lo).d d₁ d₂ = 0 := by
  dsimp only [crossingBaseComplex]
  by_cases h1 : d₁ = lo
  · have h2 : d₂ ≠ lo + 1 := fun h2 => h ⟨h1, h2⟩
    exact (dite_eq_left h1).trans (dite_eq_right h2)
  · exact dite_eq_right h1

theorem crossingKaroubiComplex_X_lo (overPair : Bool) (lo : ℤ) :
    (crossingKaroubiComplex P overPair lo).X lo = crossingKaroubiObj0 P overPair := by
  simp [crossingKaroubiComplex]

theorem crossingKaroubiComplex_X_hi (overPair : Bool) (lo : ℤ) :
    (crossingKaroubiComplex P overPair lo).X (lo + 1) = crossingKaroubiObj0 P (!overPair) := by
  simp [crossingKaroubiComplex, show lo + 1 ≠ lo by omega]

theorem crossingKaroubiComplex_X_ne (overPair : Bool) (lo d : ℤ) (h1 : d ≠ lo) (h2 : d ≠ lo + 1) :
    (crossingKaroubiComplex P overPair lo).X d = ⟨PEmpty, fun x => x.elim⟩ := by
  dsimp only [crossingKaroubiComplex]; rw [ite_eq_right h1, ite_eq_right h2]

theorem crossingReducedComplex_X_lo (overPair : Bool) (lo : ℤ) :
    (crossingReducedComplex P overPair lo).X lo = crossingReducedObj0 P overPair := by
  simp [crossingReducedComplex]

theorem crossingReducedComplex_X_hi (overPair : Bool) (lo : ℤ) :
    (crossingReducedComplex P overPair lo).X (lo + 1) = crossingReducedObj0 P (!overPair) := by
  simp [crossingReducedComplex, show lo + 1 ≠ lo by omega]

theorem crossingReducedComplex_X_eq (overPair : Bool) (lo : ℤ)
    {m : ℤ} (hm : m ∈ Finset.Icc lo (lo + 1)) :
    (crossingReducedComplex P overPair lo).X m =
      crossingReducedObj0 P (if m = lo then overPair else !overPair) := by
  have hm' := Finset.mem_Icc.mp hm
  by_cases h1 : m = lo
  · subst h1; simpa using crossingReducedComplex_X_lo P overPair m
  · have h2 : m = lo + 1 := by omega
    subst h2; simpa [h1] using crossingReducedComplex_X_hi P overPair lo

theorem crossingReducedComplex_d (overPair : Bool) (lo d₁ d₂ : ℤ) :
    (crossingReducedComplex P overPair lo).d d₁ d₂ = 0 := by rfl

theorem crossingKaroubiComplex_d_lo (overPair : Bool) (lo : ℤ) :
    (crossingKaroubiComplex P overPair lo).d lo (lo + 1) =
      eqToHom (crossingKaroubiComplex_X_lo P overPair lo) ≫
        crossingSaddleMat P overPair ≫
        eqToHom (crossingKaroubiComplex_X_hi P overPair lo).symm := by
  dsimp only [crossingKaroubiComplex, crossingSaddleMat]
  simp only [↓reduceDIte]
  rfl

theorem crossingKaroubiComplex_d_ne (overPair : Bool) (lo d₁ d₂ : ℤ)
    (h : ¬ (d₁ = lo ∧ d₂ = lo + 1)) :
    (crossingKaroubiComplex P overPair lo).d d₁ d₂ = 0 := by
  dsimp only [crossingKaroubiComplex]
  by_cases h1 : d₁ = lo
  · have h2 : d₂ ≠ lo + 1 := fun h2 => h ⟨h1, h2⟩
    exact (dite_eq_left h1).trans (dite_eq_right h2)
  · exact dite_eq_right h1

private noncomputable def crossingHom (overPair : Bool) (lo : ℤ) :
    crossingKaroubiComplex P overPair lo ⟶ crossingReducedComplex P overPair lo where
  f d :=
    if h1 : d = lo then
      eqToHom (by rw [h1]; exact crossingKaroubiComplex_X_lo P overPair lo) ≫
        crossingProjHom P overPair ≫
        eqToHom (by rw [h1]; exact (crossingReducedComplex_X_lo P overPair lo).symm)
    else if h2 : d = lo + 1 then
      eqToHom (by rw [h2]; exact crossingKaroubiComplex_X_hi P overPair lo) ≫
        crossingProjHom P (!overPair) ≫
        eqToHom (by rw [h2]; exact (crossingReducedComplex_X_hi P overPair lo).symm)
    else 0
  comm' d₁ d₂ h12 := by
    simp only [ComplexShape.up_Rel] at h12
    -- Unfold `crossingReducedComplex.d` to `0`.
    change _ ≫ (0 : (crossingReducedComplex P overPair lo).X d₁ ⟶ _) = _
    rw [comp_zero]
    by_cases h1 : d₁ = lo
    · subst d₁
      have h2 : d₂ = lo + 1 := by omega
      subst d₂
      have hne : lo + 1 ≠ lo := by omega
      apply hom_eq_of_eqToHom (crossingKaroubiComplex_X_lo P overPair lo)
        (crossingReducedComplex_X_hi P overPair lo)
      rw [crossingKaroubiComplex_d_lo]
      simp only [comp_zero, zero_comp, ↓reduceDIte, dite_eq_right hne, Category.assoc,
        eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]
      funext u κ
      rw [Mat_.comp_apply, Finset.univ_unique, Finset.sum_singleton]
      apply Karoubi.hom_ext
      exact (saddle_comp_altColoringProj P overPair κ).symm
    · have hd0 : (crossingKaroubiComplex P overPair lo).d d₁ d₂ = 0 := by
        dsimp only [crossingKaroubiComplex]
        exact dite_eq_right h1
      rw [hd0, zero_comp]

private noncomputable def crossingInv (overPair : Bool) (lo : ℤ) :
    crossingReducedComplex P overPair lo ⟶ crossingKaroubiComplex P overPair lo where
  f d :=
    if h1 : d = lo then
      eqToHom (by rw [h1]; exact crossingReducedComplex_X_lo P overPair lo) ≫
        crossingInclHom P overPair ≫
        eqToHom (by rw [h1]; exact (crossingKaroubiComplex_X_lo P overPair lo).symm)
    else if h2 : d = lo + 1 then
      eqToHom (by rw [h2]; exact crossingReducedComplex_X_hi P overPair lo) ≫
        crossingInclHom P (!overPair) ≫
        eqToHom (by rw [h2]; exact (crossingKaroubiComplex_X_hi P overPair lo).symm)
    else 0
  comm' d₁ d₂ h12 := by
    simp only [ComplexShape.up_Rel] at h12
    -- Unfold `crossingReducedComplex.d` to `0`.
    change _ = (0 : (crossingReducedComplex P overPair lo).X d₁ ⟶ _) ≫ _
    rw [zero_comp]
    by_cases h1 : d₁ = lo
    · subst d₁
      have h2 : d₂ = lo + 1 := by omega
      subst d₂
      apply hom_eq_of_eqToHom (crossingReducedComplex_X_lo P overPair lo)
        (crossingKaroubiComplex_X_hi P overPair lo)
      rw [crossingKaroubiComplex_d_lo]
      simp only [comp_zero, zero_comp, ↓reduceDIte, Category.assoc,
        eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]
      funext κ u
      rw [Mat_.comp_apply, Finset.univ_unique, Finset.sum_singleton]
      apply Karoubi.hom_ext
      exact altColoringProj_comp_saddle P overPair κ
    · have hd0 : (crossingKaroubiComplex P overPair lo).d d₁ d₂ = 0 := by
        dsimp only [crossingKaroubiComplex]
        exact dite_eq_right h1
      rw [hd0, comp_zero]

private noncomputable def crossingHomotopyH (overPair : Bool) (lo : ℤ) (d₁ d₂ : ℤ) :
    (crossingKaroubiComplex P overPair lo).X d₁ ⟶ (crossingKaroubiComplex P overPair lo).X d₂ :=
  if h1 : d₁ = lo + 1 then
    if h2 : d₂ = lo then
      eqToHom (by rw [h1]; exact crossingKaroubiComplex_X_hi P overPair lo) ≫
        crossingNegMonoInv P overPair ≫
        eqToHom (by rw [h2]; exact (crossingKaroubiComplex_X_lo P overPair lo).symm)
    else 0
  else 0

private theorem crossingHom_f_lo (overPair : Bool) (lo : ℤ) :
    (crossingHom P overPair lo).f lo =
      eqToHom (crossingKaroubiComplex_X_lo P overPair lo) ≫
        crossingProjHom P overPair ≫
        eqToHom (crossingReducedComplex_X_lo P overPair lo).symm := by
  dsimp only [crossingHom]; simp only [↓reduceDIte]

private theorem crossingHom_f_hi (overPair : Bool) (lo : ℤ) :
    (crossingHom P overPair lo).f (lo + 1) =
      eqToHom (crossingKaroubiComplex_X_hi P overPair lo) ≫
        crossingProjHom P (!overPair) ≫
        eqToHom (crossingReducedComplex_X_hi P overPair lo).symm := by
  dsimp only [crossingHom]; simp only [dite_eq_right (show lo + 1 ≠ lo by omega), ↓reduceDIte]

private theorem crossingInv_f_lo (overPair : Bool) (lo : ℤ) :
    (crossingInv P overPair lo).f lo =
      eqToHom (crossingReducedComplex_X_lo P overPair lo) ≫
        crossingInclHom P overPair ≫
        eqToHom (crossingKaroubiComplex_X_lo P overPair lo).symm := by
  dsimp only [crossingInv]; simp only [↓reduceDIte]

private theorem crossingInv_f_hi (overPair : Bool) (lo : ℤ) :
    (crossingInv P overPair lo).f (lo + 1) =
      eqToHom (crossingReducedComplex_X_hi P overPair lo) ≫
        crossingInclHom P (!overPair) ≫
        eqToHom (crossingKaroubiComplex_X_hi P overPair lo).symm := by
  dsimp only [crossingInv]; simp only [dite_eq_right (show lo + 1 ≠ lo by omega), ↓reduceDIte]

private theorem crossingHomotopyH_hi_lo (overPair : Bool) (lo : ℤ) :
    crossingHomotopyH P overPair lo (lo + 1) lo =
      eqToHom (crossingKaroubiComplex_X_hi P overPair lo) ≫
        crossingNegMonoInv P overPair ≫
        eqToHom (crossingKaroubiComplex_X_lo P overPair lo).symm := by
  dsimp only [crossingHomotopyH]; simp only [↓reduceDIte]

private theorem cc_homInv_comm_lo (overPair : Bool) (lo : ℤ) :
    (crossingHom P overPair lo ≫ crossingInv P overPair lo).f lo =
      (crossingKaroubiComplex P overPair lo).d lo (lo + 1) ≫
        crossingHomotopyH P overPair lo (lo + 1) lo +
      crossingHomotopyH P overPair lo lo (lo - 1) ≫
        (crossingKaroubiComplex P overPair lo).d (lo - 1) lo +
      HomologicalComplex.Hom.f (𝟙 (crossingKaroubiComplex P overPair lo)) lo := by
  have hd_prev : (crossingKaroubiComplex P overPair lo).d (lo - 1) lo = 0 := by
    dsimp only [crossingKaroubiComplex]
    exact dite_eq_right (by omega)
  rw [hd_prev, comp_zero, add_zero, HomologicalComplex.comp_f, HomologicalComplex.id_f]
  apply hom_eq_of_eqToHom (crossingKaroubiComplex_X_lo P overPair lo)
    (crossingKaroubiComplex_X_lo P overPair lo)
  rw [crossingHom_f_lo, crossingInv_f_lo, crossingKaroubiComplex_d_lo,
    crossingHomotopyH_hi_lo, Preadditive.add_comp, Preadditive.comp_add]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  funext u₁ u₂
  cases u₁; cases u₂
  apply Karoubi.hom_ext
  rw [Mat_.comp_apply, karoubi_sum_f, Mat_.add_apply, karoubi_add_f, Mat_.id_apply_self,
    Mat_.comp_apply]
  rw [Finset.univ_unique (α := PUnit), Finset.sum_singleton]
  have hcomp_alt :
      (∑ κ : Color,
        P.coloringProj (Cob1.crossingSmoothing overPair)
            (Cob1.altColoring overPair κ) ≫
          P.coloringProj (Cob1.crossingSmoothing overPair)
            (Cob1.altColoring overPair κ)) =
      ∑ κ : Color,
        P.coloringProj (Cob1.crossingSmoothing overPair) (Cob1.altColoring overPair κ) :=
    Finset.sum_congr rfl fun κ _ => P.coloringProj_idem _ _
  have hdnext :
      P.saddle overPair ≫
        (-(∑ κ : Color, (⅟2 * κ.sign : R) •
            (P.coloringProj (Cob1.crossingSmoothing (!overPair))
                (Cob1.monoColoring (!overPair) κ) ≫
              P.saddle (!overPair) ≫
              eqToHom (congrArg P.obj
                (congrArg Cob1.crossingSmoothing (Bool.not_not overPair)))))) =
      -(∑ κ : Color,
          P.coloringProj (Cob1.crossingSmoothing overPair)
            (Cob1.monoColoring overPair κ)) := by
    rw [Preadditive.comp_neg, Preadditive.comp_sum]
    congr 1
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [Linear.comp_smul, ← Category.assoc, saddle_comp_monoColoringProj P, Category.assoc,
      ← Linear.comp_smul, ← Category.assoc]
    have hinv := P.mono_saddle_comp_inv overPair κ
    simpa [Category.assoc, Linear.comp_smul] using hinv
  -- Unfold `crossingProjHom`, `crossingInclHom`, `crossingSaddleMat`, and `crossingNegMonoInv`.
  change (∑ κ : Color,
        P.coloringProj (Cob1.crossingSmoothing overPair)
            (Cob1.altColoring overPair κ) ≫
          P.coloringProj (Cob1.crossingSmoothing overPair)
            (Cob1.altColoring overPair κ)) =
      (P.saddle overPair ≫
        (-(∑ κ : Color, (⅟2 * κ.sign : R) •
            (P.coloringProj (Cob1.crossingSmoothing (!overPair))
                (Cob1.monoColoring (!overPair) κ) ≫
              P.saddle (!overPair) ≫
              eqToHom (congrArg P.obj
                (congrArg Cob1.crossingSmoothing (Bool.not_not overPair))))))) +
      𝟙 (P.obj (Cob1.crossingSmoothing overPair))
  rw [hcomp_alt, hdnext, crossing_id_eq_alt_add_mono P overPair]
  abel

private theorem cc_homInv_comm_hi (overPair : Bool) (lo : ℤ) :
    (crossingHom P overPair lo ≫ crossingInv P overPair lo).f (lo + 1) =
      (crossingKaroubiComplex P overPair lo).d (lo + 1) (lo + 1 + 1) ≫
        crossingHomotopyH P overPair lo (lo + 1 + 1) (lo + 1) +
      crossingHomotopyH P overPair lo (lo + 1) (lo + 1 - 1) ≫
        (crossingKaroubiComplex P overPair lo).d (lo + 1 - 1) (lo + 1) +
      HomologicalComplex.Hom.f (𝟙 (crossingKaroubiComplex P overPair lo)) (lo + 1) := by
  have hd_next : (crossingKaroubiComplex P overPair lo).d (lo + 1) (lo + 1 + 1) = 0 := by
    dsimp only [crossingKaroubiComplex]
    exact dite_eq_right (by omega)
  rw [hd_next, zero_comp, zero_add]
  have hsub1 : lo + 1 - 1 = lo := by omega
  rw [hsub1, HomologicalComplex.comp_f, HomologicalComplex.id_f]
  apply hom_eq_of_eqToHom (crossingKaroubiComplex_X_hi P overPair lo)
    (crossingKaroubiComplex_X_hi P overPair lo)
  rw [crossingHom_f_hi, crossingInv_f_hi, crossingKaroubiComplex_d_lo,
    crossingHomotopyH_hi_lo, Preadditive.add_comp, Preadditive.comp_add]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  funext u₁ u₂
  cases u₁; cases u₂
  apply Karoubi.hom_ext
  rw [Mat_.comp_apply, karoubi_sum_f, Mat_.add_apply, karoubi_add_f, Mat_.id_apply_self,
    Mat_.comp_apply]
  rw [Finset.univ_unique (α := PUnit), Finset.sum_singleton]
  have hcomp_alt :
      (∑ κ : Color,
        P.coloringProj (Cob1.crossingSmoothing (!overPair))
            (Cob1.altColoring (!overPair) κ) ≫
          P.coloringProj (Cob1.crossingSmoothing (!overPair))
            (Cob1.altColoring (!overPair) κ)) =
      ∑ κ : Color, P.coloringProj (Cob1.crossingSmoothing (!overPair))
        (Cob1.altColoring (!overPair) κ) :=
    Finset.sum_congr rfl fun κ _ => P.coloringProj_idem _ _
  have hprevd :
      (-(∑ κ : Color, (⅟2 * κ.sign : R) •
          (P.coloringProj (Cob1.crossingSmoothing (!overPair))
              (Cob1.monoColoring (!overPair) κ) ≫
            P.saddle (!overPair) ≫
            eqToHom (congrArg P.obj
              (congrArg Cob1.crossingSmoothing (Bool.not_not overPair)))))) ≫
        P.saddle overPair =
      -(∑ κ : Color, P.coloringProj (Cob1.crossingSmoothing (!overPair))
          (Cob1.monoColoring (!overPair) κ)) := by
    rw [Preadditive.neg_comp, Preadditive.sum_comp]
    congr 1
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [Linear.smul_comp]
    have hinv := P.mono_saddle_comp_inv (!overPair) κ
    cases overPair <;> (
      simp only [eqToHom_refl, Category.comp_id, Linear.comp_smul,
        Category.assoc] at hinv ⊢
      rw [← Category.assoc, ← Category.assoc, Category.assoc _ (P.saddle _),
        ← monoColoringProj_comp_saddle P] at hinv
      rw [Category.assoc] at hinv
      exact hinv)
  -- Unfold `crossingProjHom`, `crossingInclHom`, `crossingSaddleMat`, and `crossingNegMonoInv`.
  change (∑ κ : Color,
        P.coloringProj (Cob1.crossingSmoothing (!overPair))
            (Cob1.altColoring (!overPair) κ) ≫
          P.coloringProj (Cob1.crossingSmoothing (!overPair))
            (Cob1.altColoring (!overPair) κ)) =
      ((-(∑ κ : Color, (⅟2 * κ.sign : R) •
          (P.coloringProj (Cob1.crossingSmoothing (!overPair))
              (Cob1.monoColoring (!overPair) κ) ≫
            P.saddle (!overPair) ≫
            eqToHom (congrArg P.obj
              (congrArg Cob1.crossingSmoothing (Bool.not_not overPair)))))) ≫
        P.saddle overPair) +
      𝟙 (P.obj (Cob1.crossingSmoothing (!overPair)))
  rw [hcomp_alt, hprevd, crossing_id_eq_alt_add_mono P (!overPair)]
  abel

private theorem cc_invHom_eq (overPair : Bool) (lo : ℤ) :
    crossingInv P overPair lo ≫ crossingHom P overPair lo =
      𝟙 (crossingReducedComplex P overPair lo) := by
  apply HomologicalComplex.hom_ext
  intro d
  by_cases h1 : d = lo
  · subst d
    rw [HomologicalComplex.comp_f, HomologicalComplex.id_f]
    apply hom_eq_of_eqToHom (crossingReducedComplex_X_lo P overPair lo)
      (crossingReducedComplex_X_lo P overPair lo)
    rw [crossingInv_f_lo, crossingHom_f_lo]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]
    funext κ₁ κ₂
    rw [Mat_.comp_apply, Finset.univ_unique, Finset.sum_singleton]
    by_cases hκ : κ₁ = κ₂
    · subst hκ
      rw [Mat_.id_apply_self]
      apply Karoubi.hom_ext
      exact P.coloringProj_idem _ _
    · rw [Mat_.id_apply_of_ne _ _ _ hκ]
      apply Karoubi.hom_ext
      exact P.coloringProj_mul_ne _ (fun heq => hκ (altColoring_injective overPair heq))
  · by_cases h2 : d = lo + 1
    · subst d
      rw [HomologicalComplex.comp_f, HomologicalComplex.id_f]
      apply hom_eq_of_eqToHom (crossingReducedComplex_X_hi P overPair lo)
        (crossingReducedComplex_X_hi P overPair lo)
      rw [crossingInv_f_hi, crossingHom_f_hi]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id]
      funext κ₁ κ₂
      rw [Mat_.comp_apply, Finset.univ_unique, Finset.sum_singleton]
      by_cases hκ : κ₁ = κ₂
      · subst hκ
        rw [Mat_.id_apply_self]
        apply Karoubi.hom_ext
        exact P.coloringProj_idem _ _
      · rw [Mat_.id_apply_of_ne _ _ _ hκ]
        apply Karoubi.hom_ext
        exact P.coloringProj_mul_ne _ (fun heq => hκ (altColoring_injective (!overPair) heq))
    · funext x
      have hx : IsEmpty ((crossingReducedComplex P overPair lo).X d).ι := by
        dsimp only [crossingReducedComplex]
        rw [ite_eq_right h1, ite_eq_right h2]
        infer_instance
      exact hx.elim x

/-- Explicit Karoubi homotopy equivalence between the single-crossing Khovanov-Lee complex and
its 4-generator alternating-colouring zero-differential complex (Section 4 of the paper), valid
in any `LeePlanarAlgebra R`. -/
noncomputable def crossingHomotopyEquiv (overPair : Bool) (lo : ℤ) :
    HomotopyEquiv
      (crossingKaroubiComplex P overPair lo)
      (crossingReducedComplex P overPair lo) where
  hom := crossingHom P overPair lo
  inv := crossingInv P overPair lo
  homotopyHomInvId :=
    { hom := crossingHomotopyH P overPair lo
      zero := fun d₁ d₂ hrel => by
        simp only [ComplexShape.up_Rel] at hrel
        dsimp only [crossingHomotopyH]
        by_cases h1 : d₁ = lo + 1
        · by_cases h2 : d₂ = lo
          · exfalso; exact hrel (by omega)
          · simp only [dite_eq_left h1, dite_eq_right h2]
        · simp only [dite_eq_right h1]
      comm := fun d => by
        rw [dNext_eq (crossingHomotopyH P overPair lo)
              (show (ComplexShape.up ℤ).Rel d (d + 1) from rfl),
          prevD_eq (crossingHomotopyH P overPair lo)
              (show (ComplexShape.up ℤ).Rel (d - 1) d from sub_add_cancel d 1)]
        by_cases h1 : d = lo
        · subst d; exact cc_homInv_comm_lo P overPair lo
        · by_cases h2 : d = lo + 1
          · subst d; exact cc_homInv_comm_hi P overPair lo
          · funext x
            have hx : IsEmpty ((crossingKaroubiComplex P overPair lo).X d).ι := by
              dsimp only [crossingKaroubiComplex]
              rw [ite_eq_right h1, ite_eq_right h2]
              infer_instance
            exact hx.elim x }
  homotopyInvHomId := Homotopy.ofEq (cc_invHom_eq P overPair lo)

end Complexes

/-! ### Canonical Functors `Mat_ C ⥤ Mat_ (Karoubi C) ⥤ Karoubi (Mat_ C)` and Base-Complex Lift -/

section KaroubiMatComparison

/-- Canonical additive functor `Mat_ C ⥤ Mat_ (Karoubi C)` applying `toKaroubi C` entrywise. -/
@[expose] noncomputable def toKaroubiMat (C : Type*) [Category C] [Preadditive C] :
    Mat_ C ⥤ Mat_ (Karoubi C) where
  obj M := ⟨M.ι, fun i => (toKaroubi C).obj (M.X i)⟩
  map f := fun i j => (toKaroubi C).map (f i j)
  map_id M := by
    classical
    funext i j
    by_cases h : i = j
    · subst h
      rw [Mat_.id_apply_self, Mat_.id_apply_self]
      apply Karoubi.hom_ext; rfl
    · rw [Mat_.id_apply_of_ne M i j h, Mat_.id_apply_of_ne _ i j h]
      apply Karoubi.hom_ext; rfl
  map_comp {X Y Z} f g := by
    funext i k
    apply Karoubi.hom_ext
    -- Unfold `Mat_` composition and `toKaroubi.map` entrywise.
    change (∑ j : Y.ι, f i j ≫ g j k) =
      (∑ j : Y.ι, (toKaroubi C).map (f i j) ≫ (toKaroubi C).map (g j k)).f
    rw [karoubi_sum_f]
    rfl

instance toKaroubiMat_additive (C : Type*) [Category C] [Preadditive C] :
    (toKaroubiMat C).Additive where
  map_add := by
    intro M N f g
    funext i j
    apply Karoubi.hom_ext; rfl

private noncomputable abbrev matKaroubiUnderlying {C : Type*} [Category C]
    (M : Mat_ (Karoubi C)) : Mat_ C :=
  ⟨M.ι, fun i => (M.X i).X⟩

private noncomputable def matKaroubiDiagProj {C : Type*} [Category C] [Preadditive C]
    (M : Mat_ (Karoubi C)) : matKaroubiUnderlying M ⟶ matKaroubiUnderlying M :=
  open scoped Classical in
  fun i j => if h : i = j then by subst h; exact (M.X i).p else 0

private theorem matKaroubiDiagProj_self {C : Type*} [Category C] [Preadditive C]
    (M : Mat_ (Karoubi C)) (i : M.ι) :
    matKaroubiDiagProj M i i = (M.X i).p := by
  dsimp only [matKaroubiDiagProj]; rw [dite_eq_left rfl]

private theorem matKaroubiDiagProj_ne {C : Type*} [Category C] [Preadditive C]
    (M : Mat_ (Karoubi C)) {i j : M.ι} (h : i ≠ j) :
    matKaroubiDiagProj M i j = 0 := by
  dsimp only [matKaroubiDiagProj]; exact dite_eq_right h

/-- Canonical additive, full, and faithful functor embedding `Mat_ (Karoubi C)` into
`Karoubi (Mat_ C)` by assembling the diagonal matrix of idempotents `diag(p_i)`. -/
noncomputable def matKaroubiToKaroubiMat (C : Type*) [Category C] [Preadditive C] :
    Mat_ (Karoubi C) ⥤ Karoubi (Mat_ C) where
  obj M :=
    { X := matKaroubiUnderlying M
      p := matKaroubiDiagProj M
      idem := by
        classical
        funext i j
        rw [Mat_.comp_apply, Finset.sum_eq_single i]
        · rw [matKaroubiDiagProj_self]
          by_cases h : i = j
          · subst h; rw [matKaroubiDiagProj_self, Karoubi.idem]
          · rw [matKaroubiDiagProj_ne M h, comp_zero]
        · intro k _ hki; rw [matKaroubiDiagProj_ne M (Ne.symm hki), zero_comp]
        · intro h; exact absurd (Finset.mem_univ _) h }
  map {M N} f :=
    let g : matKaroubiUnderlying M ⟶ matKaroubiUnderlying N := fun i j => (f i j).f
    { f := g
      comm := by
        classical
        funext i j
        -- Unfold `Karoubi` object idempotents to `matKaroubiDiagProj`.
        change (matKaroubiDiagProj M ≫ (g ≫ matKaroubiDiagProj N)) i j = (f i j).f
        rw [Mat_.comp_apply, Finset.sum_eq_single i]
        · rw [matKaroubiDiagProj_self, Mat_.comp_apply, Finset.sum_eq_single j]
          · rw [matKaroubiDiagProj_self]; exact (f i j).comm
          · intro l _ hlj; rw [matKaroubiDiagProj_ne N hlj, comp_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro k _ hki; rw [matKaroubiDiagProj_ne M (Ne.symm hki), zero_comp]
        · intro h; exact absurd (Finset.mem_univ _) h }
  map_id M := by
    classical
    apply Karoubi.hom_ext
    funext i j
    -- Unfold `Karoubi.id_f` and `matKaroubiToKaroubiMat.map` on identity.
    change (𝟙 M i j).f = matKaroubiDiagProj M i j
    by_cases h : i = j
    · subst h; rw [Mat_.id_apply_self, Karoubi.id_f]; exact (matKaroubiDiagProj_self M i).symm
    · rw [Mat_.id_apply_of_ne M i j h]; exact (matKaroubiDiagProj_ne M h).symm
  map_comp {M N P} f g := by
    classical
    apply Karoubi.hom_ext
    funext i k
    simp only [Mat_.comp_apply, Karoubi.comp_f]
    have hsum_f : ∀ (s : Finset N.ι) (h : N.ι → ((M.X i) ⟶ (P.X k))),
        (∑ j ∈ s, h j).f = ∑ j ∈ s, (h j).f := by
      intro s h
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
    rw [hsum_f]; rfl

instance matKaroubiToKaroubiMat_additive (C : Type*) [Category C] [Preadditive C] :
    (matKaroubiToKaroubiMat C).Additive where
  map_add := by
    intro M N f g
    apply Karoubi.hom_ext
    funext i j; rfl

instance matKaroubiToKaroubiMat_faithful (C : Type*) [Category C] [Preadditive C] :
    (matKaroubiToKaroubiMat C).Faithful where
  map_injective {M N} f g h := by
    funext i j
    apply Karoubi.hom_ext
    exact congrFun (congrFun (congrArg Karoubi.Hom.f h) i) j

instance matKaroubiToKaroubiMat_full (C : Type*) [Category C] [Preadditive C] :
    (matKaroubiToKaroubiMat C).Full where
  map_surjective {M N} g := by
    let gf : matKaroubiUnderlying M ⟶ matKaroubiUnderlying N := g.f
    refine ⟨fun i j => ⟨gf i j, ?_⟩, ?_⟩
    · have hcomm := congrFun (congrFun g.comm i) j
      -- Unfold `Karoubi` object idempotents in `g.comm` to `matKaroubiDiagProj`.
      change (matKaroubiDiagProj M ≫ (gf ≫ matKaroubiDiagProj N)) i j = gf i j at hcomm
      rw [Mat_.comp_apply, Finset.sum_eq_single i] at hcomm
      · rw [matKaroubiDiagProj_self, Mat_.comp_apply, Finset.sum_eq_single j] at hcomm
        · rw [matKaroubiDiagProj_self] at hcomm
          exact hcomm
        · intro l _ hlj; rw [matKaroubiDiagProj_ne N hlj, comp_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hki; rw [matKaroubiDiagProj_ne M (Ne.symm hki), zero_comp]
      · intro h; exact absurd (Finset.mem_univ _) h
    · apply Karoubi.hom_ext; funext i j; rfl

/-- Natural isomorphism identifying `toKaroubiMat (P.Cat 2)` applied to `crossingBaseComplex` with
`crossingKaroubiComplex`. -/
noncomputable def toKaroubiMatCrossingBaseIso {R : Type*} [CommRing R] [Invertible (2 : R)]
    (P : LeePlanarAlgebra R) (overPair : Bool) (lo : ℤ) :
    ((toKaroubiMat (P.Cat 2)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (crossingBaseComplex P overPair lo) ≅
    crossingKaroubiComplex P overPair lo := by
  have hX : ∀ d : ℤ,
      (toKaroubiMat (P.Cat 2)).obj ((crossingBaseComplex P overPair lo).X d) =
        (crossingKaroubiComplex P overPair lo).X d := fun d => by
    by_cases h1 : d = lo
    · subst h1; rw [crossingBaseComplex_X_lo, crossingKaroubiComplex_X_lo]; rfl
    · by_cases h2 : d = lo + 1
      · subst h2; rw [crossingBaseComplex_X_hi, crossingKaroubiComplex_X_hi]; rfl
      · rw [crossingBaseComplex_X_ne P overPair lo d h1 h2,
          crossingKaroubiComplex_X_ne P overPair lo d h1 h2]
        -- Unfold `toKaroubiMat.obj` on the empty matrix object.
        change (⟨PEmpty, fun x => (toKaroubi (P.Cat 2)).obj (x.elim)⟩ :
          Mat_ (Karoubi (P.Cat 2))) = ⟨PEmpty, fun x => x.elim⟩
        congr 1; funext x; exact x.elim
  refine HomologicalComplex.Hom.isoOfComponents (fun d => eqToIso (hX d)) ?_
  intro d₁ d₂ _
  -- Unfold `mapHomologicalComplex` differentials and `eqToIso.hom`.
  change eqToHom (hX d₁) ≫ (crossingKaroubiComplex P overPair lo).d d₁ d₂ =
    (toKaroubiMat (P.Cat 2)).map ((crossingBaseComplex P overPair lo).d d₁ d₂) ≫
      eqToHom (hX d₂)
  by_cases h : d₁ = lo ∧ d₂ = lo + 1
  · rcases h with ⟨rfl, rfl⟩
    rw [crossingBaseComplex_d_lo, crossingKaroubiComplex_d_lo,
      Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    simp only [Category.assoc, eqToHom_trans_assoc]
    rw [eqToHom_trans]
    rfl
  · rw [crossingBaseComplex_d_ne P overPair lo d₁ d₂ h,
      crossingKaroubiComplex_d_ne P overPair lo d₁ d₂ h, Functor.map_zero, zero_comp, comp_zero]

private theorem cc_planarTensorBase_p_id {R : Type*} [CommRing R] [Invertible (2 : R)]
    (P : LeePlanarAlgebra R) {k n : ℕ} (D : PlanarDiagram k n) (lo hi : Fin n → ℤ)
    (K : Fin n → CochainComplex (Mat_ (P.Cat 2)) ℤ) (d : ℤ) :
    ((matKaroubiToKaroubiMat (P.Cat k)).obj (P.planarTensorObj D lo hi
      (fun i => ((toKaroubiMat (P.Cat 2)).mapHomologicalComplex (ComplexShape.up ℤ)).obj (K i))
      d)).p =
      𝟙 (P.planarTensorBaseObj D lo hi K d) := by
  classical
  dsimp only [matKaroubiToKaroubiMat]
  funext x y
  by_cases hxy : x = y
  · subst hxy
    rw [matKaroubiDiagProj_self]
    have hid : 𝟙 (P.planarTensorBaseObj D lo hi K d) x x =
        𝟙 ((P.planarTensorBaseObj D lo hi K d).X x) :=
      Mat_.id_apply_self (P.planarTensorBaseObj D lo hi K d) x
    rw [hid]
    exact P.planarMap_id D (fun i => ((K i).X (x.fst.val i : ℤ)).X (x.snd i))
  · rw [matKaroubiDiagProj_ne _ hxy]
    have hid : 𝟙 (P.planarTensorBaseObj D lo hi K d) x y = 0 :=
      Mat_.id_apply_of_ne (P.planarTensorBaseObj D lo hi K d) x y hxy
    rw [hid]
    rfl

private theorem cc_planarTensorBase_slot_f {R : Type*} [CommRing R] [Invertible (2 : R)]
    (P : LeePlanarAlgebra R) {k n : ℕ} (D : PlanarDiagram k n) (lo hi : Fin n → ℤ)
    (K : Fin n → CochainComplex (Mat_ (P.Cat 2)) ℤ) (d₁ d₂ : ℤ)
    (deg₁ : DegTuple lo hi d₁)
    (a₁ : ∀ i, ((K i).X (deg₁.val i : ℤ)).ι)
    (deg₂ : DegTuple lo hi d₂)
    (a₂ : ∀ i, ((K i).X (deg₂.val i : ℤ)).ι) (j : Fin n) :
    (P.planarBaseMultifunctor D).slotOp lo hi
      (fun i m => 𝟙 ((K i).X m)) j 1 (fun m => (K j).d m (m + 1)) d₁ d₂
      ⟨deg₁, a₁⟩ ⟨deg₂, a₂⟩ =
    ((P.planarKaroubiMultifunctor D).slotOp lo hi
      (K := fun i =>
        ((toKaroubiMat (P.Cat 2)).mapHomologicalComplex (ComplexShape.up ℤ)).obj (K i))
      (L := fun i =>
        ((toKaroubiMat (P.Cat 2)).mapHomologicalComplex (ComplexShape.up ℤ)).obj (K i))
      (fun i m => 𝟙 (((toKaroubiMat (P.Cat 2)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (K i) |>.X m))
      j 1 (fun m => (((toKaroubiMat (P.Cat 2)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (K j)).d m (m + 1)) d₁ d₂
      ⟨deg₁, a₁⟩ ⟨deg₂, a₂⟩).f := by
  let K' : Fin n → CochainComplex (Mat_ (Karoubi (P.Cat 2))) ℤ :=
    fun i => ((toKaroubiMat (P.Cat 2)).mapHomologicalComplex (ComplexShape.up ℤ)).obj (K i)
  let a₁' : ∀ i, ((K' i).X (deg₁.val i : ℤ)).ι := a₁
  let a₂' : ∀ i, ((K' i).X (deg₂.val i : ℤ)).ι := a₂
  have hslot_rhs := PlanarMultifunctor.slotOp_apply (P.planarKaroubiMultifunctor D) lo hi
    (K := K') (L := K') (fun i m => 𝟙 ((K' i).X m)) j 1 (fun m => (K' j).d m (m + 1)) d₁ d₂
    deg₁ a₁' deg₂ a₂'
  rw [PlanarMultifunctor.slotOp_apply]
  refine Eq.trans ?_ (congrArg Karoubi.Hom.f hslot_rhs).symm
  split_ifs with hdeg
  · have hzsmul_f : ∀ {X Y : Karoubi (P.Cat k)} (m : ℤ) (g : X ⟶ Y),
        (m • g).f = m • g.f := by
      intro X Y m g
      induction m using Int.induction_on with
      | zero => simp
      | succ t ih => rw [add_zsmul, one_zsmul, add_zsmul, one_zsmul, karoubi_add_f, ih]
      | pred t ih =>
        rw [sub_eq_add_neg, add_zsmul, neg_one_zsmul, karoubi_add_f, ih,
          add_zsmul, neg_one_zsmul]; rfl
    rw [hzsmul_f]
    congr 1
    dsimp only [LeePlanarAlgebra.planarBaseMultifunctor, LeePlanarAlgebra.planarKaroubiMultifunctor]
    rw [LeePlanarAlgebra.planarKaroubiMap_f]
    congr 1
    funext i
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceDIte]
      have hcast : ∀ {a b : ℤ} (hab : a = b) (φ : (K i).X (deg₁.val i : ℤ) ⟶ (K i).X a)
          (x : ((K i).X (deg₁.val i : ℤ)).ι) (y : ((K i).X b).ι),
          (PlanarMultifunctor.matHomCast (X := (K' i).X) (Y := (K' i).X) rfl hab
            ((toKaroubiMat (P.Cat 2)).map φ) x y).f =
          PlanarMultifunctor.matHomCast (X := (K i).X) (Y := (K i).X) rfl hab φ x y := by
        intro a b hab φ x y; subst hab; rfl
      exact (hcast hdeg.right.symm
        ((K i).d (deg₁.val i : ℤ) ((deg₁.val i : ℤ) + 1)) (a₁ i) (a₂ i)).symm
    · simp only [dite_eq_right hij]
      have hcast : ∀ {a b : ℤ} (hab : a = b) (x : ((K i).X a).ι) (y : ((K i).X b).ι),
          (PlanarMultifunctor.matHomCast (X := (K' i).X) (Y := (K' i).X) rfl hab
            (𝟙 ((K' i).X a)) x y).f =
          PlanarMultifunctor.matHomCast (X := (K i).X) (Y := (K i).X) rfl hab
            (𝟙 ((K i).X a)) x y := by
        intro a b hab x y
        subst hab
        by_cases hxy : x = y
        · subst hxy
          -- Unfold `matHomCast` at `rfl` on diagonal entry.
          change (𝟙 ((K' i).X a) x x).f = 𝟙 ((K i).X a) x x
          rw [Mat_.id_apply_self ((K' i).X a) x, Mat_.id_apply_self ((K i).X a) x]; rfl
        · -- Unfold `matHomCast` at `rfl` on off-diagonal entry.
          change (𝟙 ((K' i).X a) x y).f = 𝟙 ((K i).X a) x y
          rw [Mat_.id_apply_of_ne ((K' i).X a) x y hxy,
            Mat_.id_apply_of_ne ((K i).X a) x y hxy]; rfl
      exact (hcast (congrArg Subtype.val (hdeg.left i hij)) (a₁ i) (a₂ i)).symm
  · rfl

private theorem cc_planarTensorBase_X_eq {R : Type*} [CommRing R] [Invertible (2 : R)]
    (P : LeePlanarAlgebra R) {k n : ℕ} (D : PlanarDiagram k n) (lo hi : Fin n → ℤ)
    (K : Fin n → CochainComplex (Mat_ (P.Cat 2)) ℤ)
    (hK : ∀ i : Fin n, SupportedIn (lo i) (hi i) (K i)) (d : ℤ) :
    (toKaroubi (Mat_ (P.Cat k))).obj ((P.planarTensorBaseComplex D lo hi K hK).X d) =
      (matKaroubiToKaroubiMat (P.Cat k)).obj ((P.planarTensorComplex D lo hi
        (fun i => ((toKaroubiMat (P.Cat 2)).mapHomologicalComplex (ComplexShape.up ℤ)).obj (K i))
        hK).X d) := by
  let K' : Fin n → CochainComplex (Mat_ (Karoubi (P.Cat 2))) ℤ :=
    fun i => ((toKaroubiMat (P.Cat 2)).mapHomologicalComplex (ComplexShape.up ℤ)).obj (K i)
  rw [P.planarTensorBaseComplex_X D lo hi K hK d, P.planarTensorComplex_X D lo hi K' hK d]
  -- Unfold `toKaroubi` and `matKaroubiToKaroubiMat` on `planarTensorBaseObj`.
  change (⟨P.planarTensorBaseObj D lo hi K d, 𝟙 _, _⟩ : Karoubi (Mat_ (P.Cat k))) =
    ⟨P.planarTensorBaseObj D lo hi K d,
      ((matKaroubiToKaroubiMat (P.Cat k)).obj (P.planarTensorObj D lo hi K' d)).p, _⟩
  have hmk : ∀ (X : Mat_ (P.Cat k)) (p₁ p₂ : X ⟶ X) (h₁ : p₁ ≫ p₁ = p₁) (h₂ : p₂ ≫ p₂ = p₂),
      p₁ = p₂ → (⟨X, p₁, h₁⟩ : Karoubi (Mat_ (P.Cat k))) = ⟨X, p₂, h₂⟩ := by
    rintro X p _ h₁ _ rfl; rfl
  exact hmk _ _ _ _ _ (cc_planarTensorBase_p_id P D lo hi K d).symm

/-- Natural isomorphism identifying the `toKaroubi (Mat_ (P.Cat k))` image of a base-level planar
tensor product with the `matKaroubiToKaroubiMat (P.Cat k)` image of the corresponding Karoubi-level
planar tensor product. -/
noncomputable def toKaroubiPlanarTensorBaseIso {R : Type*} [CommRing R] [Invertible (2 : R)]
    (P : LeePlanarAlgebra R) {k n : ℕ} (D : PlanarDiagram k n) (lo hi : Fin n → ℤ)
    (K : Fin n → CochainComplex (Mat_ (P.Cat 2)) ℤ)
    (hK : ∀ i : Fin n, SupportedIn (lo i) (hi i) (K i)) :
    ((toKaroubi (Mat_ (P.Cat k))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (P.planarTensorBaseComplex D lo hi K hK) ≅
    ((matKaroubiToKaroubiMat (P.Cat k)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (P.planarTensorComplex D lo hi
        (fun i => ((toKaroubiMat (P.Cat 2)).mapHomologicalComplex (ComplexShape.up ℤ)).obj (K i))
        hK) := by
  let K' : Fin n → CochainComplex (Mat_ (Karoubi (P.Cat 2))) ℤ :=
    fun i => ((toKaroubiMat (P.Cat 2)).mapHomologicalComplex (ComplexShape.up ℤ)).obj (K i)
  have hp_id : ∀ d : ℤ,
      ((matKaroubiToKaroubiMat (P.Cat k)).obj (P.planarTensorObj D lo hi K' d)).p =
        𝟙 (P.planarTensorBaseObj D lo hi K d) :=
    fun d => cc_planarTensorBase_p_id P D lo hi K d
  have hX_eq : ∀ d : ℤ,
      (toKaroubi (Mat_ (P.Cat k))).obj ((P.planarTensorBaseComplex D lo hi K hK).X d) =
        (matKaroubiToKaroubiMat (P.Cat k)).obj ((P.planarTensorComplex D lo hi K' hK).X d) :=
    fun d => cc_planarTensorBase_X_eq P D lo hi K hK d
  refine HomologicalComplex.Hom.isoOfComponents (fun d => eqToIso (hX_eq d)) ?_
  intro d₁ d₂ _
  apply Karoubi.hom_ext
  have h_eqTo_f : ∀ {A B : Karoubi (Mat_ (P.Cat k))} (hAB : A = B),
      (eqToHom hAB).f = A.p ≫ eqToHom (congrArg Karoubi.X hAB) := by
    intro A B hAB; subst hAB; simp
  have hX1b : (P.planarTensorBaseComplex D lo hi K hK).X d₁ = P.planarTensorBaseObj D lo hi K d₁ :=
    P.planarTensorBaseComplex_X D lo hi K hK d₁
  have hX2b : (P.planarTensorBaseComplex D lo hi K hK).X d₂ = P.planarTensorBaseObj D lo hi K d₂ :=
    P.planarTensorBaseComplex_X D lo hi K hK d₂
  have hX1k : (P.planarTensorComplex D lo hi K' hK).X d₁ = P.planarTensorObj D lo hi K' d₁ :=
    P.planarTensorComplex_X D lo hi K' hK d₁
  have hX2k : (P.planarTensorComplex D lo hi K' hK).X d₂ = P.planarTensorObj D lo hi K' d₂ :=
    P.planarTensorComplex_X D lo hi K' hK d₂
  -- Unfold `Karoubi.comp_f` and `mapHomologicalComplex` differentials.
  change (eqToHom (hX_eq d₁)).f ≫
      ((matKaroubiToKaroubiMat (P.Cat k)).map ((P.planarTensorComplex D lo hi K' hK).d d₁ d₂)).f =
    ((toKaroubi (Mat_ (P.Cat k))).map ((P.planarTensorBaseComplex D lo hi K hK).d d₁ d₂)).f ≫
      (eqToHom (hX_eq d₂)).f
  rw [h_eqTo_f (hX_eq d₁), h_eqTo_f (hX_eq d₂)]
  have hA1 : ((toKaroubi (Mat_ (P.Cat k))).obj
      ((P.planarTensorBaseComplex D lo hi K hK).X d₁)).p = 𝟙 _ := rfl
  have hA2 : ((toKaroubi (Mat_ (P.Cat k))).obj
      ((P.planarTensorBaseComplex D lo hi K hK).X d₂)).p = 𝟙 _ := rfl
  have hbase_d : ((toKaroubi (Mat_ (P.Cat k))).map
      ((P.planarTensorBaseComplex D lo hi K hK).d d₁ d₂)).f =
    (P.planarTensorBaseComplex D lo hi K hK).d d₁ d₂ := rfl
  rw [hA1, hA2, hbase_d, Category.id_comp, Category.id_comp]
  let objX : Mat_ (Karoubi (P.Cat k)) → Mat_ (P.Cat k) :=
    fun M => ((matKaroubiToKaroubiMat (P.Cat k)).obj M).X
  apply hom_eq_of_eqToHom hX1b (congrArg objX hX2k)
  have hlhs :
      eqToHom hX1b.symm ≫
        (eqToHom (congrArg Karoubi.X (hX_eq d₁)) ≫
          ((matKaroubiToKaroubiMat (P.Cat k)).map
            ((P.planarTensorComplex D lo hi K' hK).d d₁ d₂)).f) ≫
        eqToHom (congrArg objX hX2k) =
      ((matKaroubiToKaroubiMat (P.Cat k)).map
        (eqToHom hX1k.symm ≫ (P.planarTensorComplex D lo hi K' hK).d d₁ d₂ ≫ eqToHom hX2k)).f := by
    simp only [Functor.map_comp, eqToHom_map, Karoubi.comp_f, h_eqTo_f, Category.assoc]
    have hid1 : ((matKaroubiToKaroubiMat (P.Cat k)).obj (P.planarTensorObj D lo hi K' d₁)).p =
        𝟙 ((matKaroubiToKaroubiMat (P.Cat k)).obj (P.planarTensorObj D lo hi K' d₁)).X := hp_id d₁
    rw [hid1, Category.id_comp, ← Category.assoc (eqToHom hX1b.symm), eqToHom_trans]
    have hright :
        ((matKaroubiToKaroubiMat (P.Cat k)).map
            ((P.planarTensorComplex D lo hi K' hK).d d₁ d₂)).f ≫
          ((matKaroubiToKaroubiMat (P.Cat k)).obj
            ((P.planarTensorComplex D lo hi K' hK).X d₂)).p =
        ((matKaroubiToKaroubiMat (P.Cat k)).map
            ((P.planarTensorComplex D lo hi K' hK).d d₁ d₂)).f :=
      Karoubi.comp_p _
    rw [← Category.assoc _ ((matKaroubiToKaroubiMat (P.Cat k)).obj _).p, hright]
    rfl
  have hrhs :
      eqToHom hX1b.symm ≫
        ((P.planarTensorBaseComplex D lo hi K hK).d d₁ d₂ ≫
          eqToHom (congrArg Karoubi.X (hX_eq d₂))) ≫
        eqToHom (congrArg objX hX2k) =
      eqToHom hX1b.symm ≫ (P.planarTensorBaseComplex D lo hi K hK).d d₁ d₂ ≫ eqToHom hX2b := by
    rw [Category.assoc, eqToHom_trans]
    rfl
  rw [hlhs, hrhs, P.planarTensorBaseComplex_d D lo hi K hK d₁ d₂,
    P.planarTensorComplex_d D lo hi K' hK d₁ d₂]
  symm
  funext ⟨deg₁, a₁⟩ ⟨deg₂, a₂⟩
  have hmat_sum : ∀ {C : Type*} [Category C] [Preadditive C] {A B : Mat_ C}
      (s : Finset (Fin n)) (h : Fin n → (A ⟶ B)) (x : A.ι) (y : B.ι),
      (∑ j ∈ s, h j) x y = ∑ j ∈ s, h j x y := by
    intro C _ _ A B s h x y
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Mat_.add_apply, ih]
  dsimp only [matKaroubiToKaroubiMat]
  have hsum_lhs :
      (∑ j : Fin n, (P.planarBaseMultifunctor D).slotOp lo hi
        (fun i m => 𝟙 ((K i).X m)) j 1 (fun m => (K j).d m (m + 1)) d₁ d₂)
        ⟨deg₁, a₁⟩ ⟨deg₂, a₂⟩ =
      ∑ j : Fin n, (P.planarBaseMultifunctor D).slotOp lo hi
        (fun i m => 𝟙 ((K i).X m)) j 1 (fun m => (K j).d m (m + 1)) d₁ d₂
        ⟨deg₁, a₁⟩ ⟨deg₂, a₂⟩ :=
    hmat_sum (A := (P.planarBaseMultifunctor D).tensorObj lo hi K d₁)
      (B := (P.planarBaseMultifunctor D).tensorObj lo hi K d₂) _ _ ⟨deg₁, a₁⟩ ⟨deg₂, a₂⟩
  have hsum_rhs :
      ((∑ j : Fin n, (P.planarKaroubiMultifunctor D).slotOp lo hi
        (fun i m => 𝟙 ((K' i).X m)) j 1 (fun m => (K' j).d m (m + 1)) d₁ d₂)
        ⟨deg₁, a₁⟩ ⟨deg₂, a₂⟩).f =
      ∑ j : Fin n, ((P.planarKaroubiMultifunctor D).slotOp lo hi
        (fun i m => 𝟙 ((K' i).X m)) j 1 (fun m => (K' j).d m (m + 1)) d₁ d₂
        ⟨deg₁, a₁⟩ ⟨deg₂, a₂⟩).f := by
    rw [hmat_sum (A := (P.planarKaroubiMultifunctor D).tensorObj lo hi K' d₁)
      (B := (P.planarKaroubiMultifunctor D).tensorObj lo hi K' d₂) _ _ ⟨deg₁, a₁⟩ ⟨deg₂, a₂⟩,
      karoubi_sum_f]
  refine hsum_lhs.trans (Eq.trans ?_ hsum_rhs.symm)
  exact Finset.sum_congr rfl fun j _ =>
    cc_planarTensorBase_slot_f P D lo hi K d₁ d₂ deg₁ a₁ deg₂ a₂ j

end KaroubiMatComparison

end CrossingComplex

end Papers.arxiv_math_0606542
