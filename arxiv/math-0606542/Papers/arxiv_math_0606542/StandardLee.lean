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

public import Mathlib.RingTheory.Finiteness.Defs
public import Papers.arxiv_math_0606542.Main
public import Papers.arxiv_math_0606542.StandardLeeSaddle

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Comparison Isomorphism with the Standard `{1, X}`-Basis Lee Complex

This module proves that for any planar `TauCeti.OrientedPDCode n` and any commutative ring `R`
with `2` invertible, the standard `{1, X}`-basis Lee cochain complex `standardLeeComplex D hD R`
(built in `LeeCube.lean` over `LeeAlgebra R ≃ₐ[R] R[X]/(X^2 - 1)`, parallel to
`TauCeti.OrientedPDCode.khovanovComplex`) is isomorphic in `CochainComplex (ModuleCat.{u} R) ℤ`
to `leeChainComplex R (toOrientedTangleDiagram D hD)`.

As immediate corollaries, we obtain Lee's `2^c`-dimensional degeneration theorem directly for
`standardLeeHomology D hD R`:

* `standardLeeComplexIsoLeeChainComplex`: isomorphism of cochain complexes.
* `standardLeeHomologyIsoLeeHomology` and `standardLeeHomologyIsoOrientations`: homology
  isomorphism with the free `R`-module on link orientations of each tangle linking number.
* `isZero_standardLeeHomology_of_not_mem`, `moduleFinite_standardLeeHomology`,
  `finrank_standardLeeHomology_eq_card_orientations`,
  `sum_finrank_standardLeeHomology_eq_two_pow`, and
  `finsum_finrank_standardLeeHomology_eq_two_pow`.
-/

public section

namespace Papers.arxiv_math_0606542

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits Finset HomologicalComplex
open TauCeti TauCeti.PDCode

universe u

section MainComparison

variable {n : ℕ} (D : OrientedPDCode n) (hD : D.toPDCode.IsPlanar)
  (R : Type u) [CommRing R] [Invertible (2 : R)]

/-! ### Coboundary Vertex Sign -/

/-- Vertex sign `(-1) ^ (∑ j ∈ S, #{i < j | D.crossingSign i = -1})` reconciling the ordered
cube differential sign with the planar Koszul sign of `khovanovLeeComplex`. -/
private def cubeVertexSign (S : Finset (Fin n)) : ℤ :=
  signPow (∑ j ∈ S, (#{i : Fin n | i < j ∧ D.crossingSign i = -1} : ℤ))

private theorem cubeVertexSign_mul_self (S : Finset (Fin n)) :
    cubeVertexSign D S * cubeVertexSign D S = 1 := by
  dsimp only [cubeVertexSign]
  rw [signPow_def]
  split_ifs <;> decide

private theorem cubeVertexSign_insert {S : Finset (Fin n)} {a : Fin n} (ha : a ∉ S) :
    cubeVertexSign D (insert a S) =
      signPow (#{i : Fin n | i < a ∧ D.crossingSign i = -1} : ℤ) * cubeVertexSign D S := by
  dsimp only [cubeVertexSign]
  rw [Finset.sum_insert ha, signPow_def, signPow_def, signPow_def]
  split_ifs <;> omega

private theorem cubeVertexSign_koszul_compat {S : Finset (Fin n)} {a : Fin n} (ha : a ∉ S) :
    cubeVertexSign D S *
      koszulSign
        (fun i => (if i ∈ S then (1 : ℤ) else 0) -
          if D.crossingSign i = -1 then (1 : ℤ) else 0) a 1 =
    ((-1 : ℤ) ^ #{b ∈ S | b < a}) * cubeVertexSign D (insert a S) := by
  rw [cubeVertexSign_insert D ha]
  have hsum :
      ∑ i ∈ Finset.univ.filter (· < a),
        ((if i ∈ S then (1 : ℤ) else 0) - if D.crossingSign i = -1 then (1 : ℤ) else 0) =
      (#{b ∈ S | b < a} : ℤ) - (#{i : Fin n | i < a ∧ D.crossingSign i = -1} : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
    congr 1
    · exact congrArg (Nat.cast (R := ℤ))
        (congrArg Finset.card (by ext i; simp [and_comm]))
    · exact congrArg (Nat.cast (R := ℤ))
        (congrArg Finset.card (by ext i; simp))
  have hkos : koszulSign
      (fun i => (if i ∈ S then (1 : ℤ) else 0) -
        if D.crossingSign i = -1 then (1 : ℤ) else 0) a 1 =
      ((-1 : ℤ) ^ #{b ∈ S | b < a}) *
        signPow (#{i : Fin n | i < a ∧ D.crossingSign i = -1} : ℤ) := by
    rw [koszulSign_def, one_mul, hsum]
    have hpow : ∀ m : ℕ, ((-1 : ℤ) ^ m) = signPow (m : ℤ) := fun m => by
      rw [signPow_def]
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [ite_eq_left (by omega), Even.neg_one_pow ⟨k, rfl⟩]
      · rw [ite_eq_right (by omega), Odd.neg_one_pow ⟨k, rfl⟩]
    rw [hpow, signPow_def, signPow_def, signPow_def]
    split_ifs <;> omega
  rw [hkos]
  ring

/-! ### Degree-Tuple Indexing and Component Isomorphism -/

private noncomputable abbrev stdLeeK (i : Fin n) :
    CochainComplex (Mat_ (Karoubi ((cob1LeePlanarAlgebra R).Cat 2))) ℤ :=
  crossingKaroubiComplex (cob1LeePlanarAlgebra R)
    ((toOrientedTangleDiagram D hD).overPair i) ((toOrientedTangleDiagram D hD).localLo i)

private noncomputable abbrev stdLeeMObj (d : ℤ) : Mat_ (Karoubi (Cob1 R 0)) :=
  (cob1LeePlanarAlgebra R).planarTensorObj
    (toOrientedTangleDiagram D hD).toTangleDiagram.toPlanarDiagram
    (toOrientedTangleDiagram D hD).localLo (toOrientedTangleDiagram D hD).localHi
    (stdLeeK D hD R) d

private theorem stdLee_over_eq (i : Fin n) :
    (toOrientedTangleDiagram D hD).overPair i = D.overPair i := by
  rw [toOrientedTangleDiagram_toTangleDiagram, toTangleDiagramOfPDCode_overPair]

private theorem stdLee_lo_eq (i : Fin n) :
    (toOrientedTangleDiagram D hD).localLo i = if D.crossingSign i = -1 then -1 else 0 := by
  rw [OrientedTangleDiagram.localLo_def, toOrientedTangleDiagram_crossingSign]

private theorem stdLee_hi_eq (i : Fin n) :
    (toOrientedTangleDiagram D hD).localHi i = (toOrientedTangleDiagram D hD).localLo i + 1 :=
  OrientedTangleDiagram.localHi_def _ i

private theorem stdLee_sum_lo :
    ∑ i : Fin n, (toOrientedTangleDiagram D hD).localLo i = -(D.negativeCrossingCount : ℤ) := by
  simp_rw [stdLee_lo_eq]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    D.negativeCrossingCount_def]
  simp

private def stdLeeDegOfSet (d : ℤ)
    (S : {S : Finset (Fin n) // (#S : ℤ) = d + D.negativeCrossingCount}) :
    DegTuple (toOrientedTangleDiagram D hD).localLo (toOrientedTangleDiagram D hD).localHi d :=
  ⟨fun i => ⟨(if i ∈ S.val then 1 else 0) + (toOrientedTangleDiagram D hD).localLo i, by
    rw [Finset.mem_Icc, stdLee_hi_eq]
    split_ifs <;> omega⟩, by
    have hsum_in : ∑ i : Fin n, (if i ∈ S.val then (1 : ℤ) else 0) = (#S.val : ℤ) := by
      rw [Finset.sum_boole]
      exact congrArg (Nat.cast (R := ℤ)) (congrArg Finset.card (by ext i; simp))
    rw [Finset.sum_add_distrib, hsum_in, stdLee_sum_lo, S.property]
    omega⟩

private def stdLeeSetOfDeg (d : ℤ)
    (deg : DegTuple (toOrientedTangleDiagram D hD).localLo
      (toOrientedTangleDiagram D hD).localHi d) :
    {S : Finset (Fin n) // (#S : ℤ) = d + D.negativeCrossingCount} :=
  ⟨Finset.univ.filter (fun i : Fin n =>
      (deg.val i : ℤ) = (toOrientedTangleDiagram D hD).localLo i + 1), by
    have hdeg_split : ∀ i : Fin n,
        (deg.val i : ℤ) =
          (if (deg.val i : ℤ) = (toOrientedTangleDiagram D hD).localLo i + 1 then (1 : ℤ) else 0) +
            (toOrientedTangleDiagram D hD).localLo i := by
      intro i
      have hmem := Finset.mem_Icc.mp (deg.val i).property
      have hhi := stdLee_hi_eq D hD i
      split_ifs <;> omega
    have hd : ∑ i : Fin n,
        ((if (deg.val i : ℤ) = (toOrientedTangleDiagram D hD).localLo i + 1 then (1 : ℤ) else 0) +
          (toOrientedTangleDiagram D hD).localLo i) = d :=
      (Finset.sum_congr rfl fun i _ => (hdeg_split i).symm).trans deg.property
    rw [Finset.sum_add_distrib, Finset.sum_boole, stdLee_sum_lo] at hd
    omega⟩

@[instance_reducible]
private noncomputable def stdLeeSlotUnique (i : Fin n)
    (m : Finset.Icc ((toOrientedTangleDiagram D hD).localLo i)
      ((toOrientedTangleDiagram D hD).localHi i)) :
    Unique ((stdLeeK D hD R i).X (m : ℤ)).ι := by
  have hmem := Finset.mem_Icc.mp m.property
  have hhi := stdLee_hi_eq D hD i
  by_cases hm : (m : ℤ) = (toOrientedTangleDiagram D hD).localLo i
  · have hX := crossingKaroubiComplex_X_lo (cob1LeePlanarAlgebra R)
      ((toOrientedTangleDiagram D hD).overPair i) ((toOrientedTangleDiagram D hD).localLo i)
    rw [stdLeeK, hm, hX]
    exact inferInstanceAs (Unique Unit)
  · have hm' : (m : ℤ) = (toOrientedTangleDiagram D hD).localLo i + 1 := by omega
    have hX := crossingKaroubiComplex_X_hi (cob1LeePlanarAlgebra R)
      ((toOrientedTangleDiagram D hD).overPair i) ((toOrientedTangleDiagram D hD).localLo i)
    rw [stdLeeK, hm', hX]
    exact inferInstanceAs (Unique Unit)

private noncomputable def stdLeeIdxEquiv (d : ℤ) :
    {S : Finset (Fin n) // (#S : ℤ) = d + D.negativeCrossingCount} ≃
      (stdLeeMObj D hD R d).ι where
  toFun S := ⟨stdLeeDegOfSet D hD d S,
    fun i => (stdLeeSlotUnique D hD R i ((stdLeeDegOfSet D hD d S).val i)).default⟩
  invFun p := stdLeeSetOfDeg D hD d p.fst
  left_inv S := by
    apply Subtype.ext; ext i
    simp only [stdLeeSetOfDeg, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [stdLeeDegOfSet]
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => by omega⟩
    · exact ⟨fun heq => by omega, fun hi => absurd hi h⟩
  right_inv p := by
    rcases p with ⟨deg, a⟩
    have hdeg : stdLeeDegOfSet D hD d (stdLeeSetOfDeg D hD d deg) = deg := by
      apply Subtype.ext; funext i; apply Subtype.ext
      dsimp only [stdLeeDegOfSet, stdLeeSetOfDeg]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hmem := Finset.mem_Icc.mp (deg.val i).property
      have hhi := stdLee_hi_eq D hD i
      split_ifs with h <;> omega
    have hsig : ∀ (deg₁ deg₂ : DegTuple (toOrientedTangleDiagram D hD).localLo
        (toOrientedTangleDiagram D hD).localHi d) (h : deg₁ = deg₂)
        (u₁ : ∀ i, ((stdLeeK D hD R i).X (deg₁.val i : ℤ)).ι)
        (u₂ : ∀ i, ((stdLeeK D hD R i).X (deg₂.val i : ℤ)).ι),
        (⟨deg₁, u₁⟩ : (stdLeeMObj D hD R d).ι) = ⟨deg₂, u₂⟩ := by
      rintro deg₁ _ rfl u₁ u₂
      congr 1; funext i
      exact ((stdLeeSlotUnique D hD R i (deg₁.val i)).uniq _).trans
        ((stdLeeSlotUnique D hD R i (deg₁.val i)).uniq _).symm
    exact hsig _ _ hdeg _ _

private theorem stdLeeSlotObj (S : Finset (Fin n)) (d : ℤ)
    (hS : (#S : ℤ) = d + D.negativeCrossingCount) (i : Fin n) :
    ((stdLeeK D hD R i).X ((stdLeeDegOfSet D hD d ⟨S, hS⟩).val i : ℤ)).X
      ((stdLeeSlotUnique D hD R i ((stdLeeDegOfSet D hD d ⟨S, hS⟩).val i)).default) =
    (toKaroubi (Cob1 R 2)).obj (Cob1.crossingObj (D.smoothingChoice (cubeState S) i)) := by
  dsimp only [stdLeeDegOfSet, stdLeeK]
  by_cases hi : i ∈ S
  · have hm : ((if i ∈ S then (1 : ℤ) else 0) + (toOrientedTangleDiagram D hD).localLo i) =
        (toOrientedTangleDiagram D hD).localLo i + 1 := by
      simp only [hi, ↓reduceIte]; omega
    have hsc : D.smoothingChoice (cubeState S) i = !(toOrientedTangleDiagram D hD).overPair i := by
      rw [D.toPDCode.smoothingChoice_of_false (cubeState_eq_false_iff.mpr hi), stdLee_over_eq]
    rw [hsc]
    have hcon : ∀ (m : ℤ) (hm' : m = (toOrientedTangleDiagram D hD).localLo i + 1)
        (u : ((crossingKaroubiComplex (cob1LeePlanarAlgebra R)
          ((toOrientedTangleDiagram D hD).overPair i)
          ((toOrientedTangleDiagram D hD).localLo i)).X m).ι),
        ((crossingKaroubiComplex (cob1LeePlanarAlgebra R)
          ((toOrientedTangleDiagram D hD).overPair i)
          ((toOrientedTangleDiagram D hD).localLo i)).X m).X u =
          (toKaroubi (Cob1 R 2)).obj
            (Cob1.crossingObj (!(toOrientedTangleDiagram D hD).overPair i)) := by
      intro m hm' u; subst hm'
      have hX' := crossingKaroubiComplex_X_hi (cob1LeePlanarAlgebra R)
        ((toOrientedTangleDiagram D hD).overPair i) ((toOrientedTangleDiagram D hD).localLo i)
      generalize (crossingKaroubiComplex (cob1LeePlanarAlgebra R)
        ((toOrientedTangleDiagram D hD).overPair i)
        ((toOrientedTangleDiagram D hD).localLo i)).X
        ((toOrientedTangleDiagram D hD).localLo i + 1) = M at u hX' ⊢
      subst hX'; rfl
    exact hcon _ hm _
  · have hm : ((if i ∈ S then (1 : ℤ) else 0) + (toOrientedTangleDiagram D hD).localLo i) =
        (toOrientedTangleDiagram D hD).localLo i := by
      simp [hi]
    have hsc : D.smoothingChoice (cubeState S) i = (toOrientedTangleDiagram D hD).overPair i := by
      rw [D.toPDCode.smoothingChoice_of_true (cubeState_eq_true_iff.mpr hi), stdLee_over_eq]
    rw [hsc]
    have hcon : ∀ (m : ℤ) (hm' : m = (toOrientedTangleDiagram D hD).localLo i)
        (u : ((crossingKaroubiComplex (cob1LeePlanarAlgebra R)
          ((toOrientedTangleDiagram D hD).overPair i)
          ((toOrientedTangleDiagram D hD).localLo i)).X m).ι),
        ((crossingKaroubiComplex (cob1LeePlanarAlgebra R)
          ((toOrientedTangleDiagram D hD).overPair i)
          ((toOrientedTangleDiagram D hD).localLo i)).X m).X u =
          (toKaroubi (Cob1 R 2)).obj
            (Cob1.crossingObj ((toOrientedTangleDiagram D hD).overPair i)) := by
      intro m hm' u; subst hm'
      have hX' := crossingKaroubiComplex_X_lo (cob1LeePlanarAlgebra R)
        ((toOrientedTangleDiagram D hD).overPair i) ((toOrientedTangleDiagram D hD).localLo i)
      generalize (crossingKaroubiComplex (cob1LeePlanarAlgebra R)
        ((toOrientedTangleDiagram D hD).overPair i)
        ((toOrientedTangleDiagram D hD).localLo i)).X
        ((toOrientedTangleDiagram D hD).localLo i) = M at u hX' ⊢
      subst hX'; rfl
    exact hcon _ hm _

private theorem stdLeeVertexObj (d : ℤ)
    (S : {S : Finset (Fin n) // (#S : ℤ) = d + D.negativeCrossingCount}) :
    (stdLeeMObj D hD R d).X (stdLeeIdxEquiv D hD R d S) =
      (toKaroubi (Cob1 R 0)).obj
        ((toOrientedTangleDiagram D hD).toTangleDiagram.toPlanarDiagram.applyObj
          (fun i => Cob1.crossingObj (D.smoothingChoice (cubeState S.val) i))) := by
  let PD := (toOrientedTangleDiagram D hD).toTangleDiagram.toPlanarDiagram
  have hfun : (fun i : Fin n =>
      ((stdLeeK D hD R i).X (((stdLeeIdxEquiv D hD R d S).fst.val i : ℤ))).X
        ((stdLeeIdxEquiv D hD R d S).snd i)) =
      (fun i : Fin n =>
        (toKaroubi (Cob1 R 2)).obj (Cob1.crossingObj (D.smoothingChoice (cubeState S.val) i))) :=
    funext fun i => stdLeeSlotObj D hD R S.val d S.property i
  -- Unfold `(stdLeeMObj D hD R d).X` to `planarKaroubiObj`.
  change (cob1LeePlanarAlgebra R).planarKaroubiObj PD _ = _
  rw [hfun]
  have hp : ((cob1LeePlanarAlgebra R).planarKaroubiObj PD (fun i =>
      (toKaroubi (Cob1 R 2)).obj (Cob1.crossingObj (D.smoothingChoice (cubeState S.val) i)))).p =
      𝟙 (PD.applyObj (fun i => Cob1.crossingObj (D.smoothingChoice (cubeState S.val) i))) :=
    (cob1LeePlanarAlgebra R).planarMap_id PD _
  have hmk : ∀ (X : Cob1 R 0) (p₁ p₂ : X ⟶ X) (h₁ : p₁ ≫ p₁ = p₁) (h₂ : p₂ ≫ p₂ = p₂),
      p₁ = p₂ → (⟨X, p₁, h₁⟩ : Karoubi (Cob1 R 0)) = ⟨X, p₂, h₂⟩ := by
    rintro X p _ h₁ _ rfl; rfl
  exact hmk _ _ _ _ _ hp

private noncomputable def stdLeeCircEquiv (s : Fin n → Bool) :
    D.ResolvedCircle s ≃
      Fin (((toOrientedTangleDiagram D hD).toTangleDiagram.toPlanarDiagram.applyObj
        (fun i => Cob1.crossingObj (R := R) (D.smoothingChoice s i))).smoothing.circles) :=
  (resolvedCircleEquivGluedCircles D.toPDCode hD s).trans
    (Equiv.cast (by
      rw [congrArg TangleDiagram.toPlanarDiagram (toOrientedTangleDiagram_toTangleDiagram D hD)]))

private noncomputable def stdLeeVertexEquiv (d : ℤ)
    (S : {S : Finset (Fin n) // (#S : ℤ) = d + D.negativeCrossingCount}) :
    LeeAlgebra.CircleTensor R (D.ResolvedCircle (cubeState S.val)) ≃ₗ[R]
      leeKaroubiSubmodule R ((stdLeeMObj D hD R d).X (stdLeeIdxEquiv D hD R d S)) :=
  let PD := (toOrientedTangleDiagram D hD).toTangleDiagram.toPlanarDiagram
  let Q : Karoubi (Cob1 R 0) := (stdLeeMObj D hD R d).X (stdLeeIdxEquiv D hD R d S)
  let hQ : Q = (toKaroubi (Cob1 R 0)).obj
      (PD.applyObj (fun i => Cob1.crossingObj (D.smoothingChoice (cubeState S.val) i))) :=
    stdLeeVertexObj D hD R d S
  let eColor : LeeAlgebra.CircleTensor R (D.ResolvedCircle (cubeState S.val)) ≃ₗ[R]
      (Fin (PD.applyObj
          (fun i => Cob1.crossingObj (D.smoothingChoice (cubeState S.val) i))).smoothing.circles →
        Color) → R :=
    (LeeAlgebra.circleEquivColorFun R (D.ResolvedCircle (cubeState S.val))).toLinearEquiv.trans
      (LinearEquiv.funCongrLeft R R
        (Equiv.arrowCongr (stdLeeCircEquiv D hD R (cubeState S.val)).symm (Equiv.refl Color)))
  let eSign : ((Fin _ → Color) → R) ≃ₗ[R] ((Fin _ → Color) → R) :=
    { toFun := fun v => cubeVertexSign D S.val • v
      invFun := fun v => cubeVertexSign D S.val • v
      map_add' := fun _ _ => smul_add _ _ _
      map_smul' := fun r v => by dsimp only; exact (smul_comm r (cubeVertexSign D S.val) v).symm
      left_inv := fun v => by dsimp only; rw [← mul_smul, cubeVertexSign_mul_self, one_smul]
      right_inv := fun v => by dsimp only; rw [← mul_smul, cubeVertexSign_mul_self, one_smul] }
  let eSub :
      (Cob1.emptyObj (R := R) ⟶
        PD.applyObj (fun i => Cob1.crossingObj (D.smoothingChoice (cubeState S.val) i))) ≃ₗ[R]
      leeKaroubiSubmodule R Q :=
    { toFun := fun x => ⟨x ≫ eqToHom (congrArg Karoubi.X hQ).symm,
        (mem_leeKaroubiSubmodule R Q _).mpr (by
          have hcomp : ∀ {A B : Karoubi (Cob1 R 0)} (hAB : A = B) (y : Cob1.emptyObj ⟶ B.X),
              B.p = 𝟙 B.X →
              (y ≫ eqToHom (congrArg Karoubi.X hAB).symm) ≫ A.p =
                y ≫ eqToHom (congrArg Karoubi.X hAB).symm := by
            intro A B hAB y hp
            subst hAB; rw [eqToHom_refl, Category.comp_id, hp, Category.comp_id]
          exact hcomp hQ x rfl)⟩
      invFun := fun y => y.val ≫ eqToHom (congrArg Karoubi.X hQ)
      map_add' := fun _ _ => by apply Subtype.ext; exact Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun _ _ => by apply Subtype.ext; exact Linear.smul_comp _ _ _ _ _ _
      left_inv := fun x => by
        dsimp only; rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      right_inv := fun y => by
        apply Subtype.ext; dsimp only
        rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] }
  (eColor.trans eSign).trans ((closedHomEquivColorFun R _).symm.trans eSub)

private noncomputable def stdLeeVertexEquivObj (d : ℤ)
    (S : {S : Finset (Fin n) // (#S : ℤ) = d + D.negativeCrossingCount}) :
    (leeResolutionCube D.toPDCode R hD).obj S.val ≃ₗ[R]
      leeKaroubiSubmodule R ((stdLeeMObj D hD R d).X (stdLeeIdxEquiv D hD R d S)) :=
  (eqToIso (leeResolutionCube_obj D.toPDCode R hD S.val)).toLinearEquiv.trans
    (stdLeeVertexEquiv D hD R d S)

private theorem stdLeeChainX (d : ℤ) :
    (leeChainComplex R (toOrientedTangleDiagram D hD)).X d =
      ModuleCat.of R
        (∀ p : (stdLeeMObj D hD R d).ι,
          leeKaroubiSubmodule R ((stdLeeMObj D hD R d).X p)) :=
  (leeChainComplex_X R (toOrientedTangleDiagram D hD) d).trans
    ((congrArg (leeTQFT R).obj
      (khovanovLeeComplex_X (cob1LeePlanarAlgebra R) (toOrientedTangleDiagram D hD) d)).trans
      (leeTQFT_obj R (stdLeeMObj D hD R d)))

private noncomputable def stdLeeCompIso0 (d : ℤ) :
    (leeResolutionCube D.toPDCode R hD).cubeComplex.X (d + D.negativeCrossingCount) ≅
      ModuleCat.of R
        (∀ p : (stdLeeMObj D hD R d).ι,
          leeKaroubiSubmodule R ((stdLeeMObj D hD R d).X p)) :=
  let Fcube := leeResolutionCube D.toPDCode R hD
  let bIso : Fcube.cubeComplex.X (d + D.negativeCrossingCount) ≅
      ModuleCat.of R
        (∀ S : {S : Finset (Fin n) // (#S : ℤ) = d + D.negativeCrossingCount},
          Fcube.obj S.val) :=
    eqToIso (Fcube.cubeComplex_X (d + D.negativeCrossingCount)) ≪≫ ModuleCat.biproductIsoPi _
  let piIso :
      (∀ S : {S : Finset (Fin n) // (#S : ℤ) = d + D.negativeCrossingCount},
          Fcube.obj S.val) ≃ₗ[R]
      (∀ p : (stdLeeMObj D hD R d).ι,
          leeKaroubiSubmodule R ((stdLeeMObj D hD R d).X p)) :=
    (LinearEquiv.piCongrRight (stdLeeVertexEquivObj D hD R d)).trans
      (LinearEquiv.piCongrLeft' R
        (fun p => leeKaroubiSubmodule R ((stdLeeMObj D hD R d).X p))
        (stdLeeIdxEquiv D hD R d).symm).symm
  bIso ≪≫ piIso.toModuleIso

private noncomputable def stdLeeCompIso (d : ℤ) :
    (standardLeeComplex D hD R).X d ≅ (leeChainComplex R (toOrientedTangleDiagram D hD)).X d :=
  eqToIso (standardLeeComplex_X D hD R d) ≪≫ stdLeeCompIso0 D hD R d ≪≫
    eqToIso (stdLeeChainX D hD R d).symm

private theorem stdLeeCompIso0_apply (d : ℤ)
    (U : {S : Finset (Fin n) // (#S : ℤ) = d + D.negativeCrossingCount})
    (y : (leeResolutionCube D.toPDCode R hD).obj U.val)
    (V : {S : Finset (Fin n) // (#S : ℤ) = d + D.negativeCrossingCount}) :
    (((leeResolutionCube D.toPDCode R hD).cubeComplexι U ≫
        (stdLeeCompIso0 D hD R d).hom) y (stdLeeIdxEquiv D hD R d V)).val =
      if hUV : U = V then (stdLeeVertexEquivObj D hD R d V (hUV ▸ y)).val else 0 := by
  let Fcube := leeResolutionCube D.toPDCode R hD
  have hι : (Fcube.cubeComplexι U ≫
      eqToHom (Fcube.cubeComplex_X (d + D.negativeCrossingCount)) ≫
      (ModuleCat.biproductIsoPi _).hom) y =
      fun W => if hUW : U = W then hUW ▸ y else 0 := by
    funext W
    have hproj := congrArg (fun φ : Fcube.obj U.val ⟶ Fcube.obj W.val => φ y)
      (Fcube.cubeComplexι_π U W)
    -- Unfold `ModuleCat.biproductIsoPi` evaluation at coordinate `W` to `biproduct.π`.
    change (((Fcube.cubeComplexι U ≫ eqToHom (Fcube.cubeComplex_X _)) ≫ biproduct.π _ W) y) = _
    rw [Category.assoc, Fcube.eqToHom_comp_cubeComplexπ, hproj]
    split_ifs with hUW
    · subst hUW; simp
    · rfl
  -- Unfold `stdLeeCompIso0.hom` into `piCongrLeft'.symm ∘ piCongrRight ∘ bIso.hom`.
  change ((LinearEquiv.piCongrLeft' R
      (fun p => leeKaroubiSubmodule R ((stdLeeMObj D hD R d).X p))
      (stdLeeIdxEquiv D hD R d).symm).symm
    (LinearEquiv.piCongrRight (stdLeeVertexEquivObj D hD R d)
      ((Fcube.cubeComplexι U ≫ eqToHom (Fcube.cubeComplex_X _) ≫
        (ModuleCat.biproductIsoPi _).hom) y)) (stdLeeIdxEquiv D hD R d V)).val = _
  rw [hι]
  -- Unfold `LinearEquiv.piCongrLeft'` and `LinearEquiv.piCongrRight` to underlying `Equiv`.
  change (((Equiv.piCongrLeft' (fun p => leeKaroubiSubmodule R ((stdLeeMObj D hD R d).X p))
    (stdLeeIdxEquiv D hD R d).symm).symm)
    (fun S => stdLeeVertexEquivObj D hD R d S (if hUS : U = S then hUS ▸ y else 0))
    (stdLeeIdxEquiv D hD R d V)).val = _
  have happ : (Equiv.piCongrLeft' (fun p => leeKaroubiSubmodule R ((stdLeeMObj D hD R d).X p))
      (stdLeeIdxEquiv D hD R d).symm).symm
      (fun S => stdLeeVertexEquivObj D hD R d S (if hUS : U = S then hUS ▸ y else 0))
      (stdLeeIdxEquiv D hD R d V) =
      stdLeeVertexEquivObj D hD R d V (if hUV : U = V then hUV ▸ y else 0) :=
    congrFun ((Equiv.piCongrLeft' (fun p => leeKaroubiSubmodule R ((stdLeeMObj D hD R d).X p))
      (stdLeeIdxEquiv D hD R d).symm).apply_symm_apply
      (fun S => stdLeeVertexEquivObj D hD R d S (if hUS : U = S then hUS ▸ y else 0))) V
  rw [happ]
  split_ifs with hUV
  · rfl
  · simp

/-! ### Slot-Level Differential Identification and Commutativity -/

private theorem stdLeeIdxEquiv_fst (d : ℤ)
    (S : {S : Finset (Fin n) // (#S : ℤ) = d + D.negativeCrossingCount}) :
    (stdLeeIdxEquiv D hD R d S).fst = stdLeeDegOfSet D hD d S := rfl

private theorem stdLeeSlotCond (d₁ : ℤ)
    (S : {S : Finset (Fin n) // (#S : ℤ) = d₁ + D.negativeCrossingCount})
    (S₂ : {S : Finset (Fin n) // (#S : ℤ) = d₁ + 1 + D.negativeCrossingCount}) (j : Fin n) :
    ((∀ i : Fin n, i ≠ j →
        ((stdLeeIdxEquiv D hD R d₁ S).fst).val i =
          ((stdLeeIdxEquiv D hD R (d₁ + 1) S₂).fst).val i) ∧
      (((stdLeeIdxEquiv D hD R (d₁ + 1) S₂).fst).val j : ℤ) =
        (((stdLeeIdxEquiv D hD R d₁ S).fst).val j : ℤ) + 1) ↔
    (j ∉ S.val ∧ insert j S.val = S₂.val) := by
  rw [stdLeeIdxEquiv_fst, stdLeeIdxEquiv_fst]
  constructor
  · rintro ⟨hother, hj⟩
    dsimp only [stdLeeDegOfSet] at hother hj
    have hj_not : j ∉ S.val := by
      intro hmem; simp only [hmem, ↓reduceIte] at hj; split_ifs at hj <;> omega
    have hj_in : j ∈ S₂.val := by
      by_contra hmem; simp only [hj_not, hmem, ↓reduceIte] at hj; omega
    refine ⟨hj_not, ?_⟩
    ext i
    by_cases hij : i = j
    · subst hij; simp [hj_in]
    · have hi := congrArg Subtype.val (hother i hij)
      dsimp only at hi
      simp only [Finset.mem_insert, hij, false_or]
      by_cases h1 : i ∈ S.val <;> by_cases h2 : i ∈ S₂.val <;> simp_all
  · rintro ⟨hj_not, hins⟩
    refine ⟨fun i hij => ?_, ?_⟩
    · apply Subtype.ext
      dsimp only [stdLeeDegOfSet]
      have hmem : i ∈ S₂.val ↔ i ∈ S.val := by rw [← hins]; simp [hij]
      simp [hmem]
    · dsimp only [stdLeeDegOfSet]
      have hj_in : j ∈ S₂.val := by rw [← hins]; exact Finset.mem_insert_self _ _
      simp only [hj_not, hj_in, ↓reduceIte]; omega

private noncomputable def sl_fSad {S₁ S₂ : Finset (Fin n)} {a₀ : Fin n}
    (ha₀_not : a₀ ∉ S₁) (ha₀_ins : insert a₀ S₁ = S₂) (i : Fin n) :
    Cob1.crossingObj (R := R) (D.smoothingChoice (cubeState S₁) i) ⟶
      Cob1.crossingObj (R := R) (D.smoothingChoice (cubeState S₂) i) :=
  if hi : i = a₀ then
    have hnot : D.smoothingChoice (cubeState S₂) i = !D.smoothingChoice (cubeState S₁) i :=
      D.toPDCode.smoothingChoice_eq_not_smoothingChoice
        (hi ▸ cubeState_ne_of_insert ha₀_not ha₀_ins)
    Cob1.saddle (R := R) (D.smoothingChoice (cubeState S₁) i) ≫ eqToHom (by rw [hnot])
  else
    eqToHom (by
      rw [D.toPDCode.smoothingChoice_eq_smoothingChoice (cubeState_eq_of_insert ha₀_ins i hi)])

private noncomputable def sl_slotF (d₁ : ℤ)
    (S : {S : Finset (Fin n) // (#S : ℤ) = d₁ + D.negativeCrossingCount})
    (S₂ : {S : Finset (Fin n) // (#S : ℤ) = d₁ + 1 + D.negativeCrossingCount})
    {a₀ : Fin n} (ha₀_not : a₀ ∉ S.val) (ha₀_ins : insert a₀ S.val = S₂.val) (i : Fin n) :
    (((stdLeeK D hD R i).X (((stdLeeIdxEquiv D hD R d₁ S).fst).val i : ℤ)).X
      ((stdLeeIdxEquiv D hD R d₁ S).snd i)).X ⟶
    (((stdLeeK D hD R i).X (((stdLeeIdxEquiv D hD R (d₁ + 1) S₂).fst).val i : ℤ)).X
      ((stdLeeIdxEquiv D hD R (d₁ + 1) S₂).snd i)).X :=
  (if hij : i = a₀ then
    PlanarMultifunctor.matHomCast (X := (stdLeeK D hD R i).X) (Y := (stdLeeK D hD R i).X) rfl
      (by rw [hij]; exact ((stdLeeSlotCond D hD R d₁ S S₂ a₀).mpr ⟨ha₀_not, ha₀_ins⟩).right.symm)
      ((stdLeeK D hD R i).d ((stdLeeDegOfSet D hD d₁ S).val i : ℤ)
        (((stdLeeDegOfSet D hD d₁ S).val i : ℤ) + 1))
      ((stdLeeIdxEquiv D hD R d₁ S).snd i) ((stdLeeIdxEquiv D hD R (d₁ + 1) S₂).snd i)
  else
    PlanarMultifunctor.matHomCast (X := (stdLeeK D hD R i).X) (Y := (stdLeeK D hD R i).X) rfl
      (congrArg Subtype.val
        (((stdLeeSlotCond D hD R d₁ S S₂ a₀).mpr ⟨ha₀_not, ha₀_ins⟩).left i hij))
      (𝟙 ((stdLeeK D hD R i).X ((stdLeeDegOfSet D hD d₁ S).val i : ℤ)))
      ((stdLeeIdxEquiv D hD R d₁ S).snd i) ((stdLeeIdxEquiv D hD R (d₁ + 1) S₂).snd i)).f

private theorem sl_crossingSaddleMat_cast (i : Fin n)
    (m₁ m₂ : ℤ)
    (hm₁ : m₁ = (toOrientedTangleDiagram D hD).localLo i)
    (hm₂ : m₂ = (toOrientedTangleDiagram D hD).localLo i + 1)
    (h21 : m₁ + 1 = m₂)
    (u₁ : ((stdLeeK D hD R i).X m₁).ι) (u₂ : ((stdLeeK D hD R i).X m₂).ι)
    (hobj1 : ((stdLeeK D hD R i).X m₁).X u₁ =
      (toKaroubi (Cob1 R 2)).obj (Cob1.crossingObj ((toOrientedTangleDiagram D hD).overPair i)))
    (hobj2 : ((stdLeeK D hD R i).X m₂).X u₂ =
      (toKaroubi (Cob1 R 2)).obj (Cob1.crossingObj (!(toOrientedTangleDiagram D hD).overPair i))) :
    eqToHom (congrArg Karoubi.X hobj1).symm ≫
      (PlanarMultifunctor.matHomCast (X := (stdLeeK D hD R i).X) (Y := (stdLeeK D hD R i).X)
        rfl h21 ((stdLeeK D hD R i).d m₁ (m₁ + 1)) u₁ u₂).f ≫
      eqToHom (congrArg Karoubi.X hobj2) =
    Cob1.saddle (R := R) ((toOrientedTangleDiagram D hD).overPair i) := by
  let L := toOrientedTangleDiagram D hD
  subst hm₁; subst hm₂
  simp only [PlanarMultifunctor.matHomCast]
  have hd := crossingKaroubiComplex_d_lo (cob1LeePlanarAlgebra R) (L.overPair i) (L.localLo i)
  have hX1 := crossingKaroubiComplex_X_lo (cob1LeePlanarAlgebra R) (L.overPair i) (L.localLo i)
  have hX2 := crossingKaroubiComplex_X_hi (cob1LeePlanarAlgebra R) (L.overPair i) (L.localLo i)
  have hcon : ∀ (M₁ M₂ : Mat_ (Karoubi ((cob1LeePlanarAlgebra R).Cat 2)))
      (h1 : M₁ = crossingKaroubiObj0 (cob1LeePlanarAlgebra R) (L.overPair i))
      (h2 : M₂ = crossingKaroubiObj0 (cob1LeePlanarAlgebra R) (!L.overPair i))
      (φ : M₁ ⟶ M₂)
      (hφ : φ = eqToHom h1 ≫
        crossingSaddleMat (cob1LeePlanarAlgebra R) (L.overPair i) ≫ eqToHom h2.symm)
      (v₁ : M₁.ι) (v₂ : M₂.ι)
      (ho1 : M₁.X v₁ =
        (toKaroubi ((cob1LeePlanarAlgebra R).Cat 2)).obj (Cob1.crossingObj (L.overPair i)))
      (ho2 : M₂.X v₂ =
        (toKaroubi ((cob1LeePlanarAlgebra R).Cat 2)).obj (Cob1.crossingObj (!L.overPair i))),
      eqToHom (congrArg Karoubi.X ho1).symm ≫ (φ v₁ v₂).f ≫ eqToHom (congrArg Karoubi.X ho2) =
        Cob1.saddle (R := R) (L.overPair i) := by
    intro M₁ M₂ h1 h2 φ hφ v₁ v₂ ho1 ho2
    subst h1; subst h2; subst hφ
    have heq : (eqToHom rfl ≫
        crossingSaddleMat (cob1LeePlanarAlgebra R) (L.overPair i) ≫ eqToHom rfl) =
        crossingSaddleMat (cob1LeePlanarAlgebra R) (L.overPair i) := by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [heq]
    have htr : ∀ {A B : Cob1 R 2} (hA : A = A) (hB : B = B) (f : A ⟶ B),
        eqToHom hA ≫ f ≫ eqToHom hB = f := fun _ _ _ => by simp
    exact (htr _ _ _).trans (crossingSaddleMat_apply (cob1LeePlanarAlgebra R) _ v₁ v₂)
  exact hcon _ _ hX1 hX2 _ hd u₁ u₂ hobj1 hobj2

private theorem sl_slotEq_active (d₁ : ℤ)
    (S : {S : Finset (Fin n) // (#S : ℤ) = d₁ + D.negativeCrossingCount})
    (S₂ : {S : Finset (Fin n) // (#S : ℤ) = d₁ + 1 + D.negativeCrossingCount})
    {a₀ : Fin n} (ha₀_not : a₀ ∉ S.val) (ha₀_ins : insert a₀ S.val = S₂.val) :
    eqToHom (congrArg Karoubi.X (stdLeeSlotObj D hD R S.val d₁ S.property a₀)).symm ≫
      sl_slotF D hD R d₁ S S₂ ha₀_not ha₀_ins a₀ ≫
      eqToHom (congrArg Karoubi.X (stdLeeSlotObj D hD R S₂.val (d₁ + 1) S₂.property a₀)) =
    sl_fSad D R ha₀_not ha₀_ins a₀ := by
  let L := toOrientedTangleDiagram D hD
  dsimp only [sl_slotF, sl_fSad]
  rw [dite_eq_left rfl, dite_eq_left rfl]
  have hm1 : ((stdLeeDegOfSet D hD d₁ S).val a₀ : ℤ) = L.localLo a₀ := by
    dsimp only [stdLeeDegOfSet, L]; simp [ha₀_not]
  have hm2 : ((stdLeeDegOfSet D hD (d₁ + 1) S₂).val a₀ : ℤ) = L.localLo a₀ + 1 := by
    dsimp only [stdLeeDegOfSet, L]
    have hin : a₀ ∈ S₂.val := by rw [← ha₀_ins]; exact Finset.mem_insert_self _ _
    simp only [hin, ↓reduceIte]; omega
  have hsc1 : D.smoothingChoice (cubeState S.val) a₀ = L.overPair a₀ := by
    rw [D.toPDCode.smoothingChoice_of_true (cubeState_eq_true_iff.mpr ha₀_not), stdLee_over_eq]
  have hsc2 : D.smoothingChoice (cubeState S₂.val) a₀ = !L.overPair a₀ := by
    rw [D.toPDCode.smoothingChoice_of_false
      (cubeState_eq_false_iff.mpr (by rw [← ha₀_ins]; exact Finset.mem_insert_self _ _)),
      stdLee_over_eq]
  have hobj1' : ((stdLeeK D hD R a₀).X ((stdLeeDegOfSet D hD d₁ S).val a₀ : ℤ)).X
      ((stdLeeIdxEquiv D hD R d₁ S).snd a₀) =
      (toKaroubi (Cob1 R 2)).obj (Cob1.crossingObj (L.overPair a₀)) :=
    (stdLeeSlotObj D hD R S.val d₁ S.property a₀).trans (by rw [hsc1])
  have hobj2' :
      ((stdLeeK D hD R a₀).X ((stdLeeDegOfSet D hD (d₁ + 1) S₂).val a₀ : ℤ)).X
        ((stdLeeIdxEquiv D hD R (d₁ + 1) S₂).snd a₀) =
      (toKaroubi (Cob1 R 2)).obj (Cob1.crossingObj (!L.overPair a₀)) :=
    (stdLeeSlotObj D hD R S₂.val (d₁ + 1) S₂.property a₀).trans (by rw [hsc2])
  have hmain := sl_crossingSaddleMat_cast D hD R a₀ _ _ hm1 hm2
    (((stdLeeSlotCond D hD R d₁ S S₂ a₀).mpr ⟨ha₀_not, ha₀_ins⟩).right.symm)
    ((stdLeeIdxEquiv D hD R d₁ S).snd a₀) ((stdLeeIdxEquiv D hD R (d₁ + 1) S₂).snd a₀)
    hobj1' hobj2'
  have hcon2 : ∀ {A B C D' : Cob1 R 2} (hAC : A = C) (hBD : B = D') (f : A ⟶ B) (g : C ⟶ D'),
      eqToHom hAC.symm ≫ f ≫ eqToHom hBD = g →
      ∀ {A' B' : Cob1 R 2} (hAA' : A = A') (hBB' : B = B'),
      eqToHom hAA'.symm ≫ f ≫ eqToHom hBB' =
        eqToHom (hAA'.symm.trans hAC) ≫ g ≫ eqToHom (hBD.symm.trans hBB') := by
    intro A B C D' hAC hBD f g hfg A' B' hAA' hBB'
    subst hAC; subst hBD; subst hAA'; subst hBB'; simpa using hfg
  have hfin : ∀ (b₁ b₂ : Bool) (h1 : b₁ = L.overPair a₀) (h2 : b₂ = !L.overPair a₀)
      (hnot : b₂ = !b₁),
      eqToHom (congrArg Cob1.crossingObj h1) ≫ Cob1.saddle (R := R) (L.overPair a₀) ≫
        eqToHom (congrArg Cob1.crossingObj h2.symm) =
      Cob1.saddle (R := R) b₁ ≫ eqToHom (congrArg Cob1.crossingObj hnot.symm) := by
    intro b₁ b₂ h1 h2 hnot; subst h1; subst h2; simp
  exact (hcon2 (congrArg Karoubi.X hobj1') (congrArg Karoubi.X hobj2') _ _ hmain
    (congrArg Karoubi.X (stdLeeSlotObj D hD R S.val d₁ S.property a₀))
    (congrArg Karoubi.X (stdLeeSlotObj D hD R S₂.val (d₁ + 1) S₂.property a₀))).trans
    (hfin _ _ hsc1 hsc2 (D.toPDCode.smoothingChoice_eq_not_smoothingChoice
      (cubeState_ne_of_insert ha₀_not ha₀_ins)))

private theorem sl_slotEq_idle (d₁ : ℤ)
    (S : {S : Finset (Fin n) // (#S : ℤ) = d₁ + D.negativeCrossingCount})
    (S₂ : {S : Finset (Fin n) // (#S : ℤ) = d₁ + 1 + D.negativeCrossingCount})
    {a₀ : Fin n} (ha₀_not : a₀ ∉ S.val) (ha₀_ins : insert a₀ S.val = S₂.val)
    {i : Fin n} (hij : i ≠ a₀) :
    eqToHom (congrArg Karoubi.X (stdLeeSlotObj D hD R S.val d₁ S.property i)).symm ≫
      sl_slotF D hD R d₁ S S₂ ha₀_not ha₀_ins i ≫
      eqToHom (congrArg Karoubi.X (stdLeeSlotObj D hD R S₂.val (d₁ + 1) S₂.property i)) =
    sl_fSad D R ha₀_not ha₀_ins i := by
  dsimp only [sl_slotF, sl_fSad]
  rw [dite_eq_right hij, dite_eq_right hij]
  have hgen : ∀ (m₁ m₂ : ℤ) (hm : m₁ = m₂)
      (u₁ : ((stdLeeK D hD R i).X m₁).ι) (u₂ : ((stdLeeK D hD R i).X m₂).ι)
      (huniq : ∀ a b : ((stdLeeK D hD R i).X m₁).ι, a = b) (A B : Cob1 R 2)
      (hobj1 : ((stdLeeK D hD R i).X m₁).X u₁ = (toKaroubi (Cob1 R 2)).obj A)
      (hobj2 : ((stdLeeK D hD R i).X m₂).X u₂ = (toKaroubi (Cob1 R 2)).obj B),
      eqToHom (congrArg Karoubi.X hobj1).symm ≫
        (PlanarMultifunctor.matHomCast (X := (stdLeeK D hD R i).X) (Y := (stdLeeK D hD R i).X)
          rfl hm (𝟙 ((stdLeeK D hD R i).X m₁)) u₁ u₂).f ≫
        eqToHom (congrArg Karoubi.X hobj2) =
      eqToHom (by
        have hu : u₁ = hm ▸ u₂ := huniq _ _
        subst hm; subst hu
        exact congrArg Karoubi.X (hobj1.symm.trans hobj2)) := by
    intro m₁ m₂ hm u₁ u₂ huniq A B hobj1 hobj2
    subst hm
    have hu : u₁ = u₂ := huniq u₁ u₂
    subst hu
    simp only [PlanarMultifunctor.matHomCast, Mat_.id_apply_self, Karoubi.id_f]
    have hAB : A = B := congrArg Karoubi.X (hobj1.symm.trans hobj2)
    subst hAB
    have hp : ∀ {P₁ P₂ : Karoubi (Cob1 R 2)} (hP : P₁ = P₂), P₂.p = 𝟙 P₂.X →
        eqToHom (congrArg Karoubi.X hP).symm ≫ P₁.p ≫ eqToHom (congrArg Karoubi.X hP) =
          eqToHom rfl := by
      rintro P₁ _ rfl hp; simp [hp]
    exact hp hobj1 rfl
  exact hgen _ _ _ _ _ (fun a b =>
    ((stdLeeSlotUnique D hD R i ((stdLeeDegOfSet D hD d₁ S).val i)).uniq a).trans
    ((stdLeeSlotUnique D hD R i ((stdLeeDegOfSet D hD d₁ S).val i)).uniq b).symm) _ _
    (stdLeeSlotObj D hD R S.val d₁ S.property i)
    (stdLeeSlotObj D hD R S₂.val (d₁ + 1) S₂.property i)

private theorem stdLeeSlotEq (d₁ : ℤ)
    (S : {S : Finset (Fin n) // (#S : ℤ) = d₁ + D.negativeCrossingCount})
    (S₂ : {S : Finset (Fin n) // (#S : ℤ) = d₁ + 1 + D.negativeCrossingCount})
    {a₀ : Fin n} (ha₀_not : a₀ ∉ S.val) (ha₀_ins : insert a₀ S.val = S₂.val) :
    let PD := (toOrientedTangleDiagram D hD).toTangleDiagram.toPlanarDiagram
    eqToHom (congrArg Karoubi.X (stdLeeVertexObj D hD R d₁ S)).symm ≫
      (cob1LeePlanarAlgebra R).planarMap PD (sl_slotF D hD R d₁ S S₂ ha₀_not ha₀_ins) ≫
      eqToHom (congrArg Karoubi.X (stdLeeVertexObj D hD R (d₁ + 1) S₂)) =
    PD.planarMap (sl_fSad D R ha₀_not ha₀_ins) := by
  intro PD
  have hslot_i : ∀ i : Fin n,
      eqToHom (congrArg Karoubi.X (stdLeeSlotObj D hD R S.val d₁ S.property i)).symm ≫
        sl_slotF D hD R d₁ S S₂ ha₀_not ha₀_ins i ≫
        eqToHom (congrArg Karoubi.X (stdLeeSlotObj D hD R S₂.val (d₁ + 1) S₂.property i)) =
      sl_fSad D R ha₀_not ha₀_ins i := fun i => by
    by_cases hij : i = a₀
    · subst hij; exact sl_slotEq_active D hD R d₁ S S₂ ha₀_not ha₀_ins
    · exact sl_slotEq_idle D hD R d₁ S S₂ ha₀_not ha₀_ins hij
  have hpm_congr : ∀ {X₁ X₂ Y₁ Y₂ : Fin n → Cob1 R 2}
      (hX : X₁ = X₂) (hY : Y₁ = Y₂)
      (g₁ : ∀ i, X₁ i ⟶ Y₁ i) (g₂ : ∀ i, X₂ i ⟶ Y₂ i),
      (∀ i, eqToHom (congrFun hX i).symm ≫ g₁ i ≫ eqToHom (congrFun hY i) = g₂ i) →
      eqToHom (congrArg PD.applyObj hX).symm ≫ PD.planarMap g₁ ≫
        eqToHom (congrArg PD.applyObj hY) = PD.planarMap g₂ := by
    intro X₁ X₂ Y₁ Y₂ hX hY g₁ g₂ hg
    subst hX; subst hY
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hg ⊢
    congr 1; funext i; exact hg i
  exact hpm_congr
    (funext fun i => congrArg Karoubi.X (stdLeeSlotObj D hD R S.val d₁ S.property i))
    (funext fun i => congrArg Karoubi.X (stdLeeSlotObj D hD R S₂.val (d₁ + 1) S₂.property i))
    _ _ hslot_i

private noncomputable def sl_dLeeMat (d₁ : ℤ) :
    stdLeeMObj D hD R d₁ ⟶ stdLeeMObj D hD R (d₁ + 1) :=
  let L := toOrientedTangleDiagram D hD
  eqToHom (khovanovLeeComplex_X (cob1LeePlanarAlgebra R) L d₁).symm ≫
    (khovanovLeeComplex (cob1LeePlanarAlgebra R) L).d d₁ (d₁ + 1) ≫
    eqToHom (khovanovLeeComplex_X (cob1LeePlanarAlgebra R) L (d₁ + 1))

private theorem sl_comm_reduce (d₁ : ℤ)
    (h : (stdLeeCompIso0 D hD R d₁).hom ≫
        (eqToHom (stdLeeChainX D hD R d₁).symm ≫
          (leeChainComplex R (toOrientedTangleDiagram D hD)).d d₁ (d₁ + 1) ≫
          eqToHom (stdLeeChainX D hD R (d₁ + 1))) =
      (leeResolutionCube D.toPDCode R hD).cubeComplex.d (d₁ + D.negativeCrossingCount)
        (d₁ + 1 + D.negativeCrossingCount) ≫ (stdLeeCompIso0 D hD R (d₁ + 1)).hom) :
    (stdLeeCompIso D hD R d₁).hom ≫
        (leeChainComplex R (toOrientedTangleDiagram D hD)).d d₁ (d₁ + 1) =
      (standardLeeComplex D hD R).d d₁ (d₁ + 1) ≫ (stdLeeCompIso D hD R (d₁ + 1)).hom := by
  dsimp only [stdLeeCompIso, Iso.trans_hom, eqToIso.hom]
  rw [standardLeeComplex_d]
  have hcancel : ∀ {A B E F' : ModuleCat.{u} R}
      (hAB : A = B) (hEF : E = F') (f : B ⟶ E) (g : B ⟶ F'),
      f ≫ eqToHom hEF = g →
      eqToHom hAB ≫ f = eqToHom hAB ≫ g ≫ eqToHom hEF.symm := by
    rintro A _ E _ rfl rfl f g hfg; simpa using hfg
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    ← Category.assoc ((leeResolutionCube D.toPDCode R hD).cubeComplex.d _ _)]
  exact hcancel (standardLeeComplex_X D hD R d₁) (stdLeeChainX D hD R (d₁ + 1)) _ _
    (by simpa only [Category.assoc] using h)

private theorem sl_comm_lhs_expand (d₁ : ℤ)
    (S : {S : Finset (Fin n) // (#S : ℤ) = d₁ + D.negativeCrossingCount})
    (S₂ : {S : Finset (Fin n) // (#S : ℤ) = d₁ + 1 + D.negativeCrossingCount})
    (x : (leeResolutionCube D.toPDCode R hD).obj S.val) :
    (((leeResolutionCube D.toPDCode R hD).cubeComplexι S ≫ (stdLeeCompIso0 D hD R d₁).hom ≫
        (eqToHom (stdLeeChainX D hD R d₁).symm ≫
          (leeChainComplex R (toOrientedTangleDiagram D hD)).d d₁ (d₁ + 1) ≫
          eqToHom (stdLeeChainX D hD R (d₁ + 1)))) x
      (stdLeeIdxEquiv D hD R (d₁ + 1) S₂)).val =
      (stdLeeVertexEquivObj D hD R d₁ S x).val ≫
        (sl_dLeeMat D hD R d₁ (stdLeeIdxEquiv D hD R d₁ S)
          (stdLeeIdxEquiv D hD R (d₁ + 1) S₂)).f := by
  let L := toOrientedTangleDiagram D hD
  let MObj := stdLeeMObj D hD R
  have hd_conj :
      eqToHom (stdLeeChainX D hD R d₁).symm ≫ (leeChainComplex R L).d d₁ (d₁ + 1) ≫
        eqToHom (stdLeeChainX D hD R (d₁ + 1)) =
      eqToHom (leeTQFT_obj R (MObj d₁)).symm ≫ (leeTQFT R).map (sl_dLeeMat D hD R d₁) ≫
        eqToHom (leeTQFT_obj R (MObj (d₁ + 1))) := by
    rw [leeChainComplex_d]
    have hmap_eq : (leeTQFT R).map (sl_dLeeMat D hD R d₁) =
        eqToHom (congrArg (leeTQFT R).obj
            (khovanovLeeComplex_X (cob1LeePlanarAlgebra R) L d₁)).symm ≫
          (leeTQFT R).map ((khovanovLeeComplex (cob1LeePlanarAlgebra R) L).d d₁ (d₁ + 1)) ≫
          eqToHom (congrArg (leeTQFT R).obj
            (khovanovLeeComplex_X (cob1LeePlanarAlgebra R) L (d₁ + 1))) := by
      have hgen : ∀ {A B C' D' : Mat_ (Karoubi (Cob1 R 0))}
          (hAB : A = B) (hCD : C' = D') (f : B ⟶ C'),
          (leeTQFT R).map (eqToHom hAB ≫ f ≫ eqToHom hCD) =
            eqToHom (congrArg (leeTQFT R).obj hAB) ≫ (leeTQFT R).map f ≫
              eqToHom (congrArg (leeTQFT R).obj hCD) := by
        rintro A _ C' _ rfl rfl f; simp
      exact hgen (khovanovLeeComplex_X (cob1LeePlanarAlgebra R) L d₁).symm
        (khovanovLeeComplex_X (cob1LeePlanarAlgebra R) L (d₁ + 1))
        ((khovanovLeeComplex (cob1LeePlanarAlgebra R) L).d d₁ (d₁ + 1))
    rw [hmap_eq]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  rw [hd_conj, ← Category.assoc]
  -- Unfold composition in `ModuleCat R` to apply the conjugated `leeTQFT` map to the image of `x`.
  change ((eqToHom (leeTQFT_obj R (MObj d₁)).symm ≫ (leeTQFT R).map (sl_dLeeMat D hD R d₁) ≫
      eqToHom (leeTQFT_obj R (MObj (d₁ + 1))))
    (((leeResolutionCube D.toPDCode R hD).cubeComplexι S ≫ (stdLeeCompIso0 D hD R d₁).hom) x)
      (stdLeeIdxEquiv D hD R (d₁ + 1) S₂)).val = _
  rw [leeTQFT_map_apply, Finset.sum_eq_single (stdLeeIdxEquiv D hD R d₁ S)]
  · rw [stdLeeCompIso0_apply D hD R d₁ S x S, dite_eq_left rfl]
  · intro p₁ _ hp₁
    let V := (stdLeeIdxEquiv D hD R d₁).symm p₁
    have hV : stdLeeIdxEquiv D hD R d₁ V = p₁ := (stdLeeIdxEquiv D hD R d₁).apply_symm_apply p₁
    rw [← hV, stdLeeCompIso0_apply D hD R d₁ S x V,
      dite_eq_right (fun h => hp₁ (by rw [← hV, h])), zero_comp]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [Invertible (2 : R)] in
private theorem sl_comm_cube_ι_d (d₁ : ℤ)
    (S : {S : Finset (Fin n) // (#S : ℤ) = d₁ + D.negativeCrossingCount}) :
    let Fcube := leeResolutionCube D.toPDCode R hD
    Fcube.cubeComplexι S ≫
      Fcube.cubeComplex.d (d₁ + D.negativeCrossingCount) (d₁ + 1 + D.negativeCrossingCount) =
      ∑ a : (S.valᶜ : Finset (Fin n)), ((-1 : ℤ) ^ #{b ∈ S.val | b < a.val}) •
        Fcube.map (homOfLE (S.val.subset_insert a.val)) ≫
          Fcube.cubeComplexι ⟨insert a.val S.val, by
            rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp a.property),
              Nat.cast_succ, S.property]
            omega⟩ := by
  intro Fcube
  have hr1 : d₁ + 1 + D.negativeCrossingCount = (d₁ + D.negativeCrossingCount) + 1 := by omega
  have h := Fcube.ι_cubeComplex_d S
  have hcon : ∀ (r₁ r₂ : ℤ) (hr : r₁ = r₂),
      (Fcube.cubeComplexι S ≫ Fcube.cubeComplex.d (d₁ + D.negativeCrossingCount) r₁) ≫
        (Fcube.cubeComplex.XIsoOfEq hr).hom =
      Fcube.cubeComplexι S ≫ Fcube.cubeComplex.d (d₁ + D.negativeCrossingCount) r₂ := by
    intro r₁ r₂ hr; subst hr; simp
  have h2 := congrArg (· ≫ (Fcube.cubeComplex.XIsoOfEq hr1.symm).hom) h
  rw [hcon _ _ hr1.symm] at h2
  rw [h2, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Preadditive.zsmul_comp, Category.assoc, Fcube.cubeComplexι_comp_XIsoOfEq_hom]

private theorem sl_comm_rhs_expand (d₁ : ℤ)
    (S : {S : Finset (Fin n) // (#S : ℤ) = d₁ + D.negativeCrossingCount})
    (S₂ : {S : Finset (Fin n) // (#S : ℤ) = d₁ + 1 + D.negativeCrossingCount})
    (x : (leeResolutionCube D.toPDCode R hD).obj S.val) :
    let Fcube := leeResolutionCube D.toPDCode R hD
    ((Fcube.cubeComplexι S ≫
        Fcube.cubeComplex.d (d₁ + D.negativeCrossingCount) (d₁ + 1 + D.negativeCrossingCount) ≫
        (stdLeeCompIso0 D hD R (d₁ + 1)).hom) x (stdLeeIdxEquiv D hD R (d₁ + 1) S₂)).val =
      if hsub : ∃ a : (S.valᶜ : Finset (Fin n)), insert a.val S.val = S₂.val then
        let a := hsub.choose
        ((-1 : ℤ) ^ #{b ∈ S.val | b < a.val}) •
          (stdLeeVertexEquivObj D hD R (d₁ + 1) S₂
            (cast (congrArg (fun U : Finset (Fin n) => (Fcube.obj U : Type u)) hsub.choose_spec)
              ((Fcube.map (homOfLE (S.val.subset_insert a.val))) x))).val
      else 0 := by
  classical
  intro Fcube
  let MObj := stdLeeMObj D hD R
  rw [← Category.assoc, sl_comm_cube_ι_d D hD R d₁ S, Preadditive.sum_comp]
  have hsum_apply : ∀ (s : Finset (S.valᶜ : Finset (Fin n)))
      (g : (S.valᶜ : Finset (Fin n)) →
        (Fcube.obj S.val ⟶
          ModuleCat.of R (∀ p : (MObj (d₁ + 1)).ι,
            leeKaroubiSubmodule R ((MObj (d₁ + 1)).X p)))),
      ((∑ a ∈ s, g a) x (stdLeeIdxEquiv D hD R (d₁ + 1) S₂)).val =
        ∑ a ∈ s, (g a x (stdLeeIdxEquiv D hD R (d₁ + 1) S₂)).val := by
    intro s g
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  have hzsmul : ∀ (m : ℤ)
      (φ : Fcube.obj S.val ⟶
        ModuleCat.of R (∀ p : (MObj (d₁ + 1)).ι,
          leeKaroubiSubmodule R ((MObj (d₁ + 1)).X p))),
      ((m • φ) x (stdLeeIdxEquiv D hD R (d₁ + 1) S₂)).val =
        m • (φ x (stdLeeIdxEquiv D hD R (d₁ + 1) S₂)).val := by
    intro m φ
    induction m using Int.induction_on with
    | zero => rw [zero_zsmul, zero_zsmul]; rfl
    | succ k ih => rw [add_zsmul, one_zsmul, add_zsmul, one_zsmul, ← ih]; rfl
    | pred k ih =>
      rw [sub_eq_add_neg, add_zsmul, neg_one_zsmul, add_zsmul, neg_one_zsmul, ← ih]; rfl
  rw [hsum_apply]
  by_cases hsub : ∃ a : (S.valᶜ : Finset (Fin n)), insert a.val S.val = S₂.val
  · rw [dite_eq_left hsub]
    let a₀ := hsub.choose
    rw [Finset.sum_eq_single a₀]
    · rw [Preadditive.zsmul_comp, Category.assoc]
      have hS₂_eq : (⟨insert a₀.val S.val, by
          rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp a₀.property),
            Nat.cast_succ, S.property]
          omega⟩ :
          {U : Finset (Fin n) // (#U : ℤ) = d₁ + 1 + D.negativeCrossingCount}) = S₂ :=
        Subtype.ext hsub.choose_spec
      -- Rewrite scalar-multiple morphism application to match `hzsmul`.
      change ((((-1 : ℤ) ^ #{b ∈ S.val | b < a₀.val}) •
        (Fcube.map (homOfLE (S.val.subset_insert a₀.val)) ≫
          (Fcube.cubeComplexι ⟨insert a₀.val S.val, _⟩ ≫
            (stdLeeCompIso0 D hD R (d₁ + 1)).hom))) x
            (stdLeeIdxEquiv D hD R (d₁ + 1) S₂)).val = _
      rw [hzsmul]
      congr 1
      -- Unfold composition in `ModuleCat R` to apply `stdLeeCompIso0_apply`.
      change ((Fcube.cubeComplexι ⟨insert a₀.val S.val, _⟩ ≫ (stdLeeCompIso0 D hD R (d₁ + 1)).hom)
        ((Fcube.map (homOfLE (S.val.subset_insert a₀.val))) x)
          (stdLeeIdxEquiv D hD R (d₁ + 1) S₂)).val = _
      rw [stdLeeCompIso0_apply D hD R (d₁ + 1) _ _ S₂, dite_eq_left hS₂_eq]
      congr 2
      have hcast : ∀ (U₁ U₂ : {U : Finset (Fin n) //
          (#U : ℤ) = d₁ + 1 + D.negativeCrossingCount})
          (hU : U₁ = U₂) (y : Fcube.obj U₁.val),
          hU ▸ y = cast (congrArg (fun V : Finset (Fin n) => (Fcube.obj V : Type u))
            (congrArg Subtype.val hU)) y := by
        rintro U _ rfl y; rfl
      exact hcast _ _ hS₂_eq _
    · intro a _ hne
      rw [Preadditive.zsmul_comp, Category.assoc, hzsmul]
      have hS₂_ne : (⟨insert a.val S.val, by
          rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp a.property),
            Nat.cast_succ, S.property]
          omega⟩ :
          {U : Finset (Fin n) // (#U : ℤ) = d₁ + 1 + D.negativeCrossingCount}) ≠ S₂ := by
        intro heq
        have hins : insert a.val S.val = insert a₀.val S.val :=
          (congrArg Subtype.val heq).trans hsub.choose_spec.symm
        have hmem : a.val ∈ insert a₀.val S.val := by rw [← hins]; exact Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp hmem with h1 | h2
        · exact hne (Subtype.ext h1)
        · exact Finset.mem_compl.mp a.property h2
      -- Unfold composition in `ModuleCat R` to apply `stdLeeCompIso0_apply`.
      change ((-1 : ℤ) ^ #{b ∈ S.val | b < a.val}) •
        ((Fcube.cubeComplexι ⟨insert a.val S.val, _⟩ ≫ (stdLeeCompIso0 D hD R (d₁ + 1)).hom)
          ((Fcube.map (homOfLE (S.val.subset_insert a.val))) x)
            (stdLeeIdxEquiv D hD R (d₁ + 1) S₂)).val = 0
      rw [stdLeeCompIso0_apply D hD R (d₁ + 1) _ _ S₂, dite_eq_right hS₂_ne, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dite_eq_right hsub]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Preadditive.zsmul_comp, Category.assoc, hzsmul]
    have hS₂_ne : (⟨insert a.val S.val, by
        rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp a.property),
          Nat.cast_succ, S.property]
        omega⟩ :
        {U : Finset (Fin n) // (#U : ℤ) = d₁ + 1 + D.negativeCrossingCount}) ≠ S₂ :=
      fun heq => hsub ⟨a, congrArg Subtype.val heq⟩
    -- Unfold composition in `ModuleCat R` to apply `stdLeeCompIso0_apply`.
    change ((-1 : ℤ) ^ #{b ∈ S.val | b < a.val}) •
      ((Fcube.cubeComplexι ⟨insert a.val S.val, _⟩ ≫ (stdLeeCompIso0 D hD R (d₁ + 1)).hom)
        ((Fcube.map (homOfLE (S.val.subset_insert a.val))) x)
          (stdLeeIdxEquiv D hD R (d₁ + 1) S₂)).val = 0
    rw [stdLeeCompIso0_apply D hD R (d₁ + 1) _ _ S₂, dite_eq_right hS₂_ne, smul_zero]

private theorem sl_comm_dLeeMat_sum (d₁ : ℤ)
    (S : {S : Finset (Fin n) // (#S : ℤ) = d₁ + D.negativeCrossingCount})
    (S₂ : {S : Finset (Fin n) // (#S : ℤ) = d₁ + 1 + D.negativeCrossingCount}) :
    let L := toOrientedTangleDiagram D hD
    let PD := L.toTangleDiagram.toPlanarDiagram
    let K := stdLeeK D hD R
    (sl_dLeeMat D hD R d₁ (stdLeeIdxEquiv D hD R d₁ S)
        (stdLeeIdxEquiv D hD R (d₁ + 1) S₂)).f =
      ∑ j : Fin n,
        (((cob1LeePlanarAlgebra R).planarKaroubiMultifunctor PD).slotOp L.localLo L.localHi
          (fun i m => 𝟙 ((K i).X m)) j 1 (fun m => (K j).d m (m + 1)) d₁ (d₁ + 1)
          (stdLeeIdxEquiv D hD R d₁ S) (stdLeeIdxEquiv D hD R (d₁ + 1) S₂)).f := by
  intro L PD K
  have hpd : sl_dLeeMat D hD R d₁ =
      ∑ j : Fin n,
        ((cob1LeePlanarAlgebra R).planarKaroubiMultifunctor PD).slotOp L.localLo L.localHi
          (fun i m => 𝟙 ((K i).X m)) j 1 (fun m => (K j).d m (m + 1)) d₁ (d₁ + 1) :=
    khovanovLeeComplex_d_succ (cob1LeePlanarAlgebra R) L d₁
  rw [hpd]
  have hmat_sum : ∀ (s : Finset (Fin n)) (h : Fin n → (stdLeeMObj D hD R d₁ ⟶
      stdLeeMObj D hD R (d₁ + 1))),
      ((∑ j ∈ s, h j) (stdLeeIdxEquiv D hD R d₁ S) (stdLeeIdxEquiv D hD R (d₁ + 1) S₂)).f =
        ∑ j ∈ s, (h j (stdLeeIdxEquiv D hD R d₁ S) (stdLeeIdxEquiv D hD R (d₁ + 1) S₂)).f := by
    intro s h
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Mat_.add_apply, ← ih]; rfl
  exact hmat_sum Finset.univ _

private theorem sl_comm_saddle_pd {S₁ S₂ : Finset (Fin n)} {a₀ : Fin n}
    (ha₀_not : a₀ ∉ S₁) (ha₀_ins : insert a₀ S₁ = S₂)
    (xS : LeeAlgebra.CircleTensor R (D.ResolvedCircle (cubeState S₁)))
    (c₂ : Fin ((toOrientedTangleDiagram D hD).toTangleDiagram.toPlanarDiagram.applyObj
      (fun i => Cob1.crossingObj (R := R) (D.smoothingChoice (cubeState S₂) i))).smoothing.circles →
      Color) :
    let PD := (toOrientedTangleDiagram D hD).toTangleDiagram.toPlanarDiagram
    let Ss : Fin n → Cob1 R 2 := fun i => Cob1.crossingObj (D.smoothingChoice (cubeState S₁) i)
    let St : Fin n → Cob1 R 2 := fun i => Cob1.crossingObj (D.smoothingChoice (cubeState S₂) i)
    closedHomEquivColorFun R (PD.applyObj St)
      ((closedHomEquivColorFun R (PD.applyObj Ss)).symm
        (fun c => LeeAlgebra.circleEquivColorFun R (D.ResolvedCircle (cubeState S₁)) xS
          (c ∘ stdLeeCircEquiv D hD R (cubeState S₁))) ≫
        PD.planarMap (sl_fSad D R ha₀_not ha₀_ins)) c₂ =
    LeeAlgebra.circleEquivColorFun R (D.ResolvedCircle (cubeState S₂))
      (leeResolutionEdgeMap D.toPDCode
        (cubeState_eq_of_insert ha₀_ins) (cubeState_ne_of_insert ha₀_not ha₀_ins) R
        (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two
          (cubeState_eq_of_insert ha₀_ins) (cubeState_ne_of_insert ha₀_not ha₀_ins)) xS)
      (c₂ ∘ stdLeeCircEquiv D hD R (cubeState S₂)) := by
  intro PD Ss St
  have hPD_eq : PD = (toTangleDiagramOfPDCode D.toPDCode hD).toPlanarDiagram :=
    congrArg TangleDiagram.toPlanarDiagram (toOrientedTangleDiagram_toTangleDiagram D hD)
  have h := cob1_planarSaddle_action R D.toPDCode hD
    (cubeState_eq_of_insert ha₀_ins) (cubeState_ne_of_insert ha₀_not ha₀_ins) xS
  have hgen_pd : ∀ (PD' : PlanarDiagram 0 n)
      (hP : PD' = (toTangleDiagramOfPDCode D.toPDCode hD).toPlanarDiagram)
      (c₂' : Fin (PD'.applyObj St).smoothing.circles → Color),
      closedHomEquivColorFun R (PD'.applyObj St)
        ((closedHomEquivColorFun R (PD'.applyObj Ss)).symm
          (fun c => LeeAlgebra.circleEquivColorFun R (D.ResolvedCircle (cubeState S₁)) xS
            (c ∘ ((resolvedCircleEquivGluedCircles D.toPDCode hD (cubeState S₁)).trans
              (Equiv.cast (by rw [hP]))))) ≫
          PD'.planarMap (sl_fSad D R ha₀_not ha₀_ins)) c₂' =
      LeeAlgebra.circleEquivColorFun R (D.ResolvedCircle (cubeState S₂))
        (leeResolutionEdgeMap D.toPDCode
          (cubeState_eq_of_insert ha₀_ins) (cubeState_ne_of_insert ha₀_not ha₀_ins) R
          (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two
            (cubeState_eq_of_insert ha₀_ins) (cubeState_ne_of_insert ha₀_not ha₀_ins)) xS)
        (c₂' ∘ ((resolvedCircleEquivGluedCircles D.toPDCode hD (cubeState S₂)).trans
          (Equiv.cast (by rw [hP])))) := by
    rintro PD' rfl c₂'
    simp only [Equiv.cast_refl, Equiv.trans_refl]
    refine (congrArg
      (fun g : ∀ i : Fin n, Ss i ⟶ St i =>
        closedHomEquivColorFun R
          ((toTangleDiagramOfPDCode D.toPDCode hD).toPlanarDiagram.applyObj St)
          ((closedHomEquivColorFun R
              ((toTangleDiagramOfPDCode D.toPDCode hD).toPlanarDiagram.applyObj Ss)).symm
            (fun c => LeeAlgebra.circleEquivColorFun R (D.ResolvedCircle (cubeState S₁)) xS
              (c ∘ resolvedCircleEquivGluedCircles D.toPDCode hD (cubeState S₁))) ≫
            (toTangleDiagramOfPDCode D.toPDCode hD).toPlanarDiagram.planarMap g) c₂')
      (funext fun i => ?_)).trans (h c₂')
    by_cases hi : i = a₀
    · subst hi; rfl
    · dsimp only [sl_fSad]; rw [dite_eq_right hi, dite_eq_right hi]
  exact hgen_pd PD hPD_eq c₂

private theorem sl_comm_rhs_eval (d₁ : ℤ)
    (S : {S : Finset (Fin n) // (#S : ℤ) = d₁ + D.negativeCrossingCount})
    (S₂ : {S : Finset (Fin n) // (#S : ℤ) = d₁ + 1 + D.negativeCrossingCount})
    {a₀ : Fin n} (ha₀_not : a₀ ∉ S.val) (ha₀_ins : insert a₀ S.val = S₂.val)
    (x : (leeResolutionCube D.toPDCode R hD).obj S.val)
    (c₂ : Fin ((toOrientedTangleDiagram D hD).toTangleDiagram.toPlanarDiagram.applyObj
      (fun i => Cob1.crossingObj (R := R)
        (D.smoothingChoice (cubeState S₂.val) i))).smoothing.circles →
      Color) :
    let Fcube := leeResolutionCube D.toPDCode R hD
    let PD := (toOrientedTangleDiagram D hD).toTangleDiagram.toPlanarDiagram
    let St : Fin n → Cob1 R 2 := fun i => Cob1.crossingObj (D.smoothingChoice (cubeState S₂.val) i)
    let xS : LeeAlgebra.CircleTensor R (D.ResolvedCircle (cubeState S.val)) :=
      (eqToIso (leeResolutionCube_obj D.toPDCode R hD S.val)).hom x
    closedHomEquivColorFun R (PD.applyObj St)
      ((stdLeeVertexEquivObj D hD R (d₁ + 1) S₂
        (cast (congrArg (fun U : Finset (Fin n) => (Fcube.obj U : Type u)) ha₀_ins)
          ((Fcube.map (homOfLE (S.val.subset_insert a₀))) x))).val ≫
        eqToHom (congrArg Karoubi.X (stdLeeVertexObj D hD R (d₁ + 1) S₂))) c₂ =
    cubeVertexSign D S₂.val •
      LeeAlgebra.circleEquivColorFun R (D.ResolvedCircle (cubeState S₂.val))
        (leeResolutionEdgeMap D.toPDCode
          (cubeState_eq_of_insert ha₀_ins) (cubeState_ne_of_insert ha₀_not ha₀_ins) R
          (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two
            (cubeState_eq_of_insert ha₀_ins) (cubeState_ne_of_insert ha₀_not ha₀_ins)) xS)
        (c₂ ∘ stdLeeCircEquiv D hD R (cubeState S₂.val)) := by
  intro Fcube PD St xS
  dsimp only [stdLeeVertexEquivObj, stdLeeVertexEquiv, LinearEquiv.trans_apply,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, LinearEquiv.apply_symm_apply]
  simp only [Pi.smul_apply, LinearEquiv.funCongrLeft_apply]
  congr 1
  have hmap := leeResolutionCube_map_insert D.toPDCode R hD ha₀_not
  have hcast_eq : ∀ (U : Finset (Fin n)) (hU : insert a₀ S.val = U),
      (eqToIso (leeResolutionCube_obj D.toPDCode R hD U)).hom
        (cast (congrArg (fun V : Finset (Fin n) => (Fcube.obj V : Type u)) hU)
          ((Fcube.map (homOfLE (S.val.subset_insert a₀))) x)) =
      leeResolutionEdgeMap D.toPDCode
        (cubeState_eq_of_insert hU) (cubeState_ne_of_insert ha₀_not hU) R
        (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two
          (cubeState_eq_of_insert hU) (cubeState_ne_of_insert ha₀_not hU)) xS := by
    intro U hU; subst hU
    have h1 :
        (Fcube.map (homOfLE (S.val.subset_insert a₀)) ≫
          eqToHom (leeResolutionCube_obj D.toPDCode R hD (insert a₀ S.val))) =
        eqToHom (leeResolutionCube_obj D.toPDCode R hD S.val) ≫
          ModuleCat.ofHom (leeResolutionEdgeMap D.toPDCode
            (cubeState_eq_of_insert rfl) (cubeState_ne_of_insert ha₀_not rfl) R
            (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two
              (cubeState_eq_of_insert rfl) (cubeState_ne_of_insert ha₀_not rfl))) := by
      rw [hmap, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    exact congrArg (fun φ : Fcube.obj S.val ⟶
        ModuleCat.of R (LeeAlgebra.CircleTensor R
          (D.ResolvedCircle (cubeState (insert a₀ S.val)))) => φ x) h1
  exact congrArg
    (fun y => LeeAlgebra.circleEquivColorFun R _ y (c₂ ∘ stdLeeCircEquiv D hD R _))
    (hcast_eq S₂.val ha₀_ins)

private theorem sl_comm_insert_case (d₁ : ℤ)
    (S : {S : Finset (Fin n) // (#S : ℤ) = d₁ + D.negativeCrossingCount})
    (S₂ : {S : Finset (Fin n) // (#S : ℤ) = d₁ + 1 + D.negativeCrossingCount})
    {a₀ : Fin n} (ha₀_not : a₀ ∉ S.val) (ha₀_ins : insert a₀ S.val = S₂.val)
    (x : (leeResolutionCube D.toPDCode R hD).obj S.val) :
    let Fcube := leeResolutionCube D.toPDCode R hD
    let L := toOrientedTangleDiagram D hD
    let PD := L.toTangleDiagram.toPlanarDiagram
    let K := stdLeeK D hD R
    (stdLeeVertexEquivObj D hD R d₁ S x).val ≫
      (((cob1LeePlanarAlgebra R).planarKaroubiMultifunctor PD).slotOp L.localLo L.localHi
        (fun i m => 𝟙 ((K i).X m)) a₀ 1 (fun m => (K a₀).d m (m + 1)) d₁ (d₁ + 1)
        (stdLeeIdxEquiv D hD R d₁ S) (stdLeeIdxEquiv D hD R (d₁ + 1) S₂)).f =
    ((-1 : ℤ) ^ #{b ∈ S.val | b < a₀}) •
      (stdLeeVertexEquivObj D hD R (d₁ + 1) S₂
        (cast (congrArg (fun U : Finset (Fin n) => (Fcube.obj U : Type u)) ha₀_ins)
          ((Fcube.map (homOfLE (S.val.subset_insert a₀))) x))).val := by
  intro Fcube L PD K
  let MObj := stdLeeMObj D hD R
  rw [PlanarMultifunctor.slotOp_apply,
    dite_eq_left ((stdLeeSlotCond D hD R d₁ S S₂ a₀).mpr ⟨ha₀_not, ha₀_ins⟩)]
  have hzsmul_f : ∀ {X Y : Karoubi (Cob1 R 0)} (m : ℤ) (g : X ⟶ Y), (m • g).f = m • g.f := by
    intro X Y m g
    induction m using Int.induction_on with
    | zero => simp
    | succ t ih =>
      rw [add_zsmul, one_zsmul, add_zsmul, one_zsmul]; exact congrArg (· + g.f) ih
    | pred t ih =>
      rw [sub_eq_add_neg, add_zsmul, neg_one_zsmul, add_zsmul, neg_one_zsmul]
      exact congrArg (· + (-g.f)) ih
  trans (koszulSign (fun i => ((stdLeeDegOfSet D hD d₁ S).val i : ℤ)) a₀ 1 •
    (((stdLeeVertexEquivObj D hD R d₁ S x).val ≫
        (cob1LeePlanarAlgebra R).planarMap PD (sl_slotF D hD R d₁ S S₂ ha₀_not ha₀_ins)) :
      Cob1.emptyObj (R := R) ⟶
        ((MObj (d₁ + 1)).X (stdLeeIdxEquiv D hD R (d₁ + 1) S₂)).X))
  · refine (congrArg ((stdLeeVertexEquivObj D hD R d₁ S x).val ≫ ·)
      ((hzsmul_f _ _).trans (congrArg _
        (LeePlanarAlgebra.planarKaroubiMap_f (cob1LeePlanarAlgebra R) PD _)))).trans ?_
    refine (Preadditive.comp_zsmul (C := Cob1 R 0) _ _ _).trans ?_
    congr 2
    refine congrArg ((cob1LeePlanarAlgebra R).planarMap PD) (funext fun i => ?_)
    by_cases hij : i = a₀
    · subst hij; rfl
    · dsimp only [sl_slotF]; rw [dite_eq_right hij, dite_eq_right hij]; rfl
  have hcomp_eq : ∀ {A B : Cob1 R 0} (hAB : A = B) (u v : Cob1.emptyObj ⟶ A),
      u ≫ eqToHom hAB = v ≫ eqToHom hAB → u = v := by
    intro A B hAB u v h; subst hAB; simpa using h
  apply hcomp_eq (congrArg Karoubi.X (stdLeeVertexObj D hD R (d₁ + 1) S₂))
  rw [Preadditive.zsmul_comp, Preadditive.zsmul_comp]
  let Ss : Fin n → Cob1 R 2 := fun i => Cob1.crossingObj (D.smoothingChoice (cubeState S.val) i)
  let St : Fin n → Cob1 R 2 := fun i => Cob1.crossingObj (D.smoothingChoice (cubeState S₂.val) i)
  let xS : LeeAlgebra.CircleTensor R (D.ResolvedCircle (cubeState S.val)) :=
    (eqToIso (leeResolutionCube_obj D.toPDCode R hD S.val)).hom x
  have hleft_simp :
      ((stdLeeVertexEquivObj D hD R d₁ S x).val ≫
          (cob1LeePlanarAlgebra R).planarMap PD (sl_slotF D hD R d₁ S S₂ ha₀_not ha₀_ins)) ≫
        eqToHom (congrArg Karoubi.X (stdLeeVertexObj D hD R (d₁ + 1) S₂)) =
      cubeVertexSign D S.val •
        ((closedHomEquivColorFun R (PD.applyObj Ss)).symm
          (fun c => LeeAlgebra.circleEquivColorFun R (D.ResolvedCircle (cubeState S.val)) xS
            (c ∘ stdLeeCircEquiv D hD R (cubeState S.val))) ≫
          PD.planarMap (sl_fSad D R ha₀_not ha₀_ins)) := by
    have hv : (stdLeeVertexEquivObj D hD R d₁ S x).val =
        (cubeVertexSign D S.val •
          (closedHomEquivColorFun R (PD.applyObj Ss)).symm
            (fun c => LeeAlgebra.circleEquivColorFun R (D.ResolvedCircle (cubeState S.val)) xS
              (c ∘ stdLeeCircEquiv D hD R (cubeState S.val)))) ≫
          eqToHom (congrArg Karoubi.X (stdLeeVertexObj D hD R d₁ S)).symm := by
      dsimp only [stdLeeVertexEquivObj, stdLeeVertexEquiv, LinearEquiv.trans_apply,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_zsmul]; rfl
    have hstep : ∀ {A B C' D' : Cob1 R 0} (u : Cob1.emptyObj ⟶ A) (e₁ : A ⟶ B)
        (g : B ⟶ C') (e₂ : C' ⟶ D') (m : ℤ),
        (((m • u) ≫ e₁) ≫ g) ≫ e₂ = m • (u ≫ (e₁ ≫ g ≫ e₂)) := by
      intro A B C' D' u e₁ g e₂ m
      rw [Preadditive.zsmul_comp, Preadditive.zsmul_comp, Preadditive.zsmul_comp,
        Category.assoc, Category.assoc]
    exact (congrArg (fun u => (u ≫ (cob1LeePlanarAlgebra R).planarMap PD _) ≫
        eqToHom (congrArg Karoubi.X (stdLeeVertexObj D hD R (d₁ + 1) S₂))) hv).trans
      ((hstep _ _ _ _ _).trans
        (congrArg (fun f => cubeVertexSign D S.val • (_ ≫ f))
          (stdLeeSlotEq D hD R d₁ S S₂ ha₀_not ha₀_ins)))
  refine (congrArg (koszulSign (fun i => ((stdLeeDegOfSet D hD d₁ S).val i : ℤ)) a₀ 1 • ·)
    hleft_simp).trans ?_
  rw [smul_smul, mul_comm (koszulSign _ _ _)]
  have hdeg_eq : (fun i => ((stdLeeDegOfSet D hD d₁ S).val i : ℤ)) =
      fun i => (if i ∈ S.val then (1 : ℤ) else 0) -
        if D.crossingSign i = -1 then (1 : ℤ) else 0 := by
    funext i; dsimp only [stdLeeDegOfSet]; rw [stdLee_lo_eq]; split_ifs <;> omega
  rw [hdeg_eq, cubeVertexSign_koszul_compat D ha₀_not, mul_smul]
  apply (closedHomEquivColorFun R (PD.applyObj St)).injective
  rw [map_zsmul, map_zsmul, map_zsmul]
  funext c₂
  simp only [Pi.smul_apply]
  rw [sl_comm_saddle_pd D hD R ha₀_not ha₀_ins xS c₂,
    sl_comm_rhs_eval D hD R d₁ S S₂ ha₀_not ha₀_ins x c₂, ha₀_ins]

private theorem stdLeeCompIso_comm (d₁ d₂ : ℤ) (hrel : (ComplexShape.up ℤ).Rel d₁ d₂) :
    (stdLeeCompIso D hD R d₁).hom ≫
        (leeChainComplex R (toOrientedTangleDiagram D hD)).d d₁ d₂ =
      (standardLeeComplex D hD R).d d₁ d₂ ≫ (stdLeeCompIso D hD R d₂).hom := by
  classical
  have hd₂ : d₂ = d₁ + 1 := hrel.symm
  subst hd₂
  let L := toOrientedTangleDiagram D hD
  let PD := L.toTangleDiagram.toPlanarDiagram
  let Fcube := leeResolutionCube D.toPDCode R hD
  let K := stdLeeK D hD R
  apply sl_comm_reduce D hD R d₁
  refine Fcube.cubeComplex_hom_ext fun S => ?_
  apply ModuleCat.hom_ext
  apply LinearMap.ext; intro x
  funext p₂
  obtain ⟨S₂, rfl⟩ := (stdLeeIdxEquiv D hD R (d₁ + 1)).surjective p₂
  apply Subtype.ext
  rw [sl_comm_lhs_expand D hD R d₁ S S₂ x, sl_comm_rhs_expand D hD R d₁ S S₂ x,
    sl_comm_dLeeMat_sum D hD R d₁ S S₂]
  by_cases hsub : ∃ a : (S.valᶜ : Finset (Fin n)), insert a.val S.val = S₂.val
  · rw [dite_eq_left hsub]
    let a₀ := hsub.choose
    have ha₀_not : a₀.val ∉ S.val := Finset.mem_compl.mp a₀.property
    have ha₀_ins : insert a₀.val S.val = S₂.val := hsub.choose_spec
    rw [Finset.sum_eq_single a₀.val]
    · exact sl_comm_insert_case D hD R d₁ S S₂ ha₀_not ha₀_ins x
    · intro j _ hne
      rw [PlanarMultifunctor.slotOp_apply,
        dite_eq_right (mt (stdLeeSlotCond D hD R d₁ S S₂ j).mp fun ⟨h1, h2⟩ => hne (by
          have hmem : j ∈ insert a₀.val S.val := by
            rw [ha₀_ins, ← h2]; exact Finset.mem_insert_self _ _
          rcases Finset.mem_insert.mp hmem with h | h
          · exact h
          · exact absurd h h1))]
      rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dite_eq_right hsub]
    have hzero_sum :
        ∑ j : Fin n,
          (((cob1LeePlanarAlgebra R).planarKaroubiMultifunctor PD).slotOp L.localLo L.localHi
            (fun i m => 𝟙 ((K i).X m)) j 1 (fun m => (K j).d m (m + 1)) d₁ (d₁ + 1)
            (stdLeeIdxEquiv D hD R d₁ S) (stdLeeIdxEquiv D hD R (d₁ + 1) S₂)).f = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [PlanarMultifunctor.slotOp_apply,
        dite_eq_right (mt (stdLeeSlotCond D hD R d₁ S S₂ j).mp fun ⟨h1, h2⟩ =>
          hsub ⟨⟨j, Finset.mem_compl.mpr h1⟩, h2⟩)]
      rfl
    rw [hzero_sum]
    exact comp_zero

/-- **Standard Lee Complex Comparison Isomorphism**: over any commutative ring `R` with `2`
invertible, the standard `{1, X}`-basis Lee complex `standardLeeComplex D hD R` of any planar
`TauCeti.OrientedPDCode n` is isomorphic in `CochainComplex (ModuleCat.{u} R) ℤ` to
`leeChainComplex R (toOrientedTangleDiagram D hD)`. -/
noncomputable def standardLeeComplexIsoLeeChainComplex :
    standardLeeComplex D hD R ≅ leeChainComplex R (toOrientedTangleDiagram D hD) :=
  HomologicalComplex.Hom.isoOfComponents (stdLeeCompIso D hD R) (stdLeeCompIso_comm D hD R)

/-! ### Lee's `2^c` Degeneration Theorem for `standardLeeHomology` -/

/-- The standard `{1, X}`-basis Lee homology of a planar `TauCeti.OrientedPDCode n` is isomorphic
in every degree to `leeHomology R (toOrientedTangleDiagram D hD) d`. -/
noncomputable def standardLeeHomologyIsoLeeHomology (d : ℤ) :
    standardLeeHomology D hD R d ≅ leeHomology R (toOrientedTangleDiagram D hD) d :=
  HomologicalComplex.homologyMapIso (standardLeeComplexIsoLeeChainComplex D hD R) d

/-- **Lee's Degeneration Theorem for the standard `{1, X}`-basis Lee complex**: over any
commutative ring `R` with `2` invertible, `standardLeeHomology D hD R d` is isomorphic to the
free `R`-module on all orientations of `toOrientedTangleDiagram D hD` of tangle linking number `d`.
-/
noncomputable def standardLeeHomologyIsoOrientations (d : ℤ) :
    standardLeeHomology D hD R d ≅
      ModuleCat.of R
        ({ ω : (toOrientedTangleDiagram D hD).toTangleDiagram.Orientation //
            (toOrientedTangleDiagram D hD).tangleLinkingNumber ω = d } → R) :=
  (standardLeeHomologyIsoLeeHomology D hD R d) ≪≫
    leeHomologyIsoOrientations R (toOrientedTangleDiagram D hD) d

/-- **Lee's Degeneration Theorem indexed directly by `TauCeti.OrientedPDCode` component subsets**:
over any commutative ring `R` with `2` invertible, degree-`d` standard Lee homology is isomorphic
to the free `R`-module on all subsets `S : Finset D.Component` of reversed link components with
`∑ K ∈ S, ∑ L ∈ Sᶜ, D.doubledLinkingNumber K L = d`. -/
noncomputable def standardLeeHomologyIsoReversedComponents (d : ℤ) :
    standardLeeHomology D hD R d ≅
      ModuleCat.of R
        ({ S : Finset D.Component //
            ∑ K ∈ S, ∑ L ∈ Sᶜ, D.doubledLinkingNumber K L = d } → R) := by
  let e :
      { S : Finset D.Component // ∑ K ∈ S, ∑ L ∈ Sᶜ, D.doubledLinkingNumber K L = d } ≃
        { ω : (toOrientedTangleDiagram D hD).toTangleDiagram.Orientation //
            (toOrientedTangleDiagram D hD).tangleLinkingNumber ω = d } :=
    Equiv.subtypeEquiv (reversedComponentsEquivOrientation D hD) fun S => by
      rw [reversedComponentsEquivOrientation_apply,
        tangleLinkingNumber_orientationOfReversedComponents]
  exact (standardLeeHomologyIsoOrientations D hD R d) ≪≫
    (LinearEquiv.funCongrLeft R R e).toModuleIso

/-- Standard Lee homology vanishes strictly (`IsZero`) outside `[-n, n]`. -/
theorem isZero_standardLeeHomology_of_not_mem {d : ℤ}
    (hd : d ∉ Finset.Icc (-(n : ℤ)) (n : ℤ)) :
    IsZero (standardLeeHomology D hD R d) :=
  (isZero_leeHomology_of_not_mem R (toOrientedTangleDiagram D hD) hd).of_iso
    (standardLeeHomologyIsoLeeHomology D hD R d)

/-- Standard Lee homology is finitely generated in every degree over any commutative ring `R`
with `2` invertible. -/
noncomputable instance moduleFinite_standardLeeHomology (d : ℤ) :
    Module.Finite R (standardLeeHomology D hD R d) :=
  Module.Finite.equiv (standardLeeHomologyIsoLeeHomology D hD R d).toLinearEquiv.symm

/-- Over any field `K` with `2` invertible, the dimension of degree-`d` standard Lee homology
equals the number of orientations with tangle linking number `d`. -/
theorem finrank_standardLeeHomology_eq_card_orientations (K : Type u) [Field K]
    [Invertible (2 : K)] (d : ℤ) :
    Module.finrank K (standardLeeHomology D hD K d) =
      Nat.card { ω : (toOrientedTangleDiagram D hD).toTangleDiagram.Orientation //
        (toOrientedTangleDiagram D hD).tangleLinkingNumber ω = d } := by
  rw [(standardLeeHomologyIsoLeeHomology D hD K d).toLinearEquiv.finrank_eq]
  exact finrank_leeHomology_eq_card_orientations K (toOrientedTangleDiagram D hD) d

/-- Over any field `K` with `2` invertible, the dimension of degree-`d` standard Lee homology
equals the number of subsets `S : Finset D.Component` of reversed components with
`∑ K ∈ S, ∑ L ∈ Sᶜ, D.doubledLinkingNumber K L = d`. -/
theorem finrank_standardLeeHomology_eq_card_reversedComponents (K : Type u) [Field K]
    [Invertible (2 : K)] (d : ℤ) :
    Module.finrank K (standardLeeHomology D hD K d) =
      Nat.card { S : Finset D.Component //
        ∑ K ∈ S, ∑ L ∈ Sᶜ, D.doubledLinkingNumber K L = d } := by
  rw [(standardLeeHomologyIsoReversedComponents D hD K d).toLinearEquiv.finrank_eq,
    Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

/-- **Lee's `2^c`-Dimensional Degeneration Theorem for `standardLeeHomology` (finite sum)**:
for any planar `TauCeti.OrientedPDCode n` with `c = Fintype.card D.Component` link components over
any field `K` with `2` invertible, the sum of `finrank` over `[-n, n]` equals `2 ^ c`. -/
theorem sum_finrank_standardLeeHomology_eq_two_pow (K : Type u) [Field K]
    [Invertible (2 : K)] :
    ∑ d ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), Module.finrank K (standardLeeHomology D hD K d) =
      2 ^ Fintype.card D.Component := by
  rw [← Nat.card_eq_fintype_card, D.card_component,
    ← toOrientedTangleDiagram_componentCount D hD,
    ← sum_finrank_leeHomology_eq_two_pow K (toOrientedTangleDiagram D hD)]
  refine Finset.sum_congr rfl fun d _ => ?_
  exact (standardLeeHomologyIsoLeeHomology D hD K d).toLinearEquiv.finrank_eq

/-- **Lee's `2^c`-Dimensional Degeneration Theorem for `standardLeeHomology` (unclipped `finsum`)**:
for any planar `TauCeti.OrientedPDCode n` over any field `K` with `2` invertible, the unclipped
sum over all `d : ℤ` of `Module.finrank K (standardLeeHomology D hD K d)` equals
`2 ^ Fintype.card D.Component`. -/
theorem finsum_finrank_standardLeeHomology_eq_two_pow (K : Type u) [Field K]
    [Invertible (2 : K)] :
    ∑ᶠ d : ℤ, Module.finrank K (standardLeeHomology D hD K d) =
      2 ^ Fintype.card D.Component := by
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.Icc (-(n : ℤ)) (n : ℤ))]
  · exact sum_finrank_standardLeeHomology_eq_two_pow D hD K
  · intro d hd
    by_contra hnot
    apply hd
    dsimp only
    rw [(standardLeeHomologyIsoLeeHomology D hD K d).toLinearEquiv.finrank_eq]
    exact finrank_leeHomology_eq_zero_of_not_mem K (toOrientedTangleDiagram D hD) hnot

end MainComparison

end Papers.arxiv_math_0606542
