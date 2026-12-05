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

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.QuotientRing
public import Papers.arxiv_math_0612500.CyclicPGroup

/-!
# Element Systems over Finite Cyclic Groups

Formalization of Section 3 (*Finite Cycle Groups*) of Junqin Li, Shouchuan Zhang, Hengtai
Wang, and Min Wu, *Classification of Element Systems over Finite Commutative Groups*
(`arXiv:math/0612500v3`, `main.tex`): Chinese Remainder primary decomposition of finite cyclic
groups, coprime direct-product factorization of automorphism groups and character groups,
componentwise factorization of fixed-point sets on `Group.ESC`, the general counting formulas for
element systems over finite cyclic groups (Theorem 3.2), and the squarefree `n = 1` corollary
(Corollary 3.3).

## Main declarations

All declarations reside in `namespace Papers.arxiv_math_0612500`:

- **Chinese Remainder primary decomposition and Lemma 3.1**:
  - `ZMod.zmodPiMulEquivOfPairwiseCoprime`, `ZMod.zmodPiMulEquivOfPairwiseCoprime_apply`,
    `CommGroup.exists_mulEquiv_pi_zmod_of_cyclic`: Chinese Remainder multiplicative isomorphism
    `Multiplicative (ZMod (∏ i, m i)) ≃* ∀ i, Multiplicative (ZMod (m i))` for pairwise coprime
    moduli and primary decomposition of a finite cyclic group of order `∏ i, p i ^ e i`.
  - `MulAut.piMulEquivOfCoprime`, `MulAut.piMulEquivOfCoprime_apply`,
    `MulAut.piMulEquivOfCoprime_symm_apply`, `MulAut.card_pi_of_coprime`,
    `MulAut.mulEquivPiOfMulEquiv`, `MulAut.nonempty_mulEquiv_pi_of_coprime`,
    `CommGroup.nonempty_mulAut_mulEquiv_of_cyclic`: direct-product splitting of automorphism
    groups over pairwise coprime group factors (Lemma 3.1(i)).
  - `CommGroup.piMonoidHomEquiv`, `CommGroup.piMonoidHomEquiv_apply`,
    `CommGroup.piMonoidHomEquiv_symm_apply`, `CommGroup.monoidHomPiMulEquivOfMulEquiv`,
    `CommGroup.nonempty_monoidHom_mulEquiv_pi`, `CommGroup.nonempty_monoidHom_equiv_pi`,
    `CommGroup.nonempty_monoidHom_equiv_of_cyclic`: direct-product decomposition of character
    groups `((∀ i, G i) →* Fˣ) ≃* ∀ i, (G i →* Fˣ)` (Lemma 3.1(ii)).
- **Fixed-point factorization (Eqs. (3.2)–(3.5)) and Burnside product bridge**:
  - `CommGroup.piMonoidHomEquiv_comp_symm`, `CommGroup.escPiEquiv`, `CommGroup.mem_fixedBy_pi_iff`,
    `CommGroup.fixedByESCPiEquiv`, `CommGroup.card_fixedBy_esc_pi_of_coprime`: equivariant
    decomposition of `Group.ESC` and multiplicativity of fixed-point cardinalities across pairwise
    coprime direct factors.
  - `CommGroup.escCount_rat_eq_sum_cyclePartition_prod_of_coprime`: Burnside cycle-partition
    product average over pairwise coprime factors.
- **Theorem 3.2 (Eq. (3.1))**:
  - `CommGroup.escCount_cyclic_of_injective_prime`, `CommGroup.escCount_cyclic_part_one`,
    `CommGroup.escCount_cyclic_part_one_of_card`: counting formula when all primes are odd or
    `p_1 = 2` with `e_1 ≤ 2`.
  - `CommGroup.escCount_cyclic_part_two`, `CommGroup.escCount_cyclic_part_two_of_card`: counting
    formula when `p_1 = 2` and `e_1 ≥ 3`.
- **Corollary 3.3 and intended-domain evaluations**:
  - `CommGroup.escCount_cyclic_squarefree_one`,
    `CommGroup.escCount_cyclic_squarefree_one_of_card`: product formula `∏ i, (p i + 2)` at
    `n = 1` for cyclic groups of squarefree order.
  - `CommGroup.escCount_zmod_six_zmod_seven_one`,
    `CommGroup.escCount_zmod_eight_prod_zmod_three_zmod_seventyThree_one`: concrete evaluations
    `escCount (Multiplicative (ZMod 6)) (ZMod 7) 1 = 20` and
    `escCount (Multiplicative (ZMod 8 × ZMod 3)) (ZMod 73) 1 = 110`.

## Source correspondence

- `main.tex`, Section 3 (*Finite Cycle Groups*):
  - Lemma 3.1:
    `ZMod.zmodPiMulEquivOfPairwiseCoprime`, `CommGroup.exists_mulEquiv_pi_zmod_of_cyclic`,
    `MulAut.piMulEquivOfCoprime`, `MulAut.mulEquivPiOfMulEquiv`,
    `MulAut.nonempty_mulEquiv_pi_of_coprime`, `CommGroup.nonempty_mulAut_mulEquiv_of_cyclic`,
    `CommGroup.piMonoidHomEquiv`, `CommGroup.monoidHomPiMulEquivOfMulEquiv`,
    `CommGroup.nonempty_monoidHom_mulEquiv_pi`, `CommGroup.nonempty_monoidHom_equiv_pi`,
    `CommGroup.nonempty_monoidHom_equiv_of_cyclic`.
  - Eqs. (3.2)–(3.5):
    `MulAut.piMulEquivOfCoprime_symm_apply`, `CommGroup.piMonoidHomEquiv_comp_symm`,
    `CommGroup.escPiEquiv`, `CommGroup.mem_fixedBy_pi_iff`, `CommGroup.fixedByESCPiEquiv`,
    `CommGroup.card_fixedBy_esc_pi_of_coprime`,
    `CommGroup.escCount_rat_eq_sum_cyclePartition_prod_of_coprime`.
  - Theorem 3.2 and Eq. (3.1):
    `CommGroup.escCount_cyclic_of_injective_prime`, `CommGroup.escCount_cyclic_part_one`,
    `CommGroup.escCount_cyclic_part_one_of_card`, `CommGroup.escCount_cyclic_part_two`,
    `CommGroup.escCount_cyclic_part_two_of_card`.
  - Corollary 3.3:
    `CommGroup.escCount_cyclic_squarefree_one`,
    `CommGroup.escCount_cyclic_squarefree_one_of_card`.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_math_0612500

/-! ### Chinese Remainder decomposition of finite cyclic groups -/

namespace ZMod

/-- Chinese Remainder multiplicative group isomorphism between `Multiplicative (ZMod (∏ i, m i))`
and `∀ i, Multiplicative (ZMod (m i))` for a finite family of pairwise coprime moduli `m`. -/
noncomputable def zmodPiMulEquivOfPairwiseCoprime {ι : Type*} [Fintype ι] {m : ι → ℕ}
    (hcop : Pairwise fun i j ↦ Nat.Coprime (m i) (m j)) :
    Multiplicative (ZMod (∏ i : ι, m i)) ≃* ∀ i : ι, Multiplicative (ZMod (m i)) :=
  (ZMod.prodEquivPi m hcop).toAddEquiv.toMultiplicative.trans
    (MulEquiv.piMultiplicative fun i ↦ ZMod (m i))

/-- Coordinate evaluation of `ZMod.zmodPiMulEquivOfPairwiseCoprime` via canonical reduction
`ZMod.castHom`. -/
@[simp]
theorem zmodPiMulEquivOfPairwiseCoprime_apply {ι : Type*} [Fintype ι] {m : ι → ℕ}
    (hcop : Pairwise fun i j ↦ Nat.Coprime (m i) (m j))
    (x : Multiplicative (ZMod (∏ i : ι, m i))) (i : ι) :
    zmodPiMulEquivOfPairwiseCoprime hcop x i =
      Multiplicative.ofAdd
        (ZMod.castHom (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) (ZMod (m i)) x.toAdd) := by
  simp [zmodPiMulEquivOfPairwiseCoprime]

end ZMod

namespace CommGroup

private lemma pairwise_coprime_prime_pow {ι : Type*} {p e : ι → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    Pairwise fun i j ↦ Nat.Coprime (p i ^ e i) (p j ^ e j) := fun i j hij ↦
  ((Nat.coprime_primes (hp i) (hp j)).mpr (hinj.ne hij)).pow (e i) (e j)

private lemma pairwise_coprime_card_zmod_prime_pow {ι : Type*} {p e : ι → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    Pairwise fun i j ↦
      Nat.Coprime (Nat.card (Multiplicative (ZMod (p i ^ e i))))
        (Nat.card (Multiplicative (ZMod (p j ^ e j)))) := by
  intro i j hij
  have hne_i : NeZero (p i ^ e i) := ⟨pow_ne_zero (e i) (hp i).ne_zero⟩
  have hne_j : NeZero (p j ^ e j) := ⟨pow_ne_zero (e j) (hp j).ne_zero⟩
  simp only [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  exact pairwise_coprime_prime_pow hp hinj hij

/-- A finite cyclic group `G` of order `∏ i : Fin s, p i ^ e i`, where `p` is an injective family
of prime numbers, is isomorphic to `∀ i : Fin s, Multiplicative (ZMod (p i ^ e i))`. -/
theorem exists_mulEquiv_pi_zmod_of_cyclic {G : Type*} [Group G] [Fintype G] [IsCyclic G]
    {s : ℕ} {p e : Fin s → ℕ} (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hcard : Fintype.card G = ∏ i : Fin s, p i ^ e i) :
    Nonempty (G ≃* ∀ i : Fin s, Multiplicative (ZMod (p i ^ e i))) := by
  have hnat : Nat.card G = ∏ i : Fin s, p i ^ e i := by
    rw [Nat.card_eq_fintype_card, hcard]
  have eCyclic : G ≃* Multiplicative (ZMod (∏ i : Fin s, p i ^ e i)) :=
    hnat ▸ (zmodCyclicMulEquiv ‹IsCyclic G›).symm
  exact ⟨eCyclic.trans
    (ZMod.zmodPiMulEquivOfPairwiseCoprime (pairwise_coprime_prime_pow hp hinj))⟩

end CommGroup

/-! ### Coprime direct-product splitting of automorphism groups -/

namespace MulAut

section CoprimePiHelpers

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]

private lemma mulAut_pi_mulSingle_apply_ne [DecidableEq ι]
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (G i)) (Nat.card (G j)))
    (ψ : MulAut (∀ k : ι, G k)) {i j : ι} (hij : i ≠ j) (x : G i) :
    ψ (Pi.mulSingle i x) j = 1 := by
  have hdvd_i : orderOf (ψ (Pi.mulSingle i x) j) ∣ Nat.card (G i) := by
    have h1 : orderOf (ψ (Pi.mulSingle i x) j) ∣ orderOf (ψ (Pi.mulSingle i x)) :=
      orderOf_dvd_of_pow_eq_one (by rw [← Pi.pow_apply, pow_orderOf_eq_one, Pi.one_apply])
    have h2 : orderOf (ψ (Pi.mulSingle i x)) ∣ orderOf (Pi.mulSingle (M := G) i x) :=
      orderOf_map_dvd ψ.toMonoidHom _
    have h3 : orderOf (Pi.mulSingle (M := G) i x) ∣ orderOf x :=
      orderOf_dvd_of_pow_eq_one (by rw [← Pi.mulSingle_pow, pow_orderOf_eq_one, Pi.mulSingle_one])
    exact h1.trans (h2.trans (h3.trans (orderOf_dvd_natCard x)))
  have hdvd_j : orderOf (ψ (Pi.mulSingle i x) j) ∣ Nat.card (G j) := orderOf_dvd_natCard _
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (hcop hij) hdvd_i hdvd_j)

private lemma mulAut_pi_mulSingle_eq [DecidableEq ι]
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (G i)) (Nat.card (G j)))
    (ψ : MulAut (∀ k : ι, G k)) (i : ι) (x : G i) :
    ψ (Pi.mulSingle i x) = Pi.mulSingle i (ψ (Pi.mulSingle i x) i) := by
  funext j
  rcases eq_or_ne j i with rfl | hji
  · simp
  · rw [Pi.mulSingle_eq_of_ne hji, mulAut_pi_mulSingle_apply_ne hcop ψ hji.symm x]

private lemma pi_list_prod_apply (j : ι) :
    ∀ l : List (∀ k : ι, G k), l.prod j = (l.map fun f ↦ f j).prod
  | [] => rfl
  | f :: l => by rw [List.prod_cons, List.map_cons, List.prod_cons, Pi.mul_apply,
      pi_list_prod_apply j l]

private lemma list_prod_mulSingle_apply [DecidableEq ι] (g : ∀ k : ι, G k) :
    ∀ {l : List ι}, l.Nodup →
      (l.map fun i ↦ Pi.mulSingle i (g i)).prod = fun k ↦ if k ∈ l then g k else 1
  | [], _ => by funext k; simp
  | a :: l, hnd => by
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
    funext k
    rw [List.map_cons, List.prod_cons, Pi.mul_apply, list_prod_mulSingle_apply g hl]
    rcases eq_or_ne k a with rfl | hka
    · simp [ha]
    · simp [hka]

private lemma list_prod_eq_single_of_nodup {M : Type*} [Monoid M] {a : ι} (f : ι → M) :
    ∀ {l : List ι}, l.Nodup → a ∈ l → (∀ i ∈ l, i ≠ a → f i = 1) → (l.map f).prod = f a
  | [], _, ha, _ => absurd ha List.not_mem_nil
  | b :: l, hnd, ha, h1 => by
    obtain ⟨hb, hl⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp ha with rfl | hal
    · have hrest : (l.map f).prod = 1 :=
        List.prod_eq_one fun m hm ↦ by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
          exact h1 i (List.mem_cons_of_mem a hi) fun h ↦ hb (h ▸ hi)
      rw [hrest, mul_one]
    · have hba : b ≠ a := fun h ↦ hb (h ▸ hal)
      rw [h1 b List.mem_cons_self hba, one_mul,
        list_prod_eq_single_of_nodup f hl hal
          fun i hi hia ↦ h1 i (List.mem_cons_of_mem b hi) hia]

private lemma mulAut_pi_apply_eq_mulSingle [Finite ι] [DecidableEq ι]
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (G i)) (Nat.card (G j)))
    (ψ : MulAut (∀ k : ι, G k)) (g : ∀ k : ι, G k) (j : ι) :
    ψ g j = ψ (Pi.mulSingle j (g j)) j := by
  have := Fintype.ofFinite ι
  let l : List ι := (Finset.univ : Finset ι).toList
  have hnd : l.Nodup := Finset.nodup_toList _
  have hg : g = (l.map fun i ↦ Pi.mulSingle i (g i)).prod := by
    funext k
    have hk := congrFun (list_prod_mulSingle_apply g hnd) k
    rw [hk, ite_eq_left (Finset.mem_toList.mpr (Finset.mem_univ k))]
  have hmap : ψ ((l.map fun i ↦ Pi.mulSingle i (g i)).prod) j =
      (l.map fun i ↦ ψ (Pi.mulSingle i (g i)) j).prod := by
    rw [map_list_prod, pi_list_prod_apply, List.map_map, List.map_map]
    rfl
  conv_lhs => rw [hg]
  rw [hmap]
  exact list_prod_eq_single_of_nodup (fun i ↦ ψ (Pi.mulSingle i (g i)) j) hnd
    (Finset.mem_toList.mpr (Finset.mem_univ j))
    fun i _ hij ↦ mulAut_pi_mulSingle_apply_ne hcop ψ hij (g i)

end CoprimePiHelpers

section CoprimePi

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]

/-- Direct-product decomposition of the automorphism group `MulAut (∀ i : ι, G i)` into
`∀ i : ι, MulAut (G i)` when `ι` is finite and the component natural cardinalities `Nat.card (G i)`
are pairwise coprime. -/
def piMulEquivOfCoprime [Finite ι] [DecidableEq ι]
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (G i)) (Nat.card (G j))) :
    MulAut (∀ i : ι, G i) ≃* ∀ i : ι, MulAut (G i) where
  toFun ψ i :=
    { toFun := fun x ↦ ψ (Pi.mulSingle i x) i
      invFun := fun x ↦ ψ.symm (Pi.mulSingle i x) i
      left_inv := fun x ↦ by
        have h1 := mulAut_pi_mulSingle_eq hcop ψ i x
        have h2 := congrArg (fun f : ∀ k, G k ↦ ψ.symm f i) h1
        simpa using h2.symm
      right_inv := fun x ↦ by
        have h1 := mulAut_pi_mulSingle_eq hcop ψ.symm i x
        have h2 := congrArg (fun f : ∀ k, G k ↦ ψ f i) h1
        simpa using h2.symm
      map_mul' := fun x y ↦ by
        rw [Pi.mulSingle_mul, map_mul, Pi.mul_apply] }
  invFun φ := MulEquiv.piCongrRight φ
  left_inv ψ := by
    ext g j
    exact (mulAut_pi_apply_eq_mulSingle hcop ψ g j).symm
  right_inv φ := by
    ext i x
    change φ i (Pi.mulSingle i x i) = φ i x
    simp
  map_mul' ψ₁ ψ₂ := by
    ext i x
    change (ψ₁ (ψ₂ (Pi.mulSingle i x))) i = ψ₁ (Pi.mulSingle i (ψ₂ (Pi.mulSingle i x) i)) i
    rw [← mulAut_pi_mulSingle_eq hcop ψ₂ i x]

/-- Forward evaluation of `MulAut.piMulEquivOfCoprime` on coordinate `i` at `x : G i`. -/
@[simp]
theorem piMulEquivOfCoprime_apply [Finite ι] [DecidableEq ι]
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (G i)) (Nat.card (G j)))
    (ψ : MulAut (∀ i : ι, G i)) (i : ι) (x : G i) :
    piMulEquivOfCoprime hcop ψ i x = ψ (Pi.mulSingle i x) i := rfl

/-- Inverse evaluation of `MulAut.piMulEquivOfCoprime` on a tuple `g : ∀ i, G i` at `i`. -/
@[simp]
theorem piMulEquivOfCoprime_symm_apply [Finite ι] [DecidableEq ι]
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (G i)) (Nat.card (G j)))
    (φ : ∀ i : ι, MulAut (G i)) (g : ∀ i : ι, G i) (i : ι) :
    (piMulEquivOfCoprime hcop).symm φ g i = φ i (g i) := rfl

/-- Multiplicativity of automorphism group cardinality across a finite product of groups of
pairwise coprime natural cardinalities. -/
theorem card_pi_of_coprime [Fintype ι]
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (G i)) (Nat.card (G j))) :
    Nat.card (MulAut (∀ i : ι, G i)) = ∏ i : ι, Nat.card (MulAut (G i)) := by
  classical
  rw [Nat.card_congr (piMulEquivOfCoprime hcop).toEquiv, Nat.card_pi]

/-- Transporting `MulAut.piMulEquivOfCoprime` along a group isomorphism `H ≃* ∀ i : ι, G i`. -/
def mulEquivPiOfMulEquiv [Finite ι] [DecidableEq ι] {H : Type*} [Group H] (e : H ≃* ∀ i : ι, G i)
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (G i)) (Nat.card (G j))) :
    MulAut H ≃* ∀ i : ι, MulAut (G i) :=
  (MulAut.congr e).trans (piMulEquivOfCoprime hcop)

/-- Definitional unfolding of `MulAut.mulEquivPiOfMulEquiv`. -/
theorem mulEquivPiOfMulEquiv_def [Finite ι] [DecidableEq ι] {H : Type*} [Group H]
    (e : H ≃* ∀ i : ι, G i)
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (G i)) (Nat.card (G j))) :
    mulEquivPiOfMulEquiv e hcop = (MulAut.congr e).trans (piMulEquivOfCoprime hcop) := rfl

/-- If `H` is isomorphic to `∀ i : ι, G i` with `ι` finite and pairwise coprime component
cardinalities, then `MulAut H` is isomorphic to `∀ i : ι, MulAut (G i)`. -/
theorem nonempty_mulEquiv_pi_of_coprime [Finite ι] {H : Type*} [Group H]
    (hH : Nonempty (H ≃* ∀ i : ι, G i))
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (G i)) (Nat.card (G j))) :
    Nonempty (MulAut H ≃* ∀ i : ι, MulAut (G i)) := by
  classical
  obtain ⟨e⟩ := hH
  exact ⟨mulEquivPiOfMulEquiv e hcop⟩

end CoprimePi

end MulAut

namespace CommGroup

/-- For a finite cyclic group `G` of order `∏ i : Fin s, p i ^ e i` with an injective family of
primes `p`, `MulAut G` is isomorphic to `∀ i : Fin s, MulAut (Multiplicative (ZMod (p i ^ e i)))`.
-/
theorem nonempty_mulAut_mulEquiv_of_cyclic {G : Type*} [Group G] [Fintype G] [IsCyclic G]
    {s : ℕ} {p e : Fin s → ℕ} (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hcard : Fintype.card G = ∏ i : Fin s, p i ^ e i) :
    Nonempty (MulAut G ≃* ∀ i : Fin s, MulAut (Multiplicative (ZMod (p i ^ e i)))) :=
  MulAut.nonempty_mulEquiv_pi_of_coprime
    (exists_mulEquiv_pi_zmod_of_cyclic hp hinj hcard)
    (pairwise_coprime_card_zmod_prime_pow hp hinj)

/-! ### Character group decomposition over direct products -/

section CharacterPi

variable {ι : Type*} {G : ι → Type*} [∀ i, CommGroup (G i)] {F : Type*} [Field F]

/-- Canonical multiplicative isomorphism between the character group `((∀ i : ι, G i) →* Fˣ)` of a
finite direct product of commutative groups and the product `∀ i : ι, (G i →* Fˣ)` of the
component character groups, sending `χ` to its restrictions along `Pi.mulSingle i` and assembling
component characters via `g ↦ ∏ i, ψ i (g i)`. -/
def piMonoidHomEquiv [Fintype ι] [DecidableEq ι] :
    ((∀ i : ι, G i) →* Fˣ) ≃* ∀ i : ι, (G i →* Fˣ) :=
  Pi.monoidHomMulEquiv G Fˣ

/-- Definitional unfolding of `CommGroup.piMonoidHomEquiv`. -/
theorem piMonoidHomEquiv_def [Fintype ι] [DecidableEq ι] :
    (piMonoidHomEquiv (G := G) (F := F)) = Pi.monoidHomMulEquiv G Fˣ := rfl

/-- Forward evaluation of `CommGroup.piMonoidHomEquiv` at coordinate `i` and element `g : G i`. -/
@[simp]
theorem piMonoidHomEquiv_apply [Fintype ι] [DecidableEq ι]
    (χ : (∀ i : ι, G i) →* Fˣ) (i : ι) (g : G i) :
    piMonoidHomEquiv χ i g = χ (Pi.mulSingle i g) := rfl

/-- Inverse evaluation of `CommGroup.piMonoidHomEquiv` at a character family `ψ` and tuple `g`. -/
@[simp]
theorem piMonoidHomEquiv_symm_apply [Fintype ι] [DecidableEq ι]
    (ψ : ∀ i : ι, G i →* Fˣ) (g : ∀ i : ι, G i) :
    piMonoidHomEquiv.symm ψ g = ∏ i : ι, ψ i (g i) := by
  simp [piMonoidHomEquiv, Pi.monoidHomMulEquiv]

/-- Group isomorphism `(H →* Fˣ) ≃* ∀ i : ι, (G i →* Fˣ)` induced by `e : H ≃* ∀ i : ι, G i`. -/
def monoidHomPiMulEquivOfMulEquiv [Fintype ι] [DecidableEq ι] {H : Type*} [CommGroup H]
    (e : H ≃* ∀ i : ι, G i) : (H →* Fˣ) ≃* ∀ i : ι, (G i →* Fˣ) :=
  e.monoidHomCongrLeft.trans piMonoidHomEquiv

/-- Definitional unfolding of `CommGroup.monoidHomPiMulEquivOfMulEquiv`. -/
theorem monoidHomPiMulEquivOfMulEquiv_def [Fintype ι] [DecidableEq ι] {H : Type*} [CommGroup H]
    (e : H ≃* ∀ i : ι, G i) :
    monoidHomPiMulEquivOfMulEquiv (F := F) e = e.monoidHomCongrLeft.trans piMonoidHomEquiv := rfl

end CharacterPi

/-- If `H` is isomorphic to `∀ i : ι, G i` over a finite index type `ι`, then `(H →* Fˣ)` is
multiplicatively isomorphic to `∀ i : ι, (G i →* Fˣ)`. -/
theorem nonempty_monoidHom_mulEquiv_pi {ι : Type*} [Finite ι] {G : ι → Type*}
    [∀ i, CommGroup (G i)] (F : Type*) [Field F] {H : Type*} [CommGroup H]
    (hH : Nonempty (H ≃* ∀ i : ι, G i)) :
    Nonempty ((H →* Fˣ) ≃* ∀ i : ι, (G i →* Fˣ)) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨e⟩ := hH
  exact ⟨monoidHomPiMulEquivOfMulEquiv e⟩

/-- If `H` is isomorphic to `∀ i : ι, G i` over a finite index type `ι`, then `(H →* Fˣ)` is in
bijection with `∀ i : ι, (G i →* Fˣ)`. -/
theorem nonempty_monoidHom_equiv_pi {ι : Type*} [Finite ι] {G : ι → Type*}
    [∀ i, CommGroup (G i)] (F : Type*) [Field F] {H : Type*} [CommGroup H]
    (hH : Nonempty (H ≃* ∀ i : ι, G i)) :
    Nonempty ((H →* Fˣ) ≃ ∀ i : ι, (G i →* Fˣ)) := by
  obtain ⟨e⟩ := nonempty_monoidHom_mulEquiv_pi F hH
  exact ⟨e.toEquiv⟩

/-- For a finite cyclic group `G` of order `∏ i : Fin s, p i ^ e i` with an injective family of
primes `p`, the character group `G →* Fˣ` is in bijection with
`∀ i : Fin s, (Multiplicative (ZMod (p i ^ e i)) →* Fˣ)`. -/
theorem nonempty_monoidHom_equiv_of_cyclic {G : Type*} (F : Type*) [CommGroup G] [Fintype G]
    [IsCyclic G] [Field F] {s : ℕ} {p e : Fin s → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hcard : Fintype.card G = ∏ i : Fin s, p i ^ e i) :
    Nonempty ((G →* Fˣ) ≃ ∀ i : Fin s, (Multiplicative (ZMod (p i ^ e i)) →* Fˣ)) :=
  nonempty_monoidHom_equiv_pi F (exists_mulEquiv_pi_zmod_of_cyclic hp hinj hcard)

/-! ### Equivariant fixed-point factorization and Burnside product bridge -/

section FixedPointPi

variable {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i, CommGroup (G i)] {F : Type*} [Field F]

/-- Precomposing a character `χ : (∀ i : ι, G i) →* Fˣ` with the inverse of a factored
automorphism `(MulAut.piMulEquivOfCoprime hcop).symm φ` precomposes each `i`-th component
character `piMonoidHomEquiv χ i` with `(φ i).symm`. -/
theorem piMonoidHomEquiv_comp_symm [DecidableEq ι]
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (G i)) (Nat.card (G j)))
    (φ : ∀ i : ι, MulAut (G i)) (χ : (∀ i : ι, G i) →* Fˣ) (i : ι) :
    piMonoidHomEquiv (χ.comp ((MulAut.piMulEquivOfCoprime hcop).symm φ).symm.toMonoidHom) i =
      (piMonoidHomEquiv χ i).comp (φ i).symm.toMonoidHom := by
  refine MonoidHom.ext fun x ↦ ?_
  simp only [piMonoidHomEquiv_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  apply congrArg χ
  funext k
  change (φ k).symm (Pi.mulSingle i x k) = Pi.mulSingle i ((φ i).symm x) k
  rcases eq_or_ne k i with rfl | hki
  · simp
  · simp [Pi.mulSingle_eq_of_ne hki]

/-- Canonical equivalence between `J`-indexed element systems with characters over a finite
direct product `∀ i : ι, G i` and `ι`-tuples of element systems over the factors `G i`. -/
def escPiEquiv [DecidableEq ι] (J : Type*) :
    Group.ESC (∀ i : ι, G i) F J ≃ ∀ i : ι, Group.ESC (G i) F J where
  toFun e i := mkESC (fun j ↦ e.elem j i) (fun j ↦ piMonoidHomEquiv (e.char j) i)
  invFun f := mkESC (fun j i ↦ (f i).elem j) (fun j ↦ piMonoidHomEquiv.symm fun i ↦ (f i).char j)
  left_inv e := Group.ESC.ext rfl (funext fun j ↦ piMonoidHomEquiv.symm_apply_apply (e.char j))
  right_inv f := funext fun i ↦ Group.ESC.ext rfl
    (funext fun j ↦ congrFun (piMonoidHomEquiv.apply_symm_apply fun k ↦ (f k).char j) i)

@[simp]
theorem escPiEquiv_apply_elem [DecidableEq ι] {J : Type*}
    (e : Group.ESC (∀ i : ι, G i) F J) (i : ι) (j : J) :
    (escPiEquiv J e i).elem j = e.elem j i := rfl

@[simp]
theorem escPiEquiv_apply_char [DecidableEq ι] {J : Type*}
    (e : Group.ESC (∀ i : ι, G i) F J) (i : ι) (j : J) :
    (escPiEquiv J e i).char j = piMonoidHomEquiv (e.char j) i := rfl

@[simp]
theorem escPiEquiv_symm_apply_elem [DecidableEq ι] {J : Type*}
    (f : ∀ i : ι, Group.ESC (G i) F J) (j : J) (i : ι) :
    ((escPiEquiv J).symm f).elem j i = (f i).elem j := rfl

@[simp]
theorem escPiEquiv_symm_apply_char [DecidableEq ι] {J : Type*}
    (f : ∀ i : ι, Group.ESC (G i) F J) (j : J) :
    ((escPiEquiv J).symm f).char j = piMonoidHomEquiv.symm fun i ↦ (f i).char j := rfl

/-- Componentwise characterization of fixed points of a factored automorphism and index
permutation on `Group.ESC (∀ i : ι, G i) F J`. -/
theorem mem_fixedBy_pi_iff [DecidableEq ι] {J : Type*}
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (G i)) (Nat.card (G j)))
    (φ : ∀ i : ι, MulAut (G i)) (σ : Equiv.Perm J) (e : Group.ESC (∀ i : ι, G i) F J) :
    e ∈ MulAction.fixedBy (Group.ESC (∀ i : ι, G i) F J)
        ((MulAut.piMulEquivOfCoprime hcop).symm φ, σ) ↔
      ∀ i : ι, escPiEquiv J e i ∈ MulAction.fixedBy (Group.ESC (G i) F J) (φ i, σ) := by
  simp_rw [Group.ESC.mem_fixedBy_iff, forall_and]
  refine and_congr ?_ ⟨fun hc i j ↦ ?_, fun hc j ↦ piMonoidHomEquiv.injective (funext fun i ↦ ?_)⟩
  · simp_rw [funext_iff (f := (MulAut.piMulEquivOfCoprime hcop).symm φ _),
      MulAut.piMulEquivOfCoprime_symm_apply, escPiEquiv_apply_elem]
    exact forall_comm
  · rw [escPiEquiv_apply_char, escPiEquiv_apply_char,
      ← piMonoidHomEquiv_comp_symm hcop φ (e.char j) i, hc j]
  · rw [piMonoidHomEquiv_comp_symm hcop φ (e.char j) i]; exact hc i j

/-- Equivalence between the fixed-point set of `((MulAut.piMulEquivOfCoprime hcop).symm φ, σ)` on
`Group.ESC (∀ i : ι, G i) F J` and the product of the component fixed-point sets of `(φ i, σ)` on
`Group.ESC (G i) F J`. -/
def fixedByESCPiEquiv [DecidableEq ι] {J : Type*}
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (G i)) (Nat.card (G j)))
    (φ : ∀ i : ι, MulAut (G i)) (σ : Equiv.Perm J) :
    MulAction.fixedBy (Group.ESC (∀ i : ι, G i) F J)
      ((MulAut.piMulEquivOfCoprime hcop).symm φ, σ) ≃
    ∀ i : ι, MulAction.fixedBy (Group.ESC (G i) F J) (φ i, σ) where
  toFun e i := ⟨escPiEquiv J e.1 i, (mem_fixedBy_pi_iff hcop φ σ e.1).mp e.2 i⟩
  invFun f := ⟨(escPiEquiv J).symm fun i ↦ (f i).1,
    (mem_fixedBy_pi_iff hcop φ σ ((escPiEquiv J).symm fun i ↦ (f i).1)).mpr fun i ↦ by
      rw [Equiv.apply_symm_apply]; exact (f i).2⟩
  left_inv e := Subtype.ext ((escPiEquiv J).symm_apply_apply e.1)
  right_inv f := funext fun i ↦
    Subtype.ext (congrFun ((escPiEquiv J).apply_symm_apply fun k ↦ (f k).1) i)

@[simp]
theorem fixedByESCPiEquiv_apply [DecidableEq ι] {J : Type*}
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (G i)) (Nat.card (G j)))
    (φ : ∀ i : ι, MulAut (G i)) (σ : Equiv.Perm J)
    (e : MulAction.fixedBy (Group.ESC (∀ i : ι, G i) F J)
      ((MulAut.piMulEquivOfCoprime hcop).symm φ, σ)) (i : ι) :
    (fixedByESCPiEquiv hcop φ σ e i).1 = escPiEquiv J e.1 i := rfl

@[simp]
theorem fixedByESCPiEquiv_symm_apply [DecidableEq ι] {J : Type*}
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (G i)) (Nat.card (G j)))
    (φ : ∀ i : ι, MulAut (G i)) (σ : Equiv.Perm J)
    (f : ∀ i : ι, MulAction.fixedBy (Group.ESC (G i) F J) (φ i, σ)) :
    ((fixedByESCPiEquiv hcop φ σ).symm f).1 = (escPiEquiv J).symm fun i ↦ (f i).1 := rfl

/-- Multiplicativity of fixed-point set cardinalities on `Group.ESC` across a finite direct
product of commutative groups of pairwise coprime natural cardinalities. -/
theorem card_fixedBy_esc_pi_of_coprime [DecidableEq ι] {n : ℕ}
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (G i)) (Nat.card (G j)))
    (φ : ∀ i : ι, MulAut (G i)) (σ : Equiv.Perm (Fin n)) :
    Nat.card (MulAction.fixedBy (Group.ESC (∀ i : ι, G i) F (Fin n))
      ((MulAut.piMulEquivOfCoprime hcop).symm φ, σ)) =
      ∏ i : ι, Nat.card (MulAction.fixedBy (Group.ESC (G i) F (Fin n)) (φ i, σ)) := by
  rw [Nat.card_congr (fixedByESCPiEquiv hcop φ σ), Nat.card_pi]

end FixedPointPi

private lemma exists_isPrimitiveRoot_factor {ι : Type*} [Finite ι] {G : Type*} [Group G]
    [Fintype G] {H : ι → Type*} [∀ i, Group (H i)] [∀ i, Fintype (H i)] {F : Type*} [Field F]
    (e : G ≃* ∀ i : ι, H i) (hF : ∃ ω : F, IsPrimitiveRoot ω (Fintype.card G)) (i : ι) :
    ∃ ω : F, IsPrimitiveRoot ω (Fintype.card (H i)) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨ω, hω⟩ := hF
  have hcard : Fintype.card G = ∏ j : ι, Fintype.card (H j) := by
    rw [Fintype.card_congr e.toEquiv, Fintype.card_pi]
  obtain ⟨a, ha⟩ := Finset.dvd_prod_of_mem (fun j : ι ↦ Fintype.card (H j)) (Finset.mem_univ i)
  refine ⟨ω ^ a, hω.pow Fintype.card_pos ?_⟩
  rw [hcard, ha, mul_comm]

/-- For a finite commutative group `G` isomorphic to a finite product `∀ i : ι, H i` of finite
commutative groups of pairwise coprime cardinalities, when `F` contains a primitive `|G|`-th root
of unity, `(escCount G F n : ℚ)` decomposes as the cycle-partition sum of `1 / cycleTypeDenom`
times the product over `i : ι` of the per-factor automorphism fixed-point averages. -/
theorem escCount_rat_eq_sum_cyclePartition_prod_of_coprime {ι : Type*} [Fintype ι]
    {G : Type*} [CommGroup G] [Fintype G]
    {H : ι → Type*} [∀ i, CommGroup (H i)] [∀ i, Finite (H i)]
    {F : Type*} [Field F]
    (hG : Nonempty (G ≃* ∀ i : ι, H i))
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (H i)) (Nat.card (H j)))
    (hF : ∃ ω : F, IsPrimitiveRoot ω (Fintype.card G)) (n : ℕ) :
    (escCount G F n : ℚ) =
      ∑ lam : Equiv.Perm.CyclePartition n,
        (1 / (Equiv.Perm.cycleTypeDenom n lam : ℚ)) *
          ∏ i : ι,
            (∑ᶠ ψ : MulAut (H i),
              ∏ r ∈ Finset.Icc 1 n,
                (Nat.card {g : H i // (ψ ^ r) g = g} : ℚ) ^ (2 * lam r)) /
            (Nat.card (MulAut (H i)) : ℚ) := by
  classical
  have := fun i : ι ↦ Fintype.ofFinite (H i)
  obtain ⟨eG⟩ := hG
  have hFi : ∀ i : ι, ∃ ω : F, IsPrimitiveRoot ω (Fintype.card (H i)) :=
    exists_isPrimitiveRoot_factor eG hF
  have := Fintype.ofFinite (MulAut (∀ i : ι, H i))
  have := fun i : ι ↦ Fintype.ofFinite (MulAut (H i))
  rw [escCount_congr F n eG, escCount_rat_eq_burnside_double_sum, finsum_eq_sum_of_fintype,
    ← Equiv.sum_comp (MulAut.piMulEquivOfCoprime hcop).symm.toEquiv, Finset.sum_comm,
    MulAut.card_pi_of_coprime hcop]
  have hσ_sum : ∀ σ : Equiv.Perm (Fin n),
      (∑ φ : ∀ i : ι, MulAut (H i),
        (Nat.card (MulAction.fixedBy (Group.ESC (∀ i : ι, H i) F (Fin n))
          ((MulAut.piMulEquivOfCoprime hcop).symm.toEquiv φ, σ)) : ℚ)) =
      ∏ i : ι, ∑ᶠ ψ : MulAut (H i),
        ∏ r ∈ Finset.Icc 1 n,
          (Nat.card {g : H i // (ψ ^ r) g = g} : ℚ) ^
            (2 * Equiv.Perm.cyclePartition σ r) := fun σ ↦ by
    have hfac : ∀ φ : ∀ i : ι, MulAut (H i),
        (Nat.card (MulAction.fixedBy (Group.ESC (∀ i : ι, H i) F (Fin n))
          ((MulAut.piMulEquivOfCoprime hcop).symm.toEquiv φ, σ)) : ℚ) =
        ∏ i : ι, (Nat.card (MulAction.fixedBy (Group.ESC (H i) F (Fin n)) (φ i, σ)) : ℚ) :=
      fun φ ↦ by
        change (Nat.card (MulAction.fixedBy (Group.ESC (∀ i : ι, H i) F (Fin n))
          ((MulAut.piMulEquivOfCoprime hcop).symm φ, σ)) : ℚ) = _
        rw [card_fixedBy_esc_pi_of_coprime hcop φ σ, Nat.cast_prod]
    rw [Finset.sum_congr rfl fun φ _ ↦ hfac φ,
      ← Fintype.prod_sum fun i (ψ : MulAut (H i)) ↦
        (Nat.card (MulAction.fixedBy (Group.ESC (H i) F (Fin n)) (ψ, σ)) : ℚ)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun ψ _ ↦ ?_
    rw [card_fixedBy_esc_eq_prod_fullCycleType_of_exists_isPrimitiveRoot (hFi i) ψ σ,
      Nat.cast_prod]
    exact Finset.prod_congr rfl fun r _ ↦ by
      rw [Nat.cast_pow, Equiv.Perm.cyclePartition_apply]
  have hsum_eq :
      (∑ σ : Equiv.Perm (Fin n), ∑ φ : ∀ i : ι, MulAut (H i),
        (Nat.card (MulAction.fixedBy (Group.ESC (∀ i : ι, H i) F (Fin n))
          ((MulAut.piMulEquivOfCoprime hcop).symm.toEquiv φ, σ)) : ℚ)) =
      ∑ σ : Equiv.Perm (Fin n), ∏ i : ι, ∑ᶠ ψ : MulAut (H i),
        ∏ r ∈ Finset.Icc 1 n,
          (Nat.card {g : H i // (ψ ^ r) g = g} : ℚ) ^ (2 * Equiv.Perm.cyclePartition σ r) :=
    Finset.sum_congr rfl fun σ _ ↦ hσ_sum σ
  rw [hsum_eq,
    ← Finset.sum_fiberwise_of_maps_to (g := Equiv.Perm.cyclePartition)
      (fun _ _ ↦ Finset.mem_univ _),
    Nat.cast_mul, Nat.cast_prod, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  have hconst : ∀ σ ∈ Finset.univ.filter
        (fun σ : Equiv.Perm (Fin n) ↦ Equiv.Perm.cyclePartition σ = lam),
      (∏ i : ι, ∑ᶠ ψ : MulAut (H i),
        ∏ r ∈ Finset.Icc 1 n,
          (Nat.card {g : H i // (ψ ^ r) g = g} : ℚ) ^ (2 * Equiv.Perm.cyclePartition σ r)) =
      ∏ i : ι, ∑ᶠ ψ : MulAut (H i),
        ∏ r ∈ Finset.Icc 1 n,
          (Nat.card {g : H i // (ψ ^ r) g = g} : ℚ) ^ (2 * lam r) := fun σ hσ ↦ by
    rw [Finset.mem_filter] at hσ
    rw [hσ.2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    Equiv.Perm.card_filter_cyclePartition, Finset.prod_div_distrib]
  have hfac_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hprod_ne : (∏ i : ι, (Nat.card (MulAut (H i)) : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hden_ne : (Equiv.Perm.cycleTypeDenom n lam : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Equiv.Perm.cycleTypeDenom_pos n lam).ne'
  field_simp

/-! ### Counting formulas for finite cyclic groups -/

/-- Product counting formula for `escCount G F n` when `G` is isomorphic to
`∀ i : Fin s, Multiplicative (ZMod (p i ^ e i))` for an injective family of primes `p` with
positive exponents `1 ≤ e i` satisfying `p i ≠ 2 ∨ e i ≤ 2` for every `i`, and `F` contains a
primitive `|G|`-th root of unity. -/
theorem escCount_cyclic_of_injective_prime {G F : Type*} [CommGroup G] [Fintype G] [Field F]
    {s n : ℕ} {p e : Fin s → ℕ}
    (hG : Nonempty (G ≃* ∀ i : Fin s, Multiplicative (ZMod (p i ^ e i))))
    (hF : ∃ ω : F, IsPrimitiveRoot ω (Fintype.card G))
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (he : ∀ i, 1 ≤ e i) (hpe : ∀ i, p i ≠ 2 ∨ e i ≤ 2) :
    (escCount G F n : ℚ) =
      ∑ lam : Equiv.Perm.CyclePartition n,
        (1 / (Equiv.Perm.cycleTypeDenom n lam : ℚ)) *
          ∏ i : Fin s,
            (∑ k ∈ Finset.Icc 1 (e i), ∑ d ∈ (p i - 1).divisors,
              ((p i ^ (e i - k) * d).totient : ℚ) *
                (p i : ℚ) ^ (2 * ZMod.fPrimePow (p i) (e i) n lam k d)) /
            ((p i : ℚ) ^ (e i - 1) * ((p i : ℚ) - 1)) := by
  have : ∀ i : Fin s, NeZero (p i ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) (hp i).ne_zero⟩
  rw [escCount_rat_eq_sum_cyclePartition_prod_of_coprime hG
    (pairwise_coprime_card_zmod_prime_pow hp hinj) hF n]
  refine Finset.sum_congr rfl fun lam _ ↦ congrArg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
  exact sum_mulAut_card_fixedBy_cyclicPrimePow_odd (hp i) (he i) (hpe i) lam

/-- Product counting formula for `escCount G F n` over a finite cyclic group
`G ≃* ∀ i : Fin s, Multiplicative (ZMod (p i ^ e i))` with strictly increasing primes `p`,
positive exponents `1 ≤ e i`, and either all primes odd or the smallest prime equal to `2` with
exponent at most `2`. -/
theorem escCount_cyclic_part_one {G F : Type*} [CommGroup G] [Fintype G] [Field F]
    {s n : ℕ} {p e : Fin s → ℕ}
    (hG : Nonempty (G ≃* ∀ i : Fin s, Multiplicative (ZMod (p i ^ e i))))
    (hF : ∃ ω : F, IsPrimitiveRoot ω (Fintype.card G))
    (hp : ∀ i, (p i).Prime) (he : ∀ i, 1 ≤ e i) (hmono : StrictMono p)
    (hcase : (∀ i, p i ≠ 2) ∨ ∃ hs : 0 < s, p ⟨0, hs⟩ = 2 ∧ e ⟨0, hs⟩ ≤ 2) :
    (escCount G F n : ℚ) =
      ∑ lam : Equiv.Perm.CyclePartition n,
        (1 / (Equiv.Perm.cycleTypeDenom n lam : ℚ)) *
          ∏ i : Fin s,
            (∑ k ∈ Finset.Icc 1 (e i), ∑ d ∈ (p i - 1).divisors,
              ((p i ^ (e i - k) * d).totient : ℚ) *
                (p i : ℚ) ^ (2 * ZMod.fPrimePow (p i) (e i) n lam k d)) /
            ((p i : ℚ) ^ (e i - 1) * ((p i : ℚ) - 1)) := by
  refine escCount_cyclic_of_injective_prime hG hF hp hmono.injective he fun i ↦ ?_
  rcases hcase with hodd | ⟨hs, hp0, he0⟩
  · exact Or.inl (hodd i)
  · rcases eq_or_ne i ⟨0, hs⟩ with rfl | hi0
    · exact Or.inr he0
    · have hlt : (⟨0, hs⟩ : Fin s) < i := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi0)
      have hp_gt : 2 < p i := hp0 ▸ hmono hlt
      exact Or.inl hp_gt.ne'

/-- Cardinality-characterized form of `CommGroup.escCount_cyclic_part_one` for a finite cyclic
group `G` of order `∏ i : Fin s, p i ^ e i`. -/
theorem escCount_cyclic_part_one_of_card {G F : Type*} [CommGroup G] [Fintype G] [IsCyclic G]
    [Field F] {s n : ℕ} {p e : Fin s → ℕ}
    (hF : ∃ ω : F, IsPrimitiveRoot ω (Fintype.card G))
    (hp : ∀ i, (p i).Prime) (he : ∀ i, 1 ≤ e i) (hmono : StrictMono p)
    (hcard : Fintype.card G = ∏ i : Fin s, p i ^ e i)
    (hcase : (∀ i, p i ≠ 2) ∨ ∃ hs : 0 < s, p ⟨0, hs⟩ = 2 ∧ e ⟨0, hs⟩ ≤ 2) :
    (escCount G F n : ℚ) =
      ∑ lam : Equiv.Perm.CyclePartition n,
        (1 / (Equiv.Perm.cycleTypeDenom n lam : ℚ)) *
          ∏ i : Fin s,
            (∑ k ∈ Finset.Icc 1 (e i), ∑ d ∈ (p i - 1).divisors,
              ((p i ^ (e i - k) * d).totient : ℚ) *
                (p i : ℚ) ^ (2 * ZMod.fPrimePow (p i) (e i) n lam k d)) /
            ((p i : ℚ) ^ (e i - 1) * ((p i : ℚ) - 1)) :=
  escCount_cyclic_part_one (exists_mulEquiv_pi_zmod_of_cyclic hp hmono.injective hcard)
    hF hp he hmono hcase

/-- Product counting formula for `escCount G F n` over a finite cyclic group
`G ≃* ∀ i : Fin s, Multiplicative (ZMod (p i ^ e i))` with strictly increasing primes `p`,
positive exponents `1 ≤ e i`, smallest prime `p ⟨0, hs⟩ = 2`, and `3 ≤ e ⟨0, hs⟩`. -/
theorem escCount_cyclic_part_two {G F : Type*} [CommGroup G] [Fintype G] [Field F]
    {s n : ℕ} (hs : 0 < s) {p e : Fin s → ℕ}
    (hG : Nonempty (G ≃* ∀ i : Fin s, Multiplicative (ZMod (p i ^ e i))))
    (hF : ∃ ω : F, IsPrimitiveRoot ω (Fintype.card G))
    (hp : ∀ i, (p i).Prime) (he : ∀ i, 1 ≤ e i) (hmono : StrictMono p)
    (hp0 : p ⟨0, hs⟩ = 2) (he0 : 3 ≤ e ⟨0, hs⟩) :
    (escCount G F n : ℚ) =
      ∑ lam : Equiv.Perm.CyclePartition n,
        (1 / (Equiv.Perm.cycleTypeDenom n lam : ℚ)) *
          (((∑ k ∈ Finset.Icc 2 (e ⟨0, hs⟩), ∑ d ∈ Finset.Icc 1 2,
              ((2 ^ (e ⟨0, hs⟩ - k)).totient : ℚ) *
                (4 : ℚ) ^ ZMod.fTwoPow (e ⟨0, hs⟩) n lam k d) /
            ((2 : ℚ) ^ (e ⟨0, hs⟩ - 1))) *
          ∏ i ∈ (Finset.univ : Finset (Fin s)).erase ⟨0, hs⟩,
            (∑ k ∈ Finset.Icc 1 (e i), ∑ d ∈ (p i - 1).divisors,
              ((p i ^ (e i - k) * d).totient : ℚ) *
                (p i : ℚ) ^ (2 * ZMod.fPrimePow (p i) (e i) n lam k d)) /
            ((p i : ℚ) ^ (e i - 1) * ((p i : ℚ) - 1))) := by
  have : ∀ i : Fin s, NeZero (p i ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) (hp i).ne_zero⟩
  rw [escCount_rat_eq_sum_cyclePartition_prod_of_coprime hG
    (pairwise_coprime_card_zmod_prime_pow hp hmono.injective) hF n]
  refine Finset.sum_congr rfl fun lam _ ↦ congrArg _ ?_
  rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin s)) _ (Finset.mem_univ ⟨0, hs⟩)]
  congr 1
  · have htwo :
        (∑ᶠ ψ : MulAut (Multiplicative (ZMod (p ⟨0, hs⟩ ^ e ⟨0, hs⟩))),
          ∏ r ∈ Finset.Icc 1 n,
            (Nat.card {g : Multiplicative (ZMod (p ⟨0, hs⟩ ^ e ⟨0, hs⟩)) // (ψ ^ r) g = g} : ℚ) ^
              (2 * lam r)) /
        (Nat.card (MulAut (Multiplicative (ZMod (p ⟨0, hs⟩ ^ e ⟨0, hs⟩)))) : ℚ) =
        (∑ᶠ ψ : MulAut (Multiplicative (ZMod (2 ^ e ⟨0, hs⟩))),
          ∏ r ∈ Finset.Icc 1 n,
            (Nat.card {g : Multiplicative (ZMod (2 ^ e ⟨0, hs⟩)) // (ψ ^ r) g = g} : ℚ) ^
              (2 * lam r)) /
        (Nat.card (MulAut (Multiplicative (ZMod (2 ^ e ⟨0, hs⟩)))) : ℚ) := by
      rw [hp0]
    rw [htwo, sum_mulAut_card_fixedBy_cyclicPrimePow_two he0 lam]
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi0 : i ≠ ⟨0, hs⟩ := Finset.ne_of_mem_erase hi
    have hlt : (⟨0, hs⟩ : Fin s) < i := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi0)
    have hp_ne2 : p i ≠ 2 := (hp0 ▸ hmono hlt).ne'
    exact sum_mulAut_card_fixedBy_cyclicPrimePow_odd (hp i) (he i) (Or.inl hp_ne2) lam

/-- Cardinality-characterized form of `CommGroup.escCount_cyclic_part_two` for a finite cyclic
group `G` of order `∏ i : Fin s, p i ^ e i`. -/
theorem escCount_cyclic_part_two_of_card {G F : Type*} [CommGroup G] [Fintype G] [IsCyclic G]
    [Field F] {s n : ℕ} (hs : 0 < s) {p e : Fin s → ℕ}
    (hF : ∃ ω : F, IsPrimitiveRoot ω (Fintype.card G))
    (hp : ∀ i, (p i).Prime) (he : ∀ i, 1 ≤ e i) (hmono : StrictMono p)
    (hcard : Fintype.card G = ∏ i : Fin s, p i ^ e i)
    (hp0 : p ⟨0, hs⟩ = 2) (he0 : 3 ≤ e ⟨0, hs⟩) :
    (escCount G F n : ℚ) =
      ∑ lam : Equiv.Perm.CyclePartition n,
        (1 / (Equiv.Perm.cycleTypeDenom n lam : ℚ)) *
          (((∑ k ∈ Finset.Icc 2 (e ⟨0, hs⟩), ∑ d ∈ Finset.Icc 1 2,
              ((2 ^ (e ⟨0, hs⟩ - k)).totient : ℚ) *
                (4 : ℚ) ^ ZMod.fTwoPow (e ⟨0, hs⟩) n lam k d) /
            ((2 : ℚ) ^ (e ⟨0, hs⟩ - 1))) *
          ∏ i ∈ (Finset.univ : Finset (Fin s)).erase ⟨0, hs⟩,
            (∑ k ∈ Finset.Icc 1 (e i), ∑ d ∈ (p i - 1).divisors,
              ((p i ^ (e i - k) * d).totient : ℚ) *
                (p i : ℚ) ^ (2 * ZMod.fPrimePow (p i) (e i) n lam k d)) /
            ((p i : ℚ) ^ (e i - 1) * ((p i : ℚ) - 1))) :=
  escCount_cyclic_part_two hs (exists_mulEquiv_pi_zmod_of_cyclic hp hmono.injective hcard)
    hF hp he hmono hp0 he0

/-! ### Squarefree cyclic groups at `n = 1` and concrete evaluations -/

private def cyclePartOne : Equiv.Perm.CyclePartition 1 where
  toFun i := if i = 1 then 1 else 0
  eq_zero_of_notMem i hi := by simp only [Finset.mem_Icc] at hi; rw [ite_eq_right (by omega)]
  sum_mul_eq := by simp

private lemma cyclePartOne_apply_one : cyclePartOne 1 = 1 := rfl

private lemma cycleTypeDenom_cyclePartOne : Equiv.Perm.cycleTypeDenom 1 cyclePartOne = 1 := by
  rw [Equiv.Perm.cycleTypeDenom_def, Finset.Icc_self, Finset.prod_singleton, cyclePartOne_apply_one]
  decide

private lemma sum_cyclePartition_one_eq {M : Type*} [AddCommMonoid M]
    (f : Equiv.Perm.CyclePartition 1 → M) :
    ∑ lam : Equiv.Perm.CyclePartition 1, f lam = f cyclePartOne := by
  have huniv : (Finset.univ : Finset (Equiv.Perm.CyclePartition 1)) = {cyclePartOne} := by
    ext lam
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    refine Equiv.Perm.CyclePartition.ext_on_Icc fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hi1 : i = 1 := by omega
    subst hi1
    rw [cyclePartOne_apply_one]
    simpa using lam.sum_mul_apply_eq
  rw [huniv, Finset.sum_singleton]

/-- If `G` is isomorphic to a direct product `∀ i : Fin s, Multiplicative (ZMod (p i))` for an
injective family of primes `p`, and `F` contains a primitive `|G|`-th root of unity, then
`escCount G F 1 = ∏ i : Fin s, (p i + 2)`. -/
theorem escCount_cyclic_squarefree_one {G F : Type*} [CommGroup G] [Fintype G] [Field F]
    {s : ℕ} {p : Fin s → ℕ}
    (hG : Nonempty (G ≃* ∀ i : Fin s, Multiplicative (ZMod (p i))))
    (hF : ∃ ω : F, IsPrimitiveRoot ω (Fintype.card G))
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    escCount G F 1 = ∏ i : Fin s, (p i + 2) := by
  obtain ⟨eG⟩ := hG
  have hG1 : Nonempty (G ≃* ∀ i : Fin s, Multiplicative (ZMod (p i ^ 1))) :=
    ⟨eG.trans (MulEquiv.piCongrRight fun i ↦ by rw [pow_one])⟩
  have hmain := escCount_cyclic_of_injective_prime (n := 1) hG1 hF hp hinj
    (fun _ ↦ le_rfl) (fun _ ↦ Or.inr (by decide))
  rw [sum_cyclePartition_one_eq, cycleTypeDenom_cyclePartOne, Nat.cast_one, div_one, one_mul]
    at hmain
  have hfac : ∀ i : Fin s,
      (∑ k ∈ Finset.Icc 1 1, ∑ d ∈ (p i - 1).divisors,
        ((p i ^ (1 - k) * d).totient : ℚ) *
          (p i : ℚ) ^ (2 * ZMod.fPrimePow (p i) 1 1 cyclePartOne k d)) /
      ((p i : ℚ) ^ (1 - 1) * ((p i : ℚ) - 1)) = ((p i : ℚ) + 2) := fun i ↦ by
    have hpi := hp i
    have hp_sub1_pos : 0 < p i - 1 := Nat.sub_pos_of_lt hpi.one_lt
    have h1mem : 1 ∈ (p i - 1).divisors := Nat.one_mem_divisors.mpr hp_sub1_pos.ne'
    have htot_sum : ∑ d ∈ (p i - 1).divisors, (d.totient : ℚ) = (p i : ℚ) - 1 := by
      have hq : (∑ d ∈ (p i - 1).divisors, (d.totient : ℚ)) = ((p i - 1 : ℕ) : ℚ) := by
        exact_mod_cast Nat.sum_totient_divisors_eq hp_sub1_pos
      rwa [Nat.cast_sub hpi.one_lt.le, Nat.cast_one] at hq
    rw [← Finset.add_sum_erase _ _ h1mem, Nat.totient_one, Nat.cast_one] at htot_sum
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul]
    rw [← Finset.add_sum_erase _ _ h1mem, Nat.totient_one, Nat.cast_one, one_mul,
      ZMod.fPrimePow_e_eq, Nat.div_one, Finset.Icc_self, Finset.sum_singleton, mul_one,
      cyclePartOne_apply_one, mul_one]
    have herase :
        ∑ d ∈ (p i - 1).divisors.erase 1,
          (d.totient : ℚ) * (p i : ℚ) ^ (2 * ZMod.fPrimePow (p i) 1 1 cyclePartOne 1 d) =
        ∑ d ∈ (p i - 1).divisors.erase 1, (d.totient : ℚ) :=
      Finset.sum_congr rfl fun d hd ↦ by
        have hd_gt : 1 < d := by
          have hd_pos := Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase hd)
          have hd_ne := Finset.ne_of_mem_erase hd
          omega
        rw [ZMod.fPrimePow_eq_zero_of_lt cyclePartOne hd_gt, mul_zero, pow_zero, mul_one]
    rw [herase]
    have hrest : ∑ d ∈ (p i - 1).divisors.erase 1, (d.totient : ℚ) = (p i : ℚ) - 2 := by linarith
    rw [hrest]
    have hlt : (1 : ℚ) < (p i : ℚ) := by exact_mod_cast hpi.one_lt
    have hp1_ne : (p i : ℚ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hrat : (escCount G F 1 : ℚ) = ((∏ i : Fin s, (p i + 2) : ℕ) : ℚ) := by
    rw [hmain, Nat.cast_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [hfac i]; push_cast; rfl
  exact_mod_cast hrat

/-- Cardinality-characterized form of `CommGroup.escCount_cyclic_squarefree_one` for a finite
cyclic group `G` of squarefree order `∏ i : Fin s, p i`. -/
theorem escCount_cyclic_squarefree_one_of_card {G F : Type*} [CommGroup G] [Fintype G]
    [IsCyclic G] [Field F] {s : ℕ} {p : Fin s → ℕ}
    (hF : ∃ ω : F, IsPrimitiveRoot ω (Fintype.card G))
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hcard : Fintype.card G = ∏ i : Fin s, p i) :
    escCount G F 1 = ∏ i : Fin s, (p i + 2) := by
  have hcard1 : Fintype.card G = ∏ i : Fin s, p i ^ (fun _ ↦ 1) i := by
    simpa using hcard
  obtain ⟨eG1⟩ := exists_mulEquiv_pi_zmod_of_cyclic hp hinj hcard1
  have hG : Nonempty (G ≃* ∀ i : Fin s, Multiplicative (ZMod (p i))) :=
    ⟨eG1.trans (MulEquiv.piCongrRight fun i ↦ by rw [pow_one])⟩
  exact escCount_cyclic_squarefree_one hG hF hp hinj

/-- Scoped primality witness for `ZMod 7`. -/
scoped instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Scoped primality witness for `ZMod 73`. -/
scoped instance instFactPrimeSeventyThree : Fact (Nat.Prime 73) := ⟨by decide⟩

private lemma isPrimitiveRoot_three_zmod_seven : IsPrimitiveRoot (3 : ZMod 7) 6 := by
  refine IsPrimitiveRoot.mk_of_lt (3 : ZMod 7) (by decide) (by decide) fun k hk0 hk6 ↦ ?_
  interval_cases k <;> decide

/-- Concrete non-degenerate intended-domain evaluation on a squarefree cyclic group:
`escCount (Multiplicative (ZMod 6)) (ZMod 7) 1 = 20`. -/
theorem escCount_zmod_six_zmod_seven_one :
    escCount (Multiplicative (ZMod 6)) (ZMod 7) 1 = 20 := by
  let p : Fin 2 → ℕ := ![2, 3]
  have hp : ∀ i : Fin 2, (p i).Prime := fun i ↦ by fin_cases i <;> decide
  have hinj : Function.Injective p := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [p] at hij ⊢
  have hF : ∃ ω : ZMod 7, IsPrimitiveRoot ω (Fintype.card (Multiplicative (ZMod 6))) := by
    refine ⟨3, ?_⟩
    rw [Fintype.card_multiplicative, ZMod.card]
    exact isPrimitiveRoot_three_zmod_seven
  have hcard : Fintype.card (Multiplicative (ZMod 6)) = ∏ i : Fin 2, p i := by decide
  rw [escCount_cyclic_squarefree_one_of_card hF hp hinj hcard]
  decide

private lemma isPrimitiveRoot_fiftyTwo_zmod_seventyThree : IsPrimitiveRoot (52 : ZMod 73) 24 := by
  refine IsPrimitiveRoot.mk_of_lt (52 : ZMod 73) (by decide) (by decide) fun k hk0 hk24 ↦ ?_
  interval_cases k <;> decide

private def prodZModEightThreeEquivPi :
    Multiplicative (ZMod 8 × ZMod 3) ≃*
      ∀ i : Fin 2, Multiplicative (ZMod ((![2, 3] : Fin 2 → ℕ) i ^ (![3, 1] : Fin 2 → ℕ) i)) where
  toFun x i := match i with
    | ⟨0, _⟩ => Multiplicative.ofAdd x.toAdd.1
    | ⟨1, _⟩ => Multiplicative.ofAdd x.toAdd.2
  invFun f := Multiplicative.ofAdd ((f 0).toAdd, (f 1).toAdd)
  left_inv _ := rfl
  right_inv _ := funext fun i ↦ match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  map_mul' _ _ := funext fun i ↦ match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

/-- Concrete non-degenerate intended-domain evaluation on a cyclic group with a `2 ^ 3` primary
component: `escCount (Multiplicative (ZMod 8 × ZMod 3)) (ZMod 73) 1 = 110`. -/
theorem escCount_zmod_eight_prod_zmod_three_zmod_seventyThree_one :
    escCount (Multiplicative (ZMod 8 × ZMod 3)) (ZMod 73) 1 = 110 := by
  let G := Multiplicative (ZMod 8 × ZMod 3)
  let p : Fin 2 → ℕ := ![2, 3]
  let e : Fin 2 → ℕ := ![3, 1]
  have hs : 0 < 2 := by decide
  have hp : ∀ i : Fin 2, (p i).Prime := fun i ↦ by fin_cases i <;> decide
  have he : ∀ i : Fin 2, 1 ≤ e i := fun i ↦ by fin_cases i <;> decide
  have hmono : StrictMono p := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [p] at hij ⊢
  have hω24 : IsPrimitiveRoot (52 : ZMod 73) 24 := isPrimitiveRoot_fiftyTwo_zmod_seventyThree
  have hF : ∃ ω : ZMod 73, IsPrimitiveRoot ω (Fintype.card G) := by
    refine ⟨52, ?_⟩
    rw [show Fintype.card G = 24 from by decide]
    exact hω24
  have hF8 : ∃ ω : ZMod 73, IsPrimitiveRoot ω (Fintype.card (Multiplicative (ZMod 8))) := by
    refine ⟨52 ^ 3, ?_⟩
    rw [show Fintype.card (Multiplicative (ZMod 8)) = 8 from by decide]
    exact hω24.pow (by decide) (by decide)
  have hF3 : ∃ ω : ZMod 73, IsPrimitiveRoot ω (Fintype.card (Multiplicative (ZMod 3))) := by
    refine ⟨52 ^ 8, ?_⟩
    rw [show Fintype.card (Multiplicative (ZMod 3)) = 3 from by decide]
    exact hω24.pow (by decide) (by decide)
  have h22 := escCount_cyclic_part_two (G := G) (F := ZMod 73) (n := 1) hs
    ⟨prodZModEightThreeEquivPi⟩ hF hp he hmono rfl le_rfl
  have h0 : (⟨0, hs⟩ : Fin 2) = 0 := rfl
  rw [sum_cyclePartition_one_eq, cycleTypeDenom_cyclePartOne, Nat.cast_one, div_one, one_mul, h0,
    show (Finset.univ : Finset (Fin 2)).erase 0 = {1} from by decide,
    Finset.prod_singleton] at h22
  change (escCount G (ZMod 73) 1 : ℚ) =
    ((∑ k ∈ Finset.Icc 2 3, ∑ d ∈ Finset.Icc 1 2,
        ((2 ^ (3 - k)).totient : ℚ) * (4 : ℚ) ^ ZMod.fTwoPow 3 1 cyclePartOne k d) /
      ((2 : ℚ) ^ (3 - 1))) *
    ((∑ k ∈ Finset.Icc 1 1, ∑ d ∈ (3 - 1).divisors,
        ((3 ^ (1 - k) * d).totient : ℚ) *
          (3 : ℚ) ^ (2 * ZMod.fPrimePow 3 1 1 cyclePartOne k d)) /
      ((3 : ℚ) ^ (1 - 1) * ((3 : ℚ) - 1))) at h22
  have h8_thm := escCount_cyclic_twoPow_three_le (G := Multiplicative (ZMod 8)) (F := ZMod 73)
    (n := 1) hF8 Nat.prime_two (by decide : Fintype.card (Multiplicative (ZMod 8)) = 2 ^ 3)
    rfl (by decide)
  have h8_val : escCount (Multiplicative (ZMod 8)) (ZMod 73) 1 = 22 := by
    rw [escCount_cyclic_twoPow_one hF8 Nat.prime_two
      (by decide : Fintype.card (Multiplicative (ZMod 8)) = 2 ^ 3) rfl (by decide)]
    decide
  have hfac2 :
      ((∑ k ∈ Finset.Icc 2 3, ∑ d ∈ Finset.Icc 1 2,
          ((2 ^ (3 - k)).totient : ℚ) * (4 : ℚ) ^ ZMod.fTwoPow 3 1 cyclePartOne k d) /
        ((2 : ℚ) ^ (3 - 1))) = 22 := by
    rw [h8_val] at h8_thm
    simp_rw [sum_cyclePartition_one_eq, cycleTypeDenom_cyclePartOne, Nat.cast_one, div_one]
      at h8_thm
    rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
    have hrew :
        ∑ d ∈ Finset.Icc 1 2,
          (∑ k ∈ Finset.Icc 2 3,
            ((2 ^ (3 - k)).totient : ℚ) * (4 : ℚ) ^ ZMod.fTwoPow 3 1 cyclePartOne k d) *
          ((2 : ℚ) ^ (3 - 1))⁻¹ =
        ∑ d ∈ Finset.Icc 1 2, ∑ k ∈ Finset.Icc 2 3,
          (((2 ^ (3 - k)).totient : ℚ) / (2 : ℚ) ^ (3 - 1)) *
            (4 : ℚ) ^ ZMod.fTwoPow 3 1 cyclePartOne k d :=
      Finset.sum_congr rfl fun d _ ↦ by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrew, ← h8_thm]; norm_num
  have h3_thm := escCount_cyclic_primePow_of_odd_or_le_two (G := Multiplicative (ZMod 3))
    (F := ZMod 73) (n := 1) hF3 Nat.prime_three le_rfl
    (by decide : Fintype.card (Multiplicative (ZMod 3)) = 3 ^ 1) (Or.inl (by decide))
  have h3_cor := escCount_cyclic_prime (G := Multiplicative (ZMod 3)) (F := ZMod 73) (n := 1)
    hF3 Nat.prime_three (by decide : Fintype.card (Multiplicative (ZMod 3)) = 3)
  rw [show (3 - 1 : ℕ).divisors.filter (· ≤ 1) = {1} from by decide, Finset.sum_singleton,
    Nat.totient_one, sum_cyclePartition_one_eq, cycleTypeDenom_cyclePartOne, Nat.div_one,
    Finset.Icc_self, Finset.sum_singleton, mul_one, cyclePartOne_apply_one] at h3_cor
  have hfac3 :
      ((∑ k ∈ Finset.Icc 1 1, ∑ d ∈ (3 - 1).divisors,
          ((3 ^ (1 - k) * d).totient : ℚ) *
            (3 : ℚ) ^ (2 * ZMod.fPrimePow 3 1 1 cyclePartOne k d)) /
        ((3 : ℚ) ^ (1 - 1) * ((3 : ℚ) - 1))) = 5 := by
    rw [h3_cor] at h3_thm
    simp only [Nat.sub_self, show Finset.Icc 1 0 = ∅ from by decide, Finset.sum_empty, add_zero,
      sum_cyclePartition_one_eq, cycleTypeDenom_cyclePartOne, Nat.cast_one, div_one] at h3_thm
    rw [Finset.Icc_self, Finset.sum_singleton]
    simp only [Nat.sub_self, pow_zero, one_mul]
    norm_num at h3_thm ⊢; linarith
  have hrat : (escCount G (ZMod 73) 1 : ℚ) = ((110 : ℕ) : ℚ) := by rw [h22, hfac2, hfac3]; norm_num
  exact_mod_cast hrat

end CommGroup

end Papers.arxiv_math_0612500

end
