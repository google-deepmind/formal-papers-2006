# Classification of Element Systems over Finite Commutative Groups (`arXiv:math/0612500v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Classification of Element Systems over Finite Commutative Groups* by Junqin Li,
Shouchuan Zhang, Hengtai Wang, and Min Wu (`arXiv:math/0612500v3`).

All Lean declarations in this formalization live inside `namespace Papers.arxiv_math_0612500`.

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing the compiled source
`main.tex` of `arXiv:math/0612500v3` (ending at `\end{document}`, licensed under `CC BY 3.0`).
Section, theorem, lemma, corollary, definition, and equation numbers below follow the compiled
numbering of `main.tex` (where `\addtocounter{section}{-1}` numbers Introduction as Section 0,
Preliminaries as Section 1, Cycle $p$-group as Section 2, Finite Cycle Groups as Section 3,
Primary Commutative Groups as Section 4, and Finite Commutative Groups as Section 5). Both
entries below are verified directly against the compiled source using Lean 4 counterexamples on
genuine carriers satisfying all standing assumptions of the paper, together with their repaired
formalizations.

---

### 1. Converse Fiber Size in Section 2, Lemma 2.3(iii) (`p = 2`, `e ≥ 3`)

- **Source location**: `main.tex`, Section 2 (*Cycle $p$-group*), Lemma 2.3(iii) and the
  immediately following Remark.
- **Description of discrepancy**:
  For $p = 2$ and $e \ge 3$, Lemma 2.3(iii) states that every $i \in (\mathbb{Z}/2^e\mathbb{Z})^\times$ has
  order vector $\vec{\delta}_e(i) = \vec{\delta}_e^{(k,d)}$ for some $d \in \{1, 2\}$ and $2 \le k \le e$,
  and asserts conversely that for every $d \in \{1, 2\}$ and $2 \le k \le e$, there are exactly
  $\varphi(2^{e-k})$ elements $i \in (\mathbb{Z}/2^e\mathbb{Z})^\times$ satisfying
  $\vec{\delta}_e(i) = \vec{\delta}_e^{(k,d)}$.

  However, as noted in the paper's Remark following Lemma 2.3,
  $$\vec{\delta}_e^{(e-1,2)} = \vec{\delta}_e^{(e,2)} = (1, 2, \dots, 2).$$
  Because $(\mathbb{Z}/2^e\mathbb{Z})^\times \cong \langle -1 \rangle \times \langle 5 \rangle \cong C_2 \times C_{2^{e-2}}$,
  the two distinct units $-1$ (corresponding to $k = e$, $d = 2$) and $-5^{2^{e-3}}$ (corresponding to
  $k = e - 1$, $d = 2$) both have multiplicative order $2$ modulo $2^s$ for every $2 \le s \le e$.
  Hence for $d = 2$ and $k \in \{e - 1, e\}$, the fiber $\{u \in (\mathbb{Z}/2^e\mathbb{Z})^\times : \vec{\delta}_e(u) = \vec{\delta}_e^{(k,2)}\}$
  has cardinality $2$, whereas $\varphi(2^{e-e}) = \varphi(1) = 1$ and $\varphi(2^{e-(e-1)}) = \varphi(2) = 1$.
- **Lean 4 counterexamples (`Papers/arxiv_math_0612500/CyclicPGroupDelta.lean`, in `namespace Papers.arxiv_math_0612500`)**:
  - `ZMod.erratum_lemma1_4_iii_fiber_two_e`: for every `e ≥ 3`,
    `Nat.card {u : (ZMod (2 ^ e))ˣ // vecDeltaUnit u = vecDeltaTwoKD e e 2} = 2 ≠ Nat.totient (2 ^ (e - e))`.
  - `ZMod.erratum_lemma1_4_iii_fiber_two_pred`: for every `e ≥ 3`,
    `Nat.card {u : (ZMod (2 ^ e))ˣ // vecDeltaUnit u = vecDeltaTwoKD e (e - 1) 2} = 2 ≠ Nat.totient (2 ^ (e - (e - 1)))`.
- **Amended formulation and impact**:
  - `ZMod.card_vecDeltaUnit_two_eq_vecDeltaTwoKD` proves the exact fiber cardinality: `2` when
    `d = 2 ∧ (k = e - 1 ∨ k = e)`, and `Nat.totient (2 ^ (e - k))` otherwise.
  - `ZMod.twoPowUnitDeltaBucket` partitions `(ZMod (2 ^ e))ˣ` into pairwise disjoint `(k, d)`-buckets
    over `(d, k) ∈ {1, 2} × Icc 2 e` (`ZMod.twoPowUnitDeltaBucket_pairwiseDisjoint`,
    `ZMod.biUnion_twoPowUnitDeltaBucket`), each of exact cardinality `Nat.totient (2 ^ (e - k))`
    (`ZMod.card_twoPowUnitDeltaBucket`), with every element having order vector `vecDeltaTwoKD e k d`.
    Summing over this bucket partition preserves Theorem 2.4(ii) (`CommGroup.escCount_cyclic_twoPow_three_le`)
    and Theorem 3.2(ii) (`CommGroup.escCount_cyclic_part_two`) without alteration.

---

### 2. Character Parameterization and Congruence System (5.4) in Section 5 (Theorem 5.1)

- **Source location**: `main.tex`, Section 5 (*Finite Commutative Groups*), character definition,
  Eqs. (5.1)–(5.5), and Theorem 5.1 (note that in the raw TeX source, Theorem 5.1 reuses the
  internal label of Theorem 4.2).
- **Description of discrepancy**:
  Let $G = \langle h_1 \rangle \times \cdots \times \langle h_s \rangle$ be a finite commutative group of order
  $m = \prod_{i=1}^s m_i$ ($m_i = p_i^{e_i}$), and let $\omega \in F$ be a primitive $m$-th root of unity.
  Section 5 parameterizes $\widehat{G}$ by all tuples $\vec{l} \in (\mathbb{Z}_m)^s$ via
  $\chi_{\vec{l}}(h_i) = \omega^{l_i}$, takes integer matrix lifts $A, B \in M_{s\times s}(\mathbb{Z})$
  with $\phi(h) = hA$ and $\phi^{-1}(h) = hB^T$, and defines $\mu_{\phi,r}$ as the number
  of solutions to Eq. (5.4), $(B^r - I)X = 0$, in $(\mathbb{Z}_m)^s$. Two issues arise whenever $s \ge 2$
  (already on the Klein four-group $G = C_2 \times C_2$ over $F = \mathbb{Z}_5$ with $\omega = 2$, $m = 4$, $m_1 = m_2 = 2$):
  1. *Invalid character coordinates*: For a tuple $\vec{l} \in (\mathbb{Z}_m)^s$, the assignment
     $h_i \mapsto \omega^{l_i}$ extends to a group homomorphism $G \to F^\times$ only when
     $(\omega^{l_i})^{m_i} = 1$, i.e. $m_i l_i \equiv 0 \pmod{m}$ for every $i$. On $G = C_2 \times C_2$,
     $\omega = 2 \in \mathbb{Z}_5$, and $\vec{l} = (1, 0) \in (\mathbb{Z}_4)^2$, we have $\omega^{l_1} = 2$
     with $2^2 = 4 \ne 1$, so no character maps $h_1 \mapsto 2$ (`CommGroup.erratum_sec4_invalid_char`).
  2. *Lift dependence and discrepancy in Eq. (5.4) and Theorem 5.1*: The relation
     $\phi^{-1}(h) = h B^T$ determines $B_{j i}$ only modulo $m_i$, whereas Eq. (5.4) solves $(B^r - I)X = 0$
     modulo $m$. For $G = C_2 \times C_2$ and $\phi = \mathrm{id}$, both $B_1 = I$ and $B_2 = 3I$ represent
     $(\mathrm{id}^{-1})^T$, yet $(B_1 - I)X = 0$ has $16$ solutions in $(\mathbb{Z}_4)^2$ while $(B_2 - I)X = 0$
     has $4$ solutions (`CommGroup.erratum_sec4_literal_depends_on_lift`). Moreover, taking the canonical
     $\{0,1\}$-valued matrix lifts (`CommGroup.autMatrix`, `CommGroup.invAutTransposeMatrix`) at $n = 1$
     gives a literal $(\mathbb{Z}_4)^2$ Burnside sum equal to $15$, whereas the true count is
     $\mathcal{N}(C_2 \times C_2, 1) = 5$ (`CommGroup.erratum_sec4_literal_formula_false`).
- **Lean 4 counterexamples (`Papers/arxiv_math_0612500/FiniteCommutativeGroup.lean`, in `namespace Papers.arxiv_math_0612500`)**:
  - `CommGroup.erratum_sec4_invalid_char`: on `Multiplicative (ZMod 2 × ZMod 2)` over `ZMod 5` with `ω = 2`,
    `l = ![1, 0] : Fin 2 → ZMod 4` corresponds to no character `G →* (ZMod 5)ˣ`.
  - `CommGroup.erratum_sec4_literal_depends_on_lift`: for `φ = 1`, both `B₁ = 1` and `B₂ = 3 • 1` satisfy
    `CommGroup.IsInvAutTransposeMatrix`, with solution counts `16` vs. `4` in `Fin 2 → ZMod 4`.
  - `CommGroup.erratum_sec4_literal_formula_false`: canonical `{0, 1}` matrix lifts yield `15` for the
    literal `(ZMod 4)^2` Burnside sum at `n = 1`, whereas `CommGroup.escCount G (ZMod 5) 1 = 5`.
- **Formalized statement**:
  - `CommGroup.charCoordSubgroup` restricts character coordinates to $\{l \in (\mathbb{Z}_m)^s : \forall i,\, (m_i : \mathbb{Z}) \cdot l_i = 0\}$,
    which is multiplicatively isomorphic to `G →* Fˣ` (`CommGroup.charCoordMulEquiv`) and invariant under
    left multiplication by any inverse-transpose lift `B` (`CommGroup.charCoord_mulVec_mem`,
    `CommGroup.sum_mul_lift_eq_of_dvd`).
  - `CommGroup.charSolCount` counts solutions of `(B ^ r - 1) *ᵥ l = 0` inside `charCoordSubgroup mVec`,
    matching the fixed-character count (`CommGroup.charSolCount_eq_card_fixedChar`) independently of the
    chosen lift `B`.
  - `CommGroup.escCount_finiteCommGroup` and `CommGroup.escCount_finiteCommGroup_exists_basis` establish
    the repaired Theorem 5.1 Burnside–cycle-type formula, confirmed on the non-degenerate mixed-exponent
    group `C_2 × C_4` over `ZMod 17` (`CommGroup.escCount_zmod_two_prod_zmod_four`, giving `19`).

## Source & Attribution

- **Title**: *Classification of Element Systems over Finite Commutative Groups*
- **Authors**: Junqin Li, Shouchuan Zhang, Hengtai Wang, Min Wu (listed in the compiled `main.tex`
  title block of `arXiv:math/0612500v3` as Junqin Li, Min Wu, Hengtai Wang, and Shouchuan Zhang)
- **Copyright**: Copyright © 2006 the author(s) (retained under CC BY 3.0; no explicit copyright notice is
  included in `main.tex`)
- **Source**: [https://arxiv.org/abs/math/0612500](https://arxiv.org/abs/math/0612500) (`arXiv:math/0612500v3`,
  `arXiv math.GR`, submitted `2006-12-18`, v3 updated `2012-03-11`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`),
  [https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/)
  (legal code: [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is without
  warranties of any kind (see Sections 5 and 6 of `https://creativecommons.org/licenses/by/3.0/legalcode`).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_math_0612500.lean`,
  `Papers/arxiv_math_0612500/*.lean`, and `README.md`) is an AI-generated adapted work
  translating the mathematical statements and proofs of `arXiv:math/0612500v3` into Lean 4, with repaired
  formulations for two statement discrepancies documented in `## Formalization Notes`.
  No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all compiled mathematical content in `main.tex` of `arXiv:math/0612500v3`
(stopping strictly at `\end{document}` and excluding the unrelated trailing draft note after `\end{document}`):

- **Axioms & completeness**: Proven under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`),
  zero `sorry`, and no extra axioms or megatheorems. All paper declarations reside inside
  `namespace Papers.arxiv_math_0612500`.
- **Discrepancy repairs & generalizations**:
  - In Section 2 (Lemma 2.3(iii)), the literal converse fiber cardinality fails for `p = 2, e ≥ 3`, `d = 2`,
    and `k ∈ {e - 1, e}`; the formalization proves Lean counterexamples (`ZMod.erratum_lemma1_4_iii_fiber_two_e`,
    `ZMod.erratum_lemma1_4_iii_fiber_two_pred`), establishes the exact fiber count (`ZMod.card_vecDeltaUnit_two_eq_vecDeltaTwoKD`),
    and decomposes `(ZMod (2 ^ e))ˣ` into disjoint buckets (`ZMod.twoPowUnitDeltaBucket`) so Theorem 2.4(ii)
    and Theorem 3.2(ii) hold without alteration.
  - In Section 5 (Theorem 5.1), the literal `(ZMod m)^s` character parameterization and congruence count in Eq. (5.4)
    have lift-dependence and validity counterexamples when `s ≥ 2`; the formalization provides Lean counterexamples
    (`CommGroup.erratum_sec4_invalid_char`, `CommGroup.erratum_sec4_literal_depends_on_lift`,
    `CommGroup.erratum_sec4_literal_formula_false`) and proves the repaired counting theorem (`CommGroup.escCount_finiteCommGroup`,
    `CommGroup.escCount_finiteCommGroup_exists_basis`) using the valid character coordinate subgroup `CommGroup.charCoordSubgroup`.
  - Theorems 2.4 and 3.2 and Corollary 2.7 are proved for all `n : ℕ` (generalizing the paper's `1 ≤ n` convention).

See `## Formalization Notes` for full details of both discrepancies.

## Section-to-Module Map

All declaration names below are relative to `namespace Papers.arxiv_math_0612500`.

| Paper section | Compiled results | Lean module | Main formalized results |
|:--- |:--- |:--- |:--- |
| §1 Preliminaries | Lemma 1.1, Theorem 1.2 | `Papers/arxiv_math_0612500/Preliminaries.lean` | `Equiv.Perm.CyclePartition`, `Equiv.Perm.card_filter_cyclePartition`, `Nat.totient_eq_mul_prod_prime_sub_one_rat`, `Nat.sum_totient_divisors_eq`, `Equiv.Perm.sum_inv_cycleTypeDenom_eq_one`, `MulAction.card_orbitRelQuotient_eq_burnside` |
| §1 ESC & Burnside Reduction | Definition 1.3, Eq. (1.1) | `Papers/arxiv_math_0612500/Defs.lean` | `Group.ESC`, `Group.ESC.Isomorphic`, `Group.ESC.instMulActionProdMulAutPerm`, `Group.ESC.orbitRel_iff_isomorphic`, `CommGroup.escCount`, `CommGroup.escCount_rat_eq_burnside_double_sum`, `CommGroup.card_fixedChar_eq_card_fixedElem`, `CommGroup.card_fixedBy_esc_eq_prod_fullCycleType_of_exists_isPrimitiveRoot` |
| §2 Order Vectors & Generators | Definition 2.1, Lemma 2.2, Lemma 2.3 | `Papers/arxiv_math_0612500/CyclicPGroupDelta.lean` | `ZMod.deltaOrder`, `ZMod.vecDelta`, `ZMod.vecDeltaUnit`, `ZMod.exists_common_primitive_root_prime_pow`, `ZMod.unitsTwoPowEquiv_five_neg_one`, `ZMod.card_addOrderOf_eq_totient`, `ZMod.card_vecDeltaUnit_eq_vecDeltaKD`, `ZMod.twoPowUnitDeltaBucket`, `ZMod.card_vecDeltaUnit_two_eq_vecDeltaTwoKD`, Note 1 counterexamples |
| §2 Cycle `p`-Groups | Theorem 2.4, Corollaries 2.5, 2.6, 2.7 | `Papers/arxiv_math_0612500/CyclicPGroup.lean` | `ZMod.fPrimePow`, `ZMod.fTwoPow`, `CommGroup.escCount_cyclic_primePow_of_odd_or_le_two`, `CommGroup.escCount_cyclic_primePow_of_odd_or_le_two_eq`, `CommGroup.escCount_cyclic_twoPow_three_le`, `CommGroup.escCount_cyclic_twoPow_three_le_eq`, `CommGroup.escCount_cyclic_primePow_one_of_odd_or_le_two`, `CommGroup.escCount_cyclic_twoPow_one`, `CommGroup.escCount_cyclic_primePow_two_of_odd`, `CommGroup.escCount_cyclic_four_two`, `CommGroup.escCount_cyclic_two_two`, `CommGroup.escCount_cyclic_twoPow_two`, `CommGroup.escCount_cyclic_prime` |
| §3 Finite Cycle Groups | Lemma 3.1, Theorem 3.2, Corollary 3.3 | `Papers/arxiv_math_0612500/FiniteCyclicGroup.lean` | `ZMod.zmodPiMulEquivOfPairwiseCoprime`, `MulAut.piMulEquivOfCoprime`, `CommGroup.piMonoidHomEquiv`, `CommGroup.card_fixedBy_esc_pi_of_coprime`, `CommGroup.escCount_cyclic_part_one`, `CommGroup.escCount_cyclic_part_two`, `CommGroup.escCount_cyclic_squarefree_one`, evaluations on `ZMod 6` (`20`) and `ZMod 8 × ZMod 3` (`110`) |
| §4 Primary Commutative Groups | Lemma 4.1, Eqs. (4.1)–(4.5), Theorem 4.2 | `Papers/arxiv_math_0612500/PrimaryGroup.lean` | `CommGroup.exists_mulEquiv_pi_zmod_prime`, `CommGroup.mulAutEquivGL`, `CommGroup.card_mulAut_primary`, `Matrix.rank_inv_transpose_pow_sub_one`, `CommGroup.escCount_primary_rat`, evaluation on `Multiplicative (Fin 2 → ZMod 2)` (`5`) |
| §5 Finite Commutative Groups | Eqs. (5.1)–(5.5), Theorem 5.1 | `Papers/arxiv_math_0612500/FiniteCommutativeGroup.lean` | `CommGroup.exists_mulEquiv_pi_zmod_prime_pow`, `CommGroup.IsAutMatrix`, `CommGroup.IsInvAutTransposeMatrix`, `CommGroup.elemSolCount`, `CommGroup.charCoordSubgroup`, `CommGroup.charSolCount`, `CommGroup.escCount_finiteCommGroup`, `CommGroup.escCount_finiteCommGroup_exists_basis`, Note 2 counterexamples, evaluation on `Multiplicative (ZMod 2 × ZMod 4)` (`19`) |
| Umbrella export | All compiled sections | `Papers/arxiv_math_0612500.lean` | Public re-export of all seven submodules |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_math_0612500
lake exe module-system PaperLib Papers
```
