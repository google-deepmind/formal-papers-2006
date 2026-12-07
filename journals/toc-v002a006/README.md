# Separation of Multilinear Circuit and Formula Size (`toc-v002a006`)

> This formalization is of the published version of the paper (DOI `10.4086/toc.2006.v002a006`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Ran Raz, *"Separation of Multilinear Circuit and Formula Size"*, Theory of Computing 2(6):121–135 (2006), DOI `10.4086/toc.2006.v002a006`, proved entirely under standard Lean axioms.

## Source & Attribution

- **Title**: *Separation of Multilinear Circuit and Formula Size*
- **Author(s)**: Ran Raz
- **Copyright**: Copyright © Ran Raz (retained under CC BY 3.0).
- **Source**: `toc-v002a006`; DOI: https://doi.org/10.4086/toc.2006.v002a006; Theory of Computing
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Over any field $F$, this formalization constructs an explicit family of multilinear polynomials `explicitPoly N F` in $N$ variables with coefficients in $\{0, 1\}$ and proves **Theorem 1.1**:

1. **Polynomial-size $O(\log^2 N)$-depth multilinear circuit**: for all $N \ge 2$, `explicitPoly N F` is computed by a syntactic multilinear (hence semantically multilinear) fan-in-2 arithmetic circuit of size $\le 524288 \cdot N^{16}$ and depth $\le 1088 \cdot (\log N)^2$.
2. **Superpolynomial multilinear formula lower bound**: for all $N \ge \mathrm{thm11Threshold}$, every semantically multilinear arithmetic formula computing `explicitPoly N F` has node count $\ge N^{10^{-10} \log N}$, with universal constants independent of $F$.

The development builds directly on canonical `Mathlib` (`MvPolynomial`, `Matrix.rank`, `AlgebraicIndependent`, `FractionRing`), `TauCeti` (`TauCeti.Probability.Distributions.Hypergeometric`), `Cslib` (`Cslib.Circuits.Formula`, `Cslib.Circuits.Circuit`, `Cslib.Circuits.Program`), and `CslibFrontier` (`Cslib.Circuits.ArithOp`, `arithSignature`, `arithInterpretationWith`, `Circuit.polynomial`, `CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerRank` for `Matrix.rank_kronecker` and `Matrix.exists_submatrix_det_ne_zero`). Two reusable textbook-general lemmas are contributed to `PaperLib`:

- `PaperLib.LinearAlgebra.Matrix.TranscendentalRank`: leading determinant coefficient of linear matrix pencils (`PaperLib.Matrix.coeff_det_X_smul_add`) and transcendental rank lower bounds under algebraically independent perturbation (`PaperLib.Matrix.rank_add_smul_ge_of_algebraicIndependent`).
- `PaperLib.Probability.Distributions.HypergeometricAntiConcentration`: mode and point-probability anti-concentration bounds for the hypergeometric distribution (`PaperLib.Probability.hypergeometricMeasure_real_singleton_le`).

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers.toc_v002a006.Defs` | Multilinear polynomials, semantic and syntactic multilinear formulas and circuits, partial-derivatives matrix $M_f$, imbalance, central paths, $k$-weakness, random partitions, and Definition 3.5 (high-rank families). |
| `Papers.toc_v002a006.MultilinearFormula` | Proposition 2.1 (syntactic normalization), Propositions 3.1 & 3.2 (additivity and Kronecker multiplicativity of $M_f$), existence of central paths, and Lemma 3.3 (rank bound for $k$-weak formulas). |
| `Papers.toc_v002a006.RandomPartition` | Proposition 4.1 (hypergeometric point anti-concentration), reduction to uniform $m$-subsets, doubling-chain extraction, Claim 4.2 (central-path imbalance probability), and Lemma 3.4 (random-partition weakness). |
| `Papers.toc_v002a006.FormulaLowerBound` | Corollaries 3.6, 3.7, and 3.8 (quantitative and asymptotic $n^{\Omega(\log n)}$ multilinear formula lower bounds for high-rank families and auxiliary-variable substitutions over extension fields). |
| `Papers.toc_v002a006.IntervalPartitions` | Intervals $\mathcal{S}$, disjoint interval pairs $\mathcal{T}$, size measure $L(t)$, $A$-balanced pairs $\mathcal{B}_A$, valid 3-partitions $\mathcal{P}(t)$, Lemmas 5.5, 5.6, 5.1, and Claim 5.7. |
| `Papers.toc_v002a006.ExplicitPoly` | Section 5.1 recursive explicit polynomial family $f_t$ (`razPolyPair`) and $f$ (`razPoly`, `razPolyFin`), syntactic variable support, multilinearity, naturality, and $\{0, 1\}$-coefficient proof. |
| `Papers.toc_v002a006.CircuitUpperBound` | Section 5.2 bottom-up syntactic multilinear circuit construction with balanced addition trees and Corollary 5.2. |
| `Papers.toc_v002a006.Separation` | Section 5.3 Claim 5.3 (exact rank $2^m$), Corollary 5.4, Section 1.3 / 5.4 Theorem 1.1 (`theorem_1_1`), and concrete joint non-vacuity witnesses over $\mathbb{Q}$. |
| `Papers.toc_v002a006` | Top-level entrypoint re-exporting all submodules. |

## Paper-to-Lean Correspondence

| Paper Reference | Lean Declaration (`Papers.toc_v002a006.*`) |
| :--- | :--- |
| Section 1.1 (Multilinear polynomials, formulas, circuits) | `IsMultilinearPoly`, `FormulaIsMultilinear`, `CircuitIsMultilinear` |
| Theorem 1.1 (Main separation) | `theorem_1_1` |
| Section 2 (Syntactic multilinear formulas & circuits) | `FormulaIsSyntacticMultilinear`, `CircuitIsSyntacticMultilinear` |
| Proposition 2.1 (Syntactic normalization) | `proposition_2_1` |
| Section 3.1 (Partial-derivatives matrix $M_f$) | `partialDerivMatrix` |
| Proposition 3.1 ($M_{f_1 + f_2} = M_{f_1} + M_{f_2}$) | `proposition_3_1` |
| Proposition 3.2 ($\operatorname{Rank}(M_{f_1 \cdot f_2}) = \operatorname{Rank}(M_{f_1}) \cdot \operatorname{Rank}(M_{f_2})$) | `proposition_3_2` |
| Section 3.2 (Unbalanced nodes, central paths, $k$-weakness) | `avgVars`, `minVars`, `imbalance`, `IsUnbalanced`, `LeafPath.IsCentral`, `LeafPath.HasUnbalanced`, `FormulaIsWeak`, `exists_central_path` |
| Lemma 3.3 ($\operatorname{Rank}(M_\Phi) \le \lvert \Phi \rvert \cdot 2^{m - k/2}$) | `lemma_3_3` |
| Lemma 3.4 (Random partition makes small formulas $n^{1/8}$-weak) | `lemma_3_4` |
| Definition 3.5 (High-rank polynomial family) | `probHighRank`, `IsHighRankFamily` |
| Corollary 3.6 (Formula lower bound for high-rank families) | `corollary_3_6_quant`, `corollary_3_6` |
| Corollary 3.7 (Auxiliary-variable substitutions over $F$) | `corollary_3_7_quant`, `corollary_3_7` |
| Corollary 3.8 (Auxiliary-variable substitutions over extension $G \supseteq F$) | `corollary_3_8_quant`, `corollary_3_8` |
| Proposition 4.1 (Hypergeometric point anti-concentration) | `proposition_4_1` |
| Claim 4.2 (Central-path imbalance probability) | `claim_4_2` |
| Section 5 ($\mathcal{S}$, $\mathcal{T}$, $L(t)$, $\mathcal{B}_A$, $\mathcal{P}(t)$) | `Interval`, `IntervalPair`, `IntervalPair.sizeL`, `IntervalPair.IsBalanced`, `IntervalPair.validTriples` |
| Lemma 5.1 (Balanced 3-partition with $L(t_i) \le 0.75 L(t)$) | `lemma_5_1`, `exists_mem_validTriples_of_isBalanced` |
| Section 5.1 (Explicit polynomial construction $f_t$, $f$) | `razPolyPair`, `razPoly`, `razPolyFin`, `isMultilinearPoly_razPolyFin`, `coeff_razPolyFin_zero_or_one` |
| Corollary 5.2 (Polynomial-size $O(\log^2 n)$-depth syntactic multilinear circuit) | `corollary_5_2` |
| Claim 5.3 ($\operatorname{Rank}(M_{f_{A', A}}) = 2^m$) | `claim_5_3_pair`, `claim_5_3` |
| Corollary 5.4 ($n^{\Omega(\log n)}$ formula lower bound for $f$) | `corollary_5_4_quant`, `corollary_5_4` |
| Lemma 5.5 (Proper balanced 2-partition) | `lemma_5_5` |
| Lemma 5.6 (Balanced 3-partition for two nonempty intervals) | `lemma_5_6` |
| Claim 5.7 (Shrinking step for balanced 3-concatenations) | `claim_5_7` |
