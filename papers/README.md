# Papers on quantum statistical experiments

[Changjian Zeng](https://orcid.org/0009-0002-4480-3801) · [Series overview (PDF, 17 pages)](Overview.pdf) · [How to verify a theorem](../README.md#verify-a-theorem)

**Start with the overview** for the three main results and a guide to the proofs. For the question of when a finite block attains the optimal asymptotic rate, go directly to [Paper 4, Sections 3–4](Paper4.pdf).

| Manuscript | Focus | Pages | Preprint DOI |
| --- | --- | ---: | --- |
| [1. Exact membership and convexity for multiple-copy majorization](Paper1.pdf) | When does some positive tensor power give majorization? | 16 | [10.5281/zenodo.25693226](https://doi.org/10.5281/zenodo.25693226) |
| [2. Obstructions and exact equality criteria in quantum experiment comparison and hypothesis testing](Paper2.pdf) | Which comparisons fail for noncommuting states, and when are testing bounds tight? | 31 | [10.5281/zenodo.25693244](https://doi.org/10.5281/zenodo.25693244) |
| [3. A Unified Theory of Finite-Dimensional Quantum Statistical Experiment Conversion](Paper3.pdf) | How do conversion rates, catalysts and memory costs depend on the experiment? | 64 | [10.5281/zenodo.25693247](https://doi.org/10.5281/zenodo.25693247) |
| [4. Exact Conversion of Finite Quantum Experiments: Rates, Critical Blocks, and Fixed Catalysts](Paper4.pdf) | Which finite blocks attain the rate, and when can one catalyst serve all lengths? | 68 | [10.5281/zenodo.25693245](https://doi.org/10.5281/zenodo.25693245) |

## Selected Lean 4 proofs

| Paper | Result | Lean declarations |
| --- | --- | --- |
| 1 | Exact membership and convexity | [Membership test](https://github.com/Changjian-Zeng/power-majorization-lean4/blob/d8087dce44ec813ec186117cc8638302fbaa990c/PowerMajorization/Endpoints.lean#L57) · [Convexity](https://github.com/Changjian-Zeng/power-majorization-lean4/blob/d8087dce44ec813ec186117cc8638302fbaa990c/PowerMajorization/Results.lean#L122) |
| 2 | Comparison and composite hypothesis testing | [Noncommuting example](../A_NoncommutativeComparison/A1_CircleOperatorAndGeomMean/QuantumDichotomyCounterexamples/Main.lean#L29) · [Equality criteria](../B_HypothesisTestingAndExponents/B3_FMVWStrictness/DirectEquality/DirectEquality.lean#L71) |
| 3 | Classical lists and binary quantum experiments | [Rates below the optimum](../A_NoncommutativeComparison/A0_FiniteRowSupport/RowLimit/RowLimit.lean#L36) · [Divergence identification](../A_NoncommutativeComparison/A3_BinaryExactConversionRates/QuantumDivergenceIdentification/QuantumDivergenceIdentification/Main.lean#L102) |
| 4 | Conversion rates and finite attainment | [Rate identity](../E_FiniteRowGeneralization/E6_FixedCatalystBridge/FixedCatalystBridge/FcbZRates.lean#L33) · [Critical blocks](../E_FiniteRowGeneralization/E6_FixedCatalystBridge/FixedCatalystBridge/FcbZCritical.lean#L11) · [Arithmetic example](../E_FiniteRowGeneralization/E5_ArithmeticCriticalObstruction/ArithmeticCriticalObstruction/AcoMain.lean#L84) |
| 4 | Reversible conversion and quantum memory | [Fixed catalyst and memory bounds](../E_FiniteRowGeneralization/E6_FixedCatalystBridge/FixedCatalystBridge/FcbMFinal.lean#L12) |

Paper 1 has a [separate Lean repository](https://github.com/Changjian-Zeng/power-majorization-lean4). The [package index](../README.md#package-index) covers Papers 2–4. The manuscripts distinguish formal statements from arguments proved on paper. For example, Paper 4's Appendix A gives an analytic criterion. The general question of a terminating decision procedure remains open.

## Citation and licenses

**Archived Lean 4 releases** · [Paper 1 (PowerMajorization)](https://doi.org/10.5281/zenodo.25693197) · [Papers 2–4 (quantum experiments)](https://doi.org/10.5281/zenodo.25693185)

Cite each manuscript by its title and author. The [software citation](../CITATION.cff) identifies the formalization. The four manuscripts and the series overview are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean code is licensed under [Apache 2.0](../LICENSE).
