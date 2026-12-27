# Conversion of quantum statistical experiments in Lean 4

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue)](E_FiniteRowGeneralization/E6_FixedCatalystBridge/FixedCatalystBridge/lean-toolchain)
[![Packages](https://img.shields.io/badge/packages-71-325E75)](#package-index)
[![GitHub Actions](https://img.shields.io/badge/workflows-43-325E75)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions)
[![Code license](https://img.shields.io/badge/code-Apache--2.0-lightgrey)](LICENSE)
[![Papers license](https://img.shields.io/badge/papers-CC%20BY%204.0-lightgrey)](https://creativecommons.org/licenses/by/4.0/)

How many copies of one quantum experiment can be converted exactly into copies of another? This Lean 4 formalization studies the optimal asymptotic rate and the finite blocks that attain it.

**The optimal rate is the same for ordinary conversion and two classes of exact catalysis.** The feasible finite blocks can still differ. The rate identity applies to all finite-dimensional experiments with a finite nonempty label set. States may be singular, have different supports, and fail to commute.

**[Papers and proofs](papers/)** · [Series overview (PDF)](papers/Overview.pdf) · [1. Majorization](papers/Paper1.pdf) · [2. Testing](papers/Paper2.pdf) · [3. Unified theory](papers/Paper3.pdf) · [4. Critical blocks](papers/Paper4.pdf)

**Preprint DOIs** · [Paper 1](https://doi.org/10.5281/zenodo.25693226) · [Paper 2](https://doi.org/10.5281/zenodo.25693244) · [Paper 3](https://doi.org/10.5281/zenodo.25693247) · [Paper 4](https://doi.org/10.5281/zenodo.25693245)

**Software DOIs** · [Quantum experiments v1.0.0](https://doi.org/10.5281/zenodo.25693185) · [PowerMajorization v1.0.0](https://doi.org/10.5281/zenodo.25693197)

[Rate formula](#rate-formula) · [Critical blocks](#critical-blocks) · [Examples](#examples) · [Verify a theorem](#verify-a-theorem) · [Package index](#package-index) · [Scope](#verification-scope) · [Citation](#citation-and-license)

## Rate formula

For experiments $X=(X_i)$ and $Y=(Y_i)$, an ordinary block $(n,m)$ is feasible if a single quantum channel sends $X_i^{\otimes n}$ to $Y_i^{\otimes m}$ for every $i$. In a catalytic block the same channel must send $X_i^{\otimes n}\otimes K_i$ to $Y_i^{\otimes m}\otimes K_i$ for every $i$.

$$
R_{\mathrm{prep}}(X,Y) = R_{\mathrm{cat}}(X,Y) = R(X,Y) = R_{\mathrm f}(X,Y)
= \inf_{0 < b < 1}\ \sup_{0 < t < 1}\ \mathrm{arcInf}(X_t,Y_b).
$$

- $R$ is the ordinary asymptotic rate. For $R_{\mathrm{cat}}$, the catalyst states $K_i$ share a common support. For $R_{\mathrm{prep}}$, a channel can prepare $K_i$ from some fixed number of copies of $X_i$.
- $R_{\mathrm f}$ allows a [nearby target chosen before taking the rate](E_FiniteRowGeneralization/E1_NoncommutingTargetRates/InteriorConversion/NeighborhoodRate.lean#L14). The equality holds on the full extended range $[0,+\infty]$.
- Choose any full-rank reference states $\tau,\sigma$ on the two spaces. The [mixtures](E_FiniteRowGeneralization/E1_NoncommutingTargetRates/InteriorConversion/InteriorTarget.lean#L13) have rows $tX_i+(1-t)\tau$ and $bY_i+(1-b)\sigma$. The [arc infimum](E_FiniteRowGeneralization/E1_NoncommutingTargetRates/ArcConversion/ArcRatios.lean#L44) takes the infimum of source-to-target ratios over probes with positive target value.

[**Lean theorem** `FixedCatalystBridge.three_class_rates`](E_FiniteRowGeneralization/E6_FixedCatalystBridge/FixedCatalystBridge/FcbZRates.lean#L33) · [Ordinary rate](E_FiniteRowGeneralization/E1_NoncommutingTargetRates/NoncommutingTargetRates/NxRate.lean#L12) · [Common-support rate](E_FiniteRowGeneralization/E4_CatalyticStructure/CatalyticStructure/CatRates.lean#L229)

## Critical blocks

**If $R>1$**, exact $n$-to-$n$ conversion works for every sufficiently large $n$. A single-copy conversion also works with a source-preparable catalyst. [Strict conversion theorem](E_FiniteRowGeneralization/E1_NoncommutingTargetRates/NoncommutingTargetRates/NxRate.lean#L20)

**If $0<R<\infty$**, consider each of the three block classes separately. The following conditions are equivalent within that class.

1. A feasible block $(n,m)$ with $n>0$ attains $m/n=R$.
2. The additive monoid of feasible blocks is finitely generated.
3. The rate is rational and the maximal output sizes satisfy the [period law](E_FiniteRowGeneralization/E4_CatalyticStructure/CriticalBlockStructure/CbsPeriodBasic.lean#L16). In particular, if $R=p/q$ in lowest terms and $f(n)$ is the largest feasible output, the deficit $pn-qf(n)$ is eventually periodic.

[**Lean theorem** `FixedCatalystBridge.three_class_critical`](E_FiniteRowGeneralization/E6_FixedCatalystBridge/FixedCatalystBridge/FcbZCritical.lean#L11)

If the common-support catalytic rate is attained, [one fixed family of catalysts](E_FiniteRowGeneralization/E4_CatalyticStructure/CriticalBlockStructure/CbsBound.lean#L33) realizes all feasible blocks in that class. Separately, [zero auxiliary cost](E_FiniteRowGeneralization/E4_CatalyticStructure/CriticalBlockStructure/CriticalBlockStructure.lean#L15) is equivalent to ordinary feasibility for each individual block.

## Examples

| Question | Result |
| --- | --- |
| What does $R=1$ decide? | Consider [two rows in dimension eight](E_FiniteRowGeneralization/E5_ArithmeticCriticalObstruction/ArithmeticCriticalObstruction/AcoMain.lean#L84) with [constant rate one](E_FiniteRowGeneralization/E5_ArithmeticCriticalObstruction/ArithmeticCriticalObstruction/AcoMain.lean#L110). For $u>1$, $v>0$ and $\log v/\log u\in[1/3,2/3]$, a positive equal-copy block exists exactly when $\log v/\log u$ is rational. The same test decides eventual equal-copy conversion and single-copy common-support catalysis in this family. |
| Can a high rate guarantee single-copy common-support catalysis? | For [each integer $k\ge 2$](E_FiniteRowGeneralization/E3_CatalyticSeparations/CatalyticSeparations/CatalyticSeparations.lean#L25), two three-row examples have rate $k$ and matching individual target spectra and supports. Only one admits this conversion. |
| What does one ordinary block give us? | If an ordinary block $(a,b)$ is feasible with $a,b>0$, [one explicit catalyst family](E_FiniteRowGeneralization/E6_FixedCatalystBridge/FixedCatalystBridge/FcbLExplicit.lean#L69) works for every $(n,m)$ satisfying $am\le bn$. It can be prepared from $2a-1$ source copies. |

## Verify a theorem

Keep the full checkout because packages use relative paths. With [elan](https://github.com/leanprover/elan) installed, start at the repository root. To check the two main declarations, use the following commands.

```bash
cd E_FiniteRowGeneralization/E6_FixedCatalystBridge/FixedCatalystBridge
lake exe cache get
lake build FixedCatalystBridge
lake env lean --stdin <<'LEAN'
import FixedCatalystBridge
#print axioms FixedCatalystBridge.three_class_rates
#print axioms FixedCatalystBridge.three_class_critical
LEAN
```

The project pins Lean 4.36.0 and [Mathlib `fc4f59e`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The first build also compiles the required project dependencies. On machines with limited memory, set `LEAN_NUM_THREADS=1` or `2`. The [E.6 workflow](.github/workflows/ci_43_E6_fixed_catalyst_and_linear_prep.yml) includes both declarations in its axiom checks.

<details>
<summary>Verification by result, with package paths and commands</summary>

Start each example at the repository root. Entries for Domain E link to the full build and verification steps.

**Refutations of Lipka-Bartosik et al. Conj. 2/10 (`PRX Quantum` 2024) & Galke–van Luijk–Wilming Conj. 22 (`IEEE TIT` 2024)**

[`QuantumDichotomyCounterexamples`](A_NoncommutativeComparison/A1_CircleOperatorAndGeomMean/QuantumDichotomyCounterexamples)

```bash
cd A_NoncommutativeComparison/A1_CircleOperatorAndGeomMean/QuantumDichotomyCounterexamples
lake exe cache get
lake build
```

**PTP sufficiency for equal supports and sandwiched Rényi equality in dimension $d\le 3$**

[`SpectralPairsBridge`](A_NoncommutativeComparison/A1_CircleOperatorAndGeomMean/SpectralPairsBridge)

```bash
cd A_NoncommutativeComparison/A1_CircleOperatorAndGeomMean/SpectralPairsBridge
lake exe cache get
lake build
```

**Simultaneous Double Strictness of FMVW Bounds (`arXiv:2503.13379` Eqs. X.168 & X.169)**

[`QuantumCriticalFMVW`](B_HypothesisTestingAndExponents/B3_FMVWStrictness/QuantumCriticalFMVW)

```bash
cd B_HypothesisTestingAndExponents/B3_FMVWStrictness/QuantumCriticalFMVW
lake exe cache get
lake build
```

**General Semidefinite Equality Criteria for FMVW Direct (X.168) & Strong-Converse (X.169) Bounds**

[`DirectEquality`](B_HypothesisTestingAndExponents/B3_FMVWStrictness/DirectEquality)

```bash
cd B_HypothesisTestingAndExponents/B3_FMVWStrictness/DirectEquality
lake exe cache get
lake build
```

**Multi-State Discrimination Additivity & Common Simulation Sandwich**

[`MixedDecision`](B_HypothesisTestingAndExponents/B2_JointErrorExponents/MixedDecision)

```bash
cd B_HypothesisTestingAndExponents/B2_JointErrorExponents/MixedDecision
lake exe cache get
lake build
```

**Multi-Hypothesis Catalytic Synergy Ladder $(1, 3, 24, \infty)$**

[`SharpFamilies`](C_CatalysisAndAncilla/C3_MultiHypothesisSynergyLadder/SharpFamilies)

```bash
cd C_CatalysisAndAncilla/C3_MultiHypothesisSynergyLadder/SharpFamilies
lake exe cache get
lake build
```

**Universal Catalytic Undecidability Physical Reduction ($h = 6$)**

[`RationalComparison`](C_CatalysisAndAncilla/C4_UniversalCatalysisUndecidability/RationalComparison)

```bash
cd C_CatalysisAndAncilla/C4_UniversalCatalysisUndecidability/RationalComparison
lake exe cache get
lake build
```

**Bounded-Block Reversibility & General Faithful Lie-Adjoint Memory Exponent**

[`JointWindow`](A_NoncommutativeComparison/A4_ReversibilityAndBoundedBlocks/JointWindow)

```bash
cd A_NoncommutativeComparison/A4_ReversibilityAndBoundedBlocks/JointWindow
lake exe cache get
lake build
```

**Two-State Maximal Lie-Orbit Memory Exponent $d(d-1)/2$**

[`OrbitExtremum`](D_QuantumMemoryAndRetention/D3_LieOrbitAndDimensionGrowth/OrbitExtremum)

```bash
cd D_QuantumMemoryAndRetention/D3_LieOrbitAndDimensionGrowth/OrbitExtremum
lake exe cache get
lake build
```

**Critical-Precision $\Theta(n^{1/3})$ Cube-Root Loss & Rank-$\le 2$ Construction**

[`SpinPair`](D_QuantumMemoryAndRetention/D4_FiniteBlockMemoryCost/SpinPair)

```bash
cd D_QuantumMemoryAndRetention/D4_FiniteBlockMemoryCost/SpinPair
lake exe cache get
lake build
```

**Binary conversion rates, barycenter representation and divergence identification (Verhagen 2026)**

[`QuantumDivergenceIdentification`](A_NoncommutativeComparison/A3_BinaryExactConversionRates/QuantumDivergenceIdentification) *(+ [`BinaryRatesClean`](A_NoncommutativeComparison/A3_BinaryExactConversionRates/BinaryRatesClean) & [`DivergenceBarycenter`](A_NoncommutativeComparison/A3_BinaryExactConversionRates/DivergenceBarycenter))*

```bash
cd A_NoncommutativeComparison/A3_BinaryExactConversionRates/QuantumDivergenceIdentification
lake exe cache get
lake build
```

**Explicit Four-Family Optimal Conversion Rate for Arbitrary Finite Classical Experiments**

[`RowLimit`](A_NoncommutativeComparison/A0_FiniteRowSupport/RowLimit)

```bash
cd A_NoncommutativeComparison/A0_FiniteRowSupport/RowLimit
lake exe cache get
lake build
```

**Complete Arbitrary-Support Criterion for Pure-Component Ancillas & Gaussian-Radius Limits**

[`BinaryReturn`](C_CatalysisAndAncilla/C2_CriticalCatalysisAndRestrictions/BinaryReturn)

```bash
cd C_CatalysisAndAncilla/C2_CriticalCatalysisAndRestrictions/BinaryReturn
lake exe cache get
lake build
```

**Finite-row optimal conversion rates and strict-regime catalysis (FFHT quantum generalization)**

[`NoncommutingTargetRates`](E_FiniteRowGeneralization/E1_NoncommutingTargetRates/NoncommutingTargetRates) *(+ 19 `E.1` packages & `BinaryRatesClean`)*

[Build and verification steps for all 20 E.1 packages](.github/workflows/ci_38_E1_noncommuting_target_rates.yml)

**Fixed Singular Anchor Coherent Obstruction, Arbitrary High-Rate $k\ge 2$ Three-Row Separation & 5D Strict Catalytic Gain**

[`AnchorCoherenceObstruction`](E_FiniteRowGeneralization/E3_CatalyticSeparations/AnchorCoherenceObstruction), [`CatalyticSeparations`](E_FiniteRowGeneralization/E3_CatalyticSeparations/CatalyticSeparations), [`FiveLabelGain`](E_FiniteRowGeneralization/E3_CatalyticSeparations/FiveLabelGain)

[Build and verification steps for all three E.3 packages](.github/workflows/ci_40_E3_catalytic_separations.yml)

**Finite-Row Catalytic Rate Equality $R_{\mathrm{cat}}=R$ & Critical Blocks and Conditional Uniform Cover**

[`CatalyticStructure`](E_FiniteRowGeneralization/E4_CatalyticStructure/CatalyticStructure), [`CriticalBlockStructure`](E_FiniteRowGeneralization/E4_CatalyticStructure/CriticalBlockStructure)

[Build and verification steps for both E.4 packages](.github/workflows/ci_41_E4_catalytic_and_critical_blocks.yml)

**Arithmetic obstruction at $R=1$ and unbounded witness sizes in dimension eight**

[`ArithmeticCriticalObstruction`](E_FiniteRowGeneralization/E5_ArithmeticCriticalObstruction/ArithmeticCriticalObstruction)

[Build and verification steps for E.5](.github/workflows/ci_42_E5_arithmetic_critical_obstruction.yml)

**Fixed catalysts, all-length conversion, linear preparation, memory and pure-state examples**

[`FixedCatalystBridge`](E_FiniteRowGeneralization/E6_FixedCatalystBridge/FixedCatalystBridge), [`LinearPreparation`](E_FiniteRowGeneralization/E6_FixedCatalystBridge/LinearPreparation) *(+ internal bridge [`JointWindowBridge`](E_FiniteRowGeneralization/E6_FixedCatalystBridge/JointWindowBridge))*

[Build and verification steps for E.6 packages](.github/workflows/ci_43_E6_fixed_catalyst_and_linear_prep.yml)

**Exact Characterization & Convexity of Multiple-Copy Majorization Sets $M_d(y)$**

[`power-majorization-lean4`](https://github.com/Changjian-Zeng/power-majorization-lean4) *(companion repo)*

```bash
git clone https://github.com/Changjian-Zeng/power-majorization-lean4
cd power-majorization-lean4
lake exe cache get
lake build
```

</details>

## Package index

The six groups cover finite-row conversion (E), comparison (A), hypothesis testing (B), catalysis (C), memory (D) and foundations (F). E.1 and E.2 show group totals. Expand the list below the table for individual package links.

| Part | Package | Modules | Selected results | CI |
| --- | --- | ---: | --- | :---: |
| `E.1` | [20 rate packages](E_FiniteRowGeneralization/E1_NoncommutingTargetRates) | 840 | Ordinary and free pre-perturbation rates for arbitrary supports, the arc formula and strict-regime exact conversion | [![CI E.1 · NoncommutingTargetRates](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_38_E1_noncommuting_target_rates.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_38_E1_noncommuting_target_rates.yml) |
| `E.2` | [3 anchor packages](E_FiniteRowGeneralization/E2_AnchorInterface) | 66 | Support separation at a singular anchor, outer-comparison equivalence and a three-row threshold counterexample | [![CI E.2 · AnchorInterface](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_39_E2_anchor_interface.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_39_E2_anchor_interface.yml) |
| `E.3` | [`AnchorCoherenceObstruction`](E_FiniteRowGeneralization/E3_CatalyticSeparations/AnchorCoherenceObstruction), [`CatalyticSeparations`](E_FiniteRowGeneralization/E3_CatalyticSeparations/CatalyticSeparations), [`FiveLabelGain`](E_FiniteRowGeneralization/E3_CatalyticSeparations/FiveLabelGain) | 51 | Fixed singular anchor whitened necessity & $\delta<1/32$ coherent obstruction, arbitrary integer high-rate $k\ge 2$ three-row single-copy catalysis separation, and 5D faithful diagonal strict catalytic gain | [![CI E.3 · CatalyticSeparations](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_40_E3_catalytic_separations.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_40_E3_catalytic_separations.yml) |
| `E.4` | [`CatalyticStructure`](E_FiniteRowGeneralization/E4_CatalyticStructure/CatalyticStructure), [`CriticalBlockStructure`](E_FiniteRowGeneralization/E4_CatalyticStructure/CriticalBlockStructure) | 31 | Common-support catalytic rate, kernel order and critical attainment. The uniform catalyst follows from catalytic attainment. The zero-cost theorem concerns individual blocks. | [![CI E.4 · CatalyticStructure & CriticalBlockStructure](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_41_E4_catalytic_and_critical_blocks.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_41_E4_catalytic_and_critical_blocks.yml) |
| `E.5` | [`ArithmeticCriticalObstruction`](E_FiniteRowGeneralization/E5_ArithmeticCriticalObstruction/ArithmeticCriticalObstruction) | 87 | An arithmetic criterion at $R=1$, unbounded witness sizes and limits on specified classes of decision tests | [![CI E.5 · ArithmeticCriticalObstruction](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_42_E5_arithmetic_critical_obstruction.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_42_E5_arithmetic_critical_obstruction.yml) |
| `E.6` | [`FixedCatalystBridge`](E_FiniteRowGeneralization/E6_FixedCatalystBridge/FixedCatalystBridge), [`LinearPreparation`](E_FiniteRowGeneralization/E6_FixedCatalystBridge/LinearPreparation) *([`JointWindowBridge`](E_FiniteRowGeneralization/E6_FixedCatalystBridge/JointWindowBridge) bridge)* | 397 | The three block classes, fixed catalysts for all lengths, linear preparation, reversibility and memory, and pure-state phase separation | [![CI E.6 · FixedCatalystBridge & LinearPreparation](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_43_E6_fixed_catalyst_and_linear_prep.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_43_E6_fixed_catalyst_and_linear_prep.yml) |

<details>
<summary>Individual E.1 and E.2 package links and module counts</summary>

| Part | Package | Modules |
| --- | --- | ---: |
| E.1 | [`ArcComparison`](E_FiniteRowGeneralization/E1_NoncommutingTargetRates/ArcComparison) | 21 |
| E.1 | [`ArcConversion`](E_FiniteRowGeneralization/E1_NoncommutingTargetRates/ArcConversion) | 42 |
| E.1 | [`CentralTargetRates`](E_FiniteRowGeneralization/E1_NoncommutingTargetRates/CentralTargetRates) | 76 |
| E.1 | [`ChebyshevSelector`](E_FiniteRowGeneralization/E1_NoncommutingTargetRates/ChebyshevSelector) | 40 |
| E.1 | [`DirectionalCalibration`](E_FiniteRowGeneralization/E1_NoncommutingTargetRates/DirectionalCalibration) | 23 |
| E.1 | [`InteriorArcs`](E_FiniteRowGeneralization/E1_NoncommutingTargetRates/InteriorArcs) | 8 |
| E.1 | [`InteriorConversion`](E_FiniteRowGeneralization/E1_NoncommutingTargetRates/InteriorConversion) | 20 |
| E.1 | [`JointFamilies`](E_FiniteRowGeneralization/E1_NoncommutingTargetRates/JointFamilies) | 21 |
| E.1 | [`LayerRepair`](E_FiniteRowGeneralization/E1_NoncommutingTargetRates/LayerRepair) | 28 |
| E.1 | [`LocalPolynomialInterpolation`](E_FiniteRowGeneralization/E1_NoncommutingTargetRates/LocalPolynomialInterpolation) | 76 |
| E.1 | [`NoncommutingTargetRates`](E_FiniteRowGeneralization/E1_NoncommutingTargetRates/NoncommutingTargetRates) | 277 |
| E.1 | [`NonorthogonalBalancing`](E_FiniteRowGeneralization/E1_NoncommutingTargetRates/NonorthogonalBalancing) | 49 |
| E.1 | [`OrbitConversion`](E_FiniteRowGeneralization/E1_NoncommutingTargetRates/OrbitConversion) | 19 |
| E.1 | [`OrderedExtension`](E_FiniteRowGeneralization/E1_NoncommutingTargetRates/OrderedExtension) | 36 |
| E.1 | [`RowLists`](E_FiniteRowGeneralization/E1_NoncommutingTargetRates/RowLists) | 3 |
| E.1 | [`StableComparison`](E_FiniteRowGeneralization/E1_NoncommutingTargetRates/StableComparison) | 34 |
| E.1 | [`StateMixtures`](E_FiniteRowGeneralization/E1_NoncommutingTargetRates/StateMixtures) | 11 |
| E.1 | [`SupportCompletion`](E_FiniteRowGeneralization/E1_NoncommutingTargetRates/SupportCompletion) | 27 |
| E.1 | [`SupportReturn`](E_FiniteRowGeneralization/E1_NoncommutingTargetRates/SupportReturn) | 13 |
| E.1 | [`SymmetricCondition`](E_FiniteRowGeneralization/E1_NoncommutingTargetRates/SymmetricCondition) | 16 |
| E.2 | [`AnchorInterface`](E_FiniteRowGeneralization/E2_AnchorInterface/AnchorInterface) | 4 |
| E.2 | [`OuterComparison`](E_FiniteRowGeneralization/E2_AnchorInterface/OuterComparison) | 49 |
| E.2 | [`RowSupport`](E_FiniteRowGeneralization/E2_AnchorInterface/RowSupport) | 13 |

</details>

<details>
<summary>A · Noncommutative comparison and reversibility</summary>

| Part | Package | Modules | Selected results | CI |
| --- | --- | ---: | --- | :---: |
| `A.0` | [`SupportCriterion`](A_NoncommutativeComparison/A0_FiniteRowSupport/SupportCriterion) | 81 | Finite-row positive conversion rate criterion and non-orthogonal support intersection | [![CI A.0 · SupportCriterion](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_03_A0_support_criterion.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_03_A0_support_criterion.yml) |
| `A.0` | [`RowLists`](A_NoncommutativeComparison/A0_FiniteRowSupport/RowLists) | 67 | Decomposition of arbitrary finite normalized quantum row families into maximal non-orthogonal label lists | [![CI A.0 · RowLists](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_04_A0_row_lists.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_04_A0_row_lists.yml) |
| `A.0` | [`RowLimit`](A_NoncommutativeComparison/A0_FiniteRowSupport/RowLimit) | 191 | Complete explicit four-family optimal conversion rate (upper-set masks, reverse higher-order, peaks, weighted relative entropy) for arbitrary finite classical and diagonal experiments | [![CI A.0 · RowLimit](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_35_A0_row_limit.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_35_A0_row_limit.yml) |
| `A.1` | [`QuantumDichotomyCounterexamples`](A_NoncommutativeComparison/A1_CircleOperatorAndGeomMean/QuantumDichotomyCounterexamples) | 42 | Explicit refutations of Galke–van Luijk–Wilming Conjecture 22 (9D) and Lipka-Bartosik et al. Conjecture 2/10 (4D-to-2D) | [![CI A.1 · DichotomyCounterexamples](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_05_A1_dichotomy_counterexamples.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_05_A1_dichotomy_counterexamples.yml) |
| `A.1` | [`QuantumUnified`](A_NoncommutativeComparison/A1_CircleOperatorAndGeomMean/QuantumUnified) | 13 | Directed circle Schur-complement monotone, 3D transpose obstruction, coherence interior jump, and h=2 vs h=3 catalysis transition | [![CI A.1 · QuantumUnified](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_06_A1_quantum_unified.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_06_A1_quantum_unified.yml) |
| `A.1` | [`PositiveMaps`](A_NoncommutativeComparison/A1_CircleOperatorAndGeomMean/PositiveMaps) | 15 | Unified PTP vs CPTP exact and asymptotic characterization and bidirectional transpose separation | [![CI A.1 · PositiveMaps](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_07_A1_positive_maps.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_07_A1_positive_maps.yml) |
| `A.1` | [`SpectralPairsBridge`](A_NoncommutativeComparison/A1_CircleOperatorAndGeomMean/SpectralPairsBridge) | 70 | For equal supports in dimension $d\le 3$, equality of sandwiched Rényi divergences on an open interval implies bidirectional PTP conversion | [![CI A.1 · SpectralPairsBridge](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_08_A1_spectral_pairs_bridge.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_08_A1_spectral_pairs_bridge.yml) |
| `A.2` | [`PureBoundaryPower`](A_NoncommutativeComparison/A2_CompleteMonotonesAndSupport/PureBoundaryPower) | 6 | Boundary power kernel monotonicity and sandwich bounds for singular-support comparisons | [![CI A.2 · PureBoundaryPower](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_09_A2_pure_boundary_power.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_09_A2_pure_boundary_power.yml) |
| `A.2` | [`SchurWeylBlock`](A_NoncommutativeComparison/A2_CompleteMonotonesAndSupport/SchurWeylBlock) | 7 | GL(2) Schur–Weyl Sym² ⊕ Λ² block decomposition and positive-definite duality | [![CI A.2 · SchurWeylBlock](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_10_A2_schur_weyl_block.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_10_A2_schur_weyl_block.yml) |
| `A.3` | [`QuantumErasure`](A_NoncommutativeComparison/A3_BinaryExactConversionRates/QuantumErasure) | 22 | Exact erasure readout rates and fidelity-based conversion obstructions | [![CI A.3 · QuantumErasure](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_11_A3_quantum_erasure.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_11_A3_quantum_erasure.yml) |
| `A.2 / A.3` | [`BinaryRatesClean`](A_NoncommutativeComparison/A3_BinaryExactConversionRates/BinaryRatesClean) | 2781 | Unified general binary exact conversion rates, chart/table criteria, all-divergence formulas, and single-copy pre-perturbation weak comparison across all support regimes | [![CI A.2/A.3 · BinaryRates & DivergenceId](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_36_A2_A3_binary_rates_clean.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_36_A2_A3_binary_rates_clean.yml) |
| `A.3` | [`DivergenceBarycenter`](A_NoncommutativeComparison/A3_BinaryExactConversionRates/DivergenceBarycenter) | 12 | Abstract compact-cone regular Borel probability barycenter representation and third-derivative variance-vanishing criterion for direct-sum additive monotones | [![CI A.2/A.3 · BinaryRates & DivergenceId](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_36_A2_A3_binary_rates_clean.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_36_A2_A3_binary_rates_clean.yml) |
| `A.3` | [`QuantumDivergenceIdentification`](A_NoncommutativeComparison/A3_BinaryExactConversionRates/QuantumDivergenceIdentification) | 48 | Seven-domain classification and realization, five-domain physical barycenter representation and identification of direct-sum additive monotone quantum divergences (`complete_identification`) | [![CI A.2/A.3 · BinaryRates & DivergenceId](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_36_A2_A3_binary_rates_clean.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_36_A2_A3_binary_rates_clean.yml) |
| `A.4` | [`QuantumReversibility`](A_NoncommutativeComparison/A4_ReversibilityAndBoundedBlocks/QuantumReversibility) | 8 | Block interconversion rate lock and global monotone round-trip rigidity | [![CI A.4 · QuantumReversibility](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_12_A4_quantum_reversibility.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_12_A4_quantum_reversibility.yml) |
| `A.4 / D.3` | [`JointWindow`](A_NoncommutativeComparison/A4_ReversibilityAndBoundedBlocks/JointWindow) | 312 | Joint-path identification, coprime rational rates with rank bounds, asymptotic reversibility ⇔ bounded integer-block interconversion, and general faithful Lie-adjoint memory exponent bounds | [![CI A.4/D.3 · JointWindow](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_13_A4_D3_joint_window.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_13_A4_D3_joint_window.yml) |

</details>

<details>
<summary>B · Hypothesis testing and error exponents</summary>

| Part | Package | Modules | Selected results | CI |
| --- | --- | ---: | --- | :---: |
| `B.1` | [`ZeroInterDuality`](B_HypothesisTestingAndExponents/B1_SpectralOverlapAndDiscrimination/ZeroInterDuality) | 8 | Finite-block spectral overlap sandwiches and Legendre–Fenchel zero-intersection duality | [![CI B.1 · ZeroInterDuality](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_14_B1_zero_inter_duality.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_14_B1_zero_inter_duality.yml) |
| `B.1` | [`SpectralTests`](B_HypothesisTestingAndExponents/B1_SpectralOverlapAndDiscrimination/SpectralTests) | 52 | Composite quantum hypothesis testing spectral-overlap criteria | [![CI B.1 · SpectralTests](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_15_B1_spectral_tests.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_15_B1_spectral_tests.yml) |
| `B.1` | [`TestingPathsShilov`](B_HypothesisTestingAndExponents/B1_SpectralOverlapAndDiscrimination/TestingPathsShilov) | 192 | Unconditional Šilov-boundary framework and single-copy geometric direct exponent formula | [![CI B.1 · TestingPathsShilov](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_16_B1_testing_paths_shilov.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_16_B1_testing_paths_shilov.yml) |
| `B.1` | [`UniformTesting`](B_HypothesisTestingAndExponents/B1_SpectralOverlapAndDiscrimination/UniformTesting) | 289 | Continuous rate readout, physical rate minimum, and faithful-precision testing bounds | [![CI B.1 · UniformTesting](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_17_B1_uniform_testing.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_17_B1_uniform_testing.yml) |
| `B.2` | [`ExpErrorSpectralKernel`](B_HypothesisTestingAndExponents/B2_JointErrorExponents/ExpErrorSpectralKernel) | 7 | Dual CPTP post-processing and unified full-rank error-exponent spectral kernel | [![CI B.2 · ExpErrorSpectralKernel](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_18_B2_exp_error_spectral_kernel.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_18_B2_exp_error_spectral_kernel.yml) |
| `B.1 / B.2` | [`MixedDecision`](B_HypothesisTestingAndExponents/B2_JointErrorExponents/MixedDecision) | 126 | Asymptotic additivity of multi-state discrimination with mixed commuting/non-commuting edges and common-simulation error sandwiching | [![CI B.1/B.2 · MixedDecision](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_19_B2_mixed_decision.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_19_B2_mixed_decision.yml) |
| `B.3` | [`QuantumCriticalFMVW`](B_HypothesisTestingAndExponents/B3_FMVWStrictness/QuantumCriticalFMVW) | 12 | Simultaneous strictness refutation of both FMVW (arXiv:2503.13379) direct (X.168) and strong-converse (X.169) bounds plus critical catalytic decoupling | [![CI B.3 · QuantumCriticalFMVW](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_20_B3_quantum_critical_fmvw.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_20_B3_quantum_critical_fmvw.yml) |
| `B.3` | [`DirectEquality`](B_HypothesisTestingAndExponents/B3_FMVWStrictness/DirectEquality) | 469 | General semidefinite (arbitrary rank, support, and non-commutativity) necessary and sufficient equality criteria for FMVW direct (X.168) and strong-converse (X.169) bounds, subsuming the full-rank specialization | [![CI B.3 · DirectEquality](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_21_B3_direct_equality.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_21_B3_direct_equality.yml) |

</details>

<details>
<summary>C · Catalysts and auxiliary systems</summary>

| Part | Package | Modules | Selected results | CI |
| --- | --- | ---: | --- | :---: |
| `C.1` | [`CatalystCenterPetz`](C_CatalysisAndAncilla/C1_FixedCatalystCenterDecomp/CatalystCenterPetz) | 10 | Heisenberg fixed-point commutant, minimal central decomposition, and fixed-catalyst Petz rate formula | [![CI C.1 · CatalystCenterPetz](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_22_C1_catalyst_center_petz.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_22_C1_catalyst_center_petz.yml) |
| `C.2` | [`LengthSpectraClean`](C_CatalysisAndAncilla/C2_CriticalCatalysisAndRestrictions/LengthSpectraClean) | 99 | Pure quantum catalytic activation for non-commuting qubits and submonoid length-spectrum realization | [![CI C.2 · LengthSpectraClean](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_23_C2_length_spectra.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_23_C2_length_spectra.yml) |
| `C.2` | [`DirectionalReturn`](C_CatalysisAndAncilla/C2_CriticalCatalysisAndRestrictions/DirectionalReturn) | 303 | All-k ≥ 1 fixed-vs-varying ancilla separation (n−k vs n−1 delivery), reverse rate < 1, minimal dimension 2, and √n spectral-shift lower bounds | [![CI C.2 · DirectionalReturn](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_24_C2_directional_return.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_24_C2_directional_return.yml) |
| `C.2` | [`BinaryReturn`](C_CatalysisAndAncilla/C2_CriticalCatalysisAndRestrictions/BinaryReturn) | 476 | Complete arbitrary-support bidirectional criterion for pure-component non-orthogonal ancillas (nested real-slope test and incomparable power-angle test) plus all-$1 \le d < k$ Gaussian-radius limits | [![CI C.2 · BinaryReturn](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_37_C2_binary_return.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_37_C2_binary_return.yml) |
| `C.3` | [`MultiHypCatalysis`](C_CatalysisAndAncilla/C3_MultiHypothesisSynergyLadder/MultiHypCatalysis) | 6 | Spanning word algebra, exact upper bounds for h = 2, 3, 4, and h ≥ 5 winding construction | [![CI C.3 · MultiHypCatalysis](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_25_C3_multi_hyp_catalysis.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_25_C3_multi_hyp_catalysis.yml) |
| `C.3` | [`SharpFamilies`](C_CatalysisAndAncilla/C3_MultiHypothesisSynergyLadder/SharpFamilies) | 41 | Exact physical realization of the multi-hypothesis catalytic synergy ladder (1, 3, 24, ∞) | [![CI C.3 · SharpFamilies](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_26_C3_sharp_families.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_26_C3_sharp_families.yml) |
| `C.4` | [`RationalComparison`](C_CatalysisAndAncilla/C4_UniversalCatalysisUndecidability/RationalComparison) | 85 | Six-hypothesis physical task reduction and effective rational encoding for universal catalytic undecidability (external group-theoretic Mihailova input listed separately) | [![CI C.4 · RationalComparison](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_27_C4_rational_comparison.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_27_C4_rational_comparison.yml) |

</details>

<details>
<summary>D · Quantum memory and information retention</summary>

| Part | Package | Modules | Selected results | CI |
| --- | --- | ---: | --- | :---: |
| `D.1` | [`BlockDiagMemory`](D_QuantumMemoryAndRetention/D1_MinimalSufficientAlgebra/BlockDiagMemory) | 9 | Coherent quantum memory vs block-diagonal classical-quantum memory separation | [![CI D.1 · BlockDiagMemory](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_28_D1_block_diag_memory.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_28_D1_block_diag_memory.yml) |
| `D.1` | [`QuantumMemoryThresholds`](D_QuantumMemoryAndRetention/D1_MinimalSufficientAlgebra/QuantumMemoryThresholds) | 228 | Minimal sufficient algebra lossless memory dimension formula and exact n+1 dimension for non-commuting full-rank qubits | [![CI D.1 · QuantumMemoryThresholds](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_29_D1_quantum_memory_thresholds.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_29_D1_quantum_memory_thresholds.yml) |
| `D.2` | [`PulseBoundary`](D_QuantumMemoryAndRetention/D2_PathEqualityAndRecovery/PulseBoundary) | 949 | Unconditional single-pulse equality characterization: physical equality holds iff unassisted bidirectional integer-block reversibility holds | [![CI D.2 · PulseBoundary](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_30_D2_pulse_boundary.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_30_D2_pulse_boundary.yml) |
| `D.3` | [`OrbitExtremum`](D_QuantumMemoryAndRetention/D3_LieOrbitAndDimensionGrowth/OrbitExtremum) | 313 | Two fixed faithful states achieve the maximal Lie-orbit memory exponent d(d−1)/2 for every dimension d ≥ 1 | [![CI D.3 · OrbitExtremum](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_31_D3_orbit_extremum.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_31_D3_orbit_extremum.yml) |
| `D.4` | [`LinearReadout`](D_QuantumMemoryAndRetention/D4_FiniteBlockMemoryCost/LinearReadout) | 704 | Quantitative separation between post-selected classical tasks and exact quantum state delivery under bounded memory | [![CI D.4 · LinearReadout](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_32_D4_linear_readout.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_32_D4_linear_readout.yml) |
| `D.4` | [`OrbitFlags`](D_QuantumMemoryAndRetention/D4_FiniteBlockMemoryCost/OrbitFlags) | 610 | Explicit 4D private-flag binary experiment proving c·n ≤ K ≤ n memory dimension when dropping 1 copy (even under arbitrary varying non-orthogonal quantum catalysis) and lossless dimension n+1 | [![CI D.4 · OrbitFlags](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_33_D4_orbit_flags.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_33_D4_orbit_flags.yml) |
| `D.4` | [`SpinPair`](D_QuantumMemoryAndRetention/D4_FiniteBlockMemoryCost/SpinPair) | 902 | Critical-precision Θ(n^(1/3)) cube-root loss for every fixed k ≥ 2 with explicit rank-≤ 2 Kraus construction, plus matching Θ(1 + n/d³) bounds for d ≥ n^(1/5) | [![CI D.4 · SpinPair](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_34_D4_spin_pair.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_34_D4_spin_pair.yml) |

</details>

<details>
<summary>F · Foundations</summary>

| Part | Package | Modules | Selected results | CI |
| --- | --- | ---: | --- | :---: |
| `F` | [`QuantumCommonRates`](F_Foundations/QuantumCommonRates) | 58 | Core CPTP conversion, joint Gram matrices, Kraus-rank memory equivalence, finite-block and asymptotic rate interfaces | [![CI F · QuantumCommonRates](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_01_F_quantum_common_rates.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_01_F_quantum_common_rates.yml) |
| `F` | [`OrderRates`](F_Foundations/OrderRates) | 139 | Unified cross-module rate interfaces, word-rate alignment, and bidirectional PTP vs CPTP separation | [![CI F · OrderRates](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_02_F_order_rates.yml/badge.svg)](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions/workflows/ci_02_F_order_rates.yml) |

</details>

## Verification scope

The repository contains 71 packages, including the internal `JointWindowBridge` compatibility package, and 11,234 Lean modules. The 43 workflows use path filters. Each linked badge reports the status of its own workflow. The [Actions history](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/actions) shows which checks ran for each revision.

- The Domain E workflows scan for forbidden primitives and check selected declarations against the permitted axioms `propext`, `Classical.choice` and `Quot.sound`. The final checks cover 18 declarations in E.1, 8 in E.2, 11 in E.3, 15 in E.4, 14 in E.5 and 25 in E.6.
- The critical-block equivalences describe the structure of feasible blocks. They do not supply a general terminating algorithm. The [dimension obstruction](E_FiniteRowGeneralization/E5_ArithmeticCriticalObstruction/ArithmeticCriticalObstruction/AcoConsequences.lean#L67) rules out a uniform cutoff based solely on row count and system dimensions.
- In C.4, [`RationalComparison`](C_CatalysisAndAncilla/C4_UniversalCatalysisUndecidability/RationalComparison) formalizes the physical reduction and rational encoding. The undecidability conclusion uses the external Mihailova subgroup-membership theorem.
- In A.0, `RowLimit` gives eventual realization strictly below the optimal rate. In C.2, `BinaryReturn` allows arbitrarily small perturbations of the first row while keeping the second row exact. These statements leave the corresponding unperturbed critical equality cases open.

## Citation and license

The [four manuscripts and series overview](papers/) are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean code is licensed under [Apache 2.0](LICENSE).

[Software citation](CITATION.cff) · [Earlier release of domains F and A–D](https://github.com/Changjian-Zeng/quantum-statistical-experiments-lean4/tree/papers-2-3-release)

The companion repository [`power-majorization-lean4`](https://github.com/Changjian-Zeng/power-majorization-lean4) covers the characterization and convexity of fixed-dimension multiple-copy majorization sets.
