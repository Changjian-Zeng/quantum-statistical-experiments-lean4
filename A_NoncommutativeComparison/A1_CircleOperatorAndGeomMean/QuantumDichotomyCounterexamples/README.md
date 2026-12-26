# Counterexamples to Two Conjectures on Quantum State Pair Transformations (Lean 4 Formalization)

This repository provides a complete, self-contained Lean 4 formalization of explicit finite-dimensional counterexamples refuting two published conjectures concerning quantum state pair transformations (quantum dichotomies):

1. **Refutation of Conjecture 22 (Conjecture D) and Corollary 23 of Galke, van Luijk, and Wilming** (*IEEE Transactions on Information Theory*, vol. 70, no. 7, pp. 5057–5076, 2024; `arXiv:2304.12989v6`), showing that equality of sandwiched Rényi divergences across `(1, 2)` (and indeed all orders) for equal-dimensional faithful quantum state pairs does not imply single-copy convertibility—even under general positive trace-preserving (PTP) maps—and exhibiting strict catalytic non-cancellation where an uncorrelated 3-dimensional catalyst enables exact bidirectional PTP conversion.
2. **Refutation of Conjecture 2 (preprint Conjecture 10) of Lipka-Bartosik, Chubb, Renes, Tomamichel, and Korzekwa** (*PRX Quantum* 5, 020335, 2024; `arXiv:2303.05524v3`), showing that for pairs of faithful, individually non-commuting quantum states, the infimum of the Rényi divergence ratios across all regular and limiting orders (`≥ 1` on our 4-to-2 witness) fails to be achievable as an asymptotic CPTP conversion rate: the optimal exact rate has `limsup ≤ 1/265 < 1`, and even under exponentially decaying error `exp(-decay * n)` (`decay = log 65536`) on the first state, the optimal rate satisfies `limsup ≤ 1/128 < 1`.

All proofs rely strictly on exact Gaussian-integer / rational matrix certificates and spectral functional calculus over `ℂ` and `ℝ`, without numerical eigenvalue approximations or external solvers.

---

## Main Formalized Results

### 1. Sandwiched Rényi Sufficiency & Catalytic Non-Cancellation (`Counter.lean`, `Main.lean`)

Let `D = diag(1, 2, 3)` and `B = [[2, 1, -i], [1, 2, 1], [i, 1, 2]]`, normalized as `R = D / 6` and `S = B / 6` (`Base.lean`, `States.lean`). Define the 9-dimensional faithful density matrices:
- `XR = R ⊗ Rᵀ`, `XS = S ⊗ Sᵀ`
- `YR = Rᵀ ⊗ Rᵀ`, `YS = Sᵀ ⊗ Sᵀ`

| Declaration | File | Statement Summary |
|---|---|---|
| `QCert.Sufficiency22` | `Counter.lean` | Restricted sufficiency implication of `arXiv:2304.12989v6` Conjecture 22 / Eq. (42) for 9-dimensional faithful state pairs with equal sandwiched Rényi divergences on `α ∈ (1, 2)`. |
| `QCert.equality22` | `Counter.lean` | Exact equality `renyi XR XS α = renyi YR YS α` and positivity of sandwiched traces for all `α : ℝ`. |
| `QCert.no_positive_map` | `Gram.lean` | Exact obstruction `¬ ∃ T, PTP T ∧ T XR = YR ∧ T XS = YS`, certified via a Gaussian-integer Gram decomposition (`NatCert.lean`) and operator-pencil positivity (`PTP.lean`). |
| `QCert.refute22` | `Counter.lean` | **Refutation of Conjecture 22**: `¬ Sufficiency22`. |
| `QCert.catalyst_no_cancel` | `Counter.lean` | **Catalytic Non-Cancellation (Refutation of Corollary 23)**: `(XR ⊗ₖ R, XS ⊗ₖ S)` and `(YR ⊗ₖ R, YS ⊗ₖ S)` are mutually convertible by an explicit PTP involution returning `(R, S)` exactly and uncorrelated (`Gauge.lean`), whereas `¬ Converts XR XS YR YS`. |
| `QCert.galke_witness` | `Main.lean` | Top-level bundled theorem combining faithfulness, sandwiched Rényi equality on `(1, 2)`, single-copy PTP impossibility, and exact catalytic bidirectional PTP convertibility. |

### 2. Asymptotic Quantum Dichotomy Rate Gap (`Zeros.lean`, `Rates30.lean`, `Main.lean`)

With `h = 1/256`, `b = h^2`, `r = 1 - b`, `a = (1 + h)/2`, `d = (1 - h)/2`, and 2×2 orthogonal-tilt blocks `F(x, y, p) = W(p) diag(x, y) W(p)†` (`Diagonal.lean`, `TargetPair.lean`):
- **4D Input Pair**: `leftR = (1 - h) F(a, d, 1/2) ⊕ h diag(b, r)`, `leftS = (1 - h) diag(a, d) ⊕ h diag(r, b)` (`leftR * leftS ≠ leftS * leftR`).
- **2D Output Pair**: `rightR = F(r, b, h)`, `rightS = diag(r, b)` (`rightR * rightS ≠ rightS * rightR`).

| Declaration | File | Statement Summary |
|---|---|---|
| `QCert.universal34` | `Zeros.lean` | Necessary 4-to-2 zero-error consequence of `PRX Quantum` 5, 020335 Conjecture 2 (`arXiv:2303.05524v3` Conjecture 10 / Eq. 34) for faithful non-commuting pairs. |
| `QCert.zero_gap` | `Zeros.lean` | Proves `limsup (QRate.best (perfect leftR leftS rightR rightS)) atTop ≤ 1/265`, `(1 : ℝ)/265 < 1`, and `1 ≤ sInf (rates34 leftR leftS rightR rightS)`. |
| `QCert.refute34` | `Zeros.lean` | **Refutation of Conjecture 2 / Conjecture 10**: `¬ universal34` (unconditional). |
| `QCert.gap34` | `Rates30.lean` | Strict gap `limsup (QRate.best (perfect leftR leftS rightR rightS)) atTop < ⨅ t, orderRatio t`, covering all regular orders and true punctured limits at `t = 0` and `t = 1`. |
| `QCert.dichotomy_witness` | `Main.lean` | Top-level bundled theorem verifying faithfulness, non-commutativity of both pairs, punctured limits `Tendsto rawRatio (𝓝[≠] 0) ...` and `Tendsto rawRatio (𝓝[≠] 1) ...`, strict pointwise dominance `∀ t, 1 < orderRatio t`, `limsup ≤ 1/265`, and `1 ≤ ⨅ t, orderRatio t`. |
| `QCert.exponential_output` | `Zeros.lean` | **Unconditional Positive Error-Exponent Rate Cap**: for trace-distance tolerance `δ n = exp(-decay * n)` (`decay = log 65536 > 0`) on `leftR^⊗n → rightR^⊗m` with exact preservation of `leftS^⊗n → rightS^⊗m`, `limsup (QRate.best (imperfect ...)) atTop ≤ 1/128`. |
| `QCert.Paper30`, `QCert.gap30` | `Rates30.lean` | Connects the unconditionally verified three-regime optimization lower bound `1 ≤ floor30 μ` (`Tradeoff.lean`, `Rates30.floor_point`) to Eq. (30) / Eqs. (178a, 179a–c, 88a, 186) of `arXiv:2303.05524v3` via the explicit specification interface `Paper30`, yielding `limsup < ⨅ μ ∈ [-decay, decay], r μ`. |
| `QCert.interface_example`, `QCert.positive_error_floor` | `Main.lean` | Exhibits consistency (non-vacuity) of `Paper30` with `floor30` and bundles the `1/128 < 1 ≤ ⨅ μ, floor30 μ` error-exponent separation. |
| `QCert.both_refutations` | `Main.lean` | Combined top-level conjunction: `¬ Sufficiency22 ∧ ¬ universal34`. |

---

## Repository Structure (42 Lean Modules)

- **Dependency-Free Integer Certificate Kernel**: `NatCert.lean` (`namespace QInt`: exact Gaussian-integer arithmetic and 9×9 Gram separation certificate with zero Mathlib imports and zero `Classical.choice`), `Gaussian.lean` (homomorphic lifting to `ℂ`).
- **9D Witness, PTP Obstruction, and Catalytic Involution**: `Base.lean`, `States.lean`, `PTP.lean`, `Gram.lean`, `Gauge.lean`, `Power.lean`, `Renyi.lean`, `Counter.lean`.
- **4D/2D Dichotomy Witness and Spectral Calculus**: `Diagonal.lean`, `Blocks.lean`, `Mix.lean`, `Diag.lean`, `TargetPair.lean` (4D input pair and trace-`65025/65536` common PSD lower bound), `Views.lean` (2D output pair and trace-`≤ 1/8` operator geometric mean).
- **Divergence Dominance Across All Orders and Removable Limits**: `Chord.lean`, `Moment.lean`, `Cases.lean`, `Strict.lean`, `Joint.lean`, `Boundary.lean`, `Roots.lean`, `TiltLimit.lean`, `Entropy.lean`, `Ends.lean`.
- **Tensor-Power Obstructions and Partial-Trace Truncation**: `Common.lean`, `Tensor.lean`, `GeneralTensor.lean`, `Small.lean`, `Truncate.lean`, `Product.lean`, `Converse.lean`, `Exponents.lean`, `Obstruction.lean`, `Zeros.lean`.
- **Three-Regime Error-Exponent Optimization and Literature Interface**: `Petz.lean`, `Bound.lean`, `Rate.lean`, `Tradeoff.lean`, `Rates30.lean`.
- **Top-Level Entry Point**: `Main.lean`.

---

## Building and Verification

### Toolchain and Dependencies

- **Lean 4**: `leanprover/lean4:v4.36.0` (specified in `lean-toolchain`)
- **Mathlib**: commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (pinned in `lakefile.lean` and `lake-manifest.json`)

### Reproducing the Build

With [`elan`](https://github.com/leanprover/elan) installed, run from the repository root:

```bash
# Optional: fetch precompiled Mathlib cache if available
lake exe cache get

# Compile all 42 modules from scratch
lake build
```

On memory-constrained machines, single-threaded compilation can be enforced via:

```bash
LEAN_NUM_THREADS=1 lake build
```

Note that `NatCert.lean` has zero external imports and can also be type-checked standalone with a bare Lean 4 compiler (`lean NatCert.lean`).

### Axiom Footprint and Soundness

- Every module compiles with `set_option autoImplicit false`, zero `sorry` / `admit`, zero custom `axiom` declarations, and zero `unsafe`, `partial`, or `native_decide` primitives.
- Explicit `#print axioms` checks at the end of every `.lean` file confirm that `NatCert.lean` uses only `propext` (or no axioms at all), while analytical and matrix-spectral theorems use only Lean's standard classical axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## References

1. Niklas Galke, Lauritz van Luijk, and Henrik Wilming, *"Sufficiency of Rényi divergences"*, *IEEE Transactions on Information Theory*, vol. 70, no. 7, pp. 5057–5076, July 2024. DOI: [`10.1109/TIT.2024.3376395`](https://doi.org/10.1109/TIT.2024.3376395). Preprint: [`arXiv:2304.12989v6`](https://arxiv.org/abs/2304.12989v6).
2. Patryk Lipka-Bartosik, Christopher T. Chubb, Joseph M. Renes, Marco Tomamichel, and Kamil Korzekwa, *"Quantum dichotomies and coherent thermodynamics beyond first-order asymptotics"*, *PRX Quantum* 5, 020335, 2024. DOI: [`10.1103/PRXQuantum.5.020335`](https://doi.org/10.1103/PRXQuantum.5.020335). Preprint: [`arXiv:2303.05524v3`](https://arxiv.org/abs/2303.05524v3).
