import Lake
open Lake DSL

package QuantumDichotomyCounterexamples

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

@[default_target]
lean_lib QuantumDichotomyCounterexamples where
  allowNonModules := true
  roots := #[
    `Base, `Blocks, `Bound, `Boundary, `Cases, `Chord, `Common, `Converse, `Counter,
    `Diag, `Diagonal, `Ends, `Entropy, `Exponents, `Gauge, `Gaussian, `GeneralTensor,
    `Gram, `Joint, `Main, `Mix, `Moment, `NatCert, `Obstruction, `PTP, `Petz, `Power,
    `Product, `Rate, `Rates30, `Renyi, `Roots, `Small, `States, `Strict, `TargetPair,
    `Tensor, `TiltLimit, `Tradeoff, `Truncate, `Views, `Zeros
  ]
