import Lake
open Lake DSL

package QuantumCommon

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

lean_lib BlockDiagMemory where
  roots := #[`BlockDiagMemory.Basic]

lean_lib QuantumUnified where
  roots := #[`QuantumUnified.Basic, `QuantumUnified.CircleTranspose.RationalObstruction, `QuantumUnified.CircleTranspose.ToeplitzSchur, `QuantumUnified.MultiCatalysis.BinaryCancellation, `QuantumUnified.MultiCatalysis.TripleActivation]

@[default_target]
lean_lib QuantumCommon
