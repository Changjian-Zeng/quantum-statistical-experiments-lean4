import Lake
open Lake DSL

package QuantumCommon

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

lean_lib ZeroInterDuality where
  roots := #[`ZeroInterDuality.Basic, `ZeroInterDuality.SpectralCalculus, `ZeroInterDuality.SymmetricCompression]

@[default_target]
lean_lib QuantumSpectral

@[default_target]
lean_lib UniformExamples where
  roots := #[`examples.UseUniform]
