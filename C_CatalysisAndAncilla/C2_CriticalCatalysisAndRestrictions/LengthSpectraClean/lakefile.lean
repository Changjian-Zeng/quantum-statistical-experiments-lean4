import Lake
open Lake DSL

package QuantumCommon

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

lean_lib BlockDiagMemory where
  roots := #[`BlockDiagMemory.Basic]

lean_lib ZeroInterDuality where
  roots := #[`ZeroInterDuality.Basic]

lean_lib CatalystCenterPetz where
  roots := #[`CatalystCenterPetz.Basic, `CatalystCenterPetz.CatalystBootstrapLemmas, `CatalystCenterPetz.CatalystCenterReduction, `CatalystCenterPetz.FixedPointCommutant, `CatalystCenterPetz.SpectralLoewnerCalculus, `CatalystCenterPetz.StarAlgebraBlockDecomp]

lean_lib QuantumErasure where
  roots := #[`QuantumErasure.Coordinates, `QuantumErasure.Readout, `QuantumErasure.Stochastic]

lean_lib QuantumCritical where
  roots := #[`QuantumCritical.Basic, `QuantumCritical.CriticalDecoupling.DecouplingMaster, `QuantumCritical.CriticalDecoupling.FiveDimCatalytic, `QuantumCritical.CriticalDecoupling.FourteenDimNoCatalyst, `QuantumCritical.CriticalDecoupling.LaurentBlackwell, `QuantumCritical.CriticalDecoupling.RootFidelityIntertwining, `QuantumCritical.MatrixCalculus]

lean_lib QuantumCat where
  roots := #[`QuantumCat.Basic, `QuantumCat.IntertwiningChoi, `QuantumCat.PureQuantumCatalysis, `QuantumCat.SubmonoidRealization]

@[default_target]
lean_lib QuantumCommon
