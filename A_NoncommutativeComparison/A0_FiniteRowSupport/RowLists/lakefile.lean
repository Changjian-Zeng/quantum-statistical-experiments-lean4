import Lake
open Lake DSL

package RowLists

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

lean_lib BlockDiagMemory where
  roots := #[`BlockDiagMemory.Basic]

lean_lib CatalystCenterPetz where
  roots := #[`CatalystCenterPetz.Basic, `CatalystCenterPetz.CatalystBootstrapLemmas, `CatalystCenterPetz.CatalystCenterReduction, `CatalystCenterPetz.FixedPointCommutant, `CatalystCenterPetz.SpectralLoewnerCalculus, `CatalystCenterPetz.StarAlgebraBlockDecomp]

lean_lib QuantumCommon where
  roots := #[`QuantumCommon.Amplify, `QuantumCommon.AngleBound, `QuantumCommon.AngleClassical, `QuantumCommon.AngleData, `QuantumCommon.Applications, `QuantumCommon.BlockRate, `QuantumCommon.CenterEntry, `QuantumCommon.ChoiceRate, `QuantumCommon.Classical, `QuantumCommon.Control, `QuantumCommon.Core, `QuantumCommon.Decode, `QuantumCommon.Discard, `QuantumCommon.Dominance, `QuantumCommon.EffectTensor, `QuantumCommon.Factor, `QuantumCommon.Fixed, `QuantumCommon.Join, `QuantumCommon.Joint, `QuantumCommon.KrausRange, `QuantumCommon.Laws, `QuantumCommon.Matched, `QuantumCommon.Measurement, `QuantumCommon.Memory, `QuantumCommon.NativeRate, `QuantumCommon.Necessary, `QuantumCommon.Obstructions, `QuantumCommon.Operational, `QuantumCommon.Pairs, `QuantumCommon.Parallel, `QuantumCommon.Policies, `QuantumCommon.Positive, `QuantumCommon.PositiveCenter, `QuantumCommon.RankLift, `QuantumCommon.RateEdges, `QuantumCommon.RateSup, `QuantumCommon.Reuse, `QuantumCommon.RowGeometry, `QuantumCommon.Section, `QuantumCommon.Select, `QuantumCommon.SignedBase, `QuantumCommon.SignedBound, `QuantumCommon.SignedSpan, `QuantumCommon.SpanAdaptive, `QuantumCommon.SpanOne, `QuantumCommon.SpanPrefix, `QuantumCommon.SupportChannel, `QuantumCommon.SynthesisCore, `QuantumCommon.TensorRange, `QuantumCommon.Threshold, `QuantumCommon.Transport, `QuantumCommon.Unified]

lean_lib QuantumErasure where
  roots := #[`QuantumErasure.Coordinates, `QuantumErasure.Readout, `QuantumErasure.Stochastic]

lean_lib ZeroInterDuality where
  roots := #[`ZeroInterDuality.Basic]

@[default_target]
lean_lib RowLists where
  roots := #[`Audit, `ListRate, `RowKernels, `RowLists]
