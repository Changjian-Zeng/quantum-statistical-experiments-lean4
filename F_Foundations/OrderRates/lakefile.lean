import Lake
open Lake DSL

package OrderRates

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

lean_lib BlockDiagMemory where
  roots := #[`BlockDiagMemory.Basic]

lean_lib CatalystCenterPetz where
  roots := #[`CatalystCenterPetz.Basic, `CatalystCenterPetz.CatalystBootstrapLemmas, `CatalystCenterPetz.CatalystCenterReduction, `CatalystCenterPetz.FixedPointCommutant, `CatalystCenterPetz.SpectralLoewnerCalculus, `CatalystCenterPetz.StarAlgebraBlockDecomp]

lean_lib QuantumCommon where
  roots := #[`QuantumCommon.AngleBound, `QuantumCommon.AngleClassical, `QuantumCommon.AngleData, `QuantumCommon.Applications, `QuantumCommon.ApproxMass, `QuantumCommon.BestLimit, `QuantumCommon.BinaryPTP, `QuantumCommon.BlockMass, `QuantumCommon.BlockRate, `QuantumCommon.Choi, `QuantumCommon.ChoiSDP, `QuantumCommon.Classical, `QuantumCommon.CommonCompare, `QuantumCommon.CommonRoot, `QuantumCommon.CommonSupport, `QuantumCommon.CongruencePair, `QuantumCommon.Core, `QuantumCommon.CoveredLimit, `QuantumCommon.Decode, `QuantumCommon.Discard, `QuantumCommon.Dominance, `QuantumCommon.ExponentCut, `QuantumCommon.Factor, `QuantumCommon.FiniteGap, `QuantumCommon.Fixed, `QuantumCommon.FixedMass, `QuantumCommon.Join, `QuantumCommon.Joint, `QuantumCommon.KeptWord, `QuantumCommon.KrausBridge, `QuantumCommon.KronMass, `QuantumCommon.Laws, `QuantumCommon.MassLaw, `QuantumCommon.Matched, `QuantumCommon.Measurement, `QuantumCommon.Memory, `QuantumCommon.Operational, `QuantumCommon.OutputLaw, `QuantumCommon.OverlapLimit, `QuantumCommon.OverlapSharp, `QuantumCommon.Pairs, `QuantumCommon.Parallel, `QuantumCommon.ParallelData, `QuantumCommon.ParallelDiagonal, `QuantumCommon.ParallelLower, `QuantumCommon.ParallelTensor, `QuantumCommon.ParallelUpper, `QuantumCommon.PerfectBridge, `QuantumCommon.Policies, `QuantumCommon.PositiveOrder, `QuantumCommon.PressureMin, `QuantumCommon.PressureStrict, `QuantumCommon.ProductOverlap, `QuantumCommon.RankLift, `QuantumCommon.RateEdges, `QuantumCommon.RateSup, `QuantumCommon.RateWitness, `QuantumCommon.RepeatSlope, `QuantumCommon.Reuse, `QuantumCommon.RootFactor, `QuantumCommon.RootLimit, `QuantumCommon.RootOrder, `QuantumCommon.RootPowers, `QuantumCommon.RootRate, `QuantumCommon.Section, `QuantumCommon.SharpMass, `QuantumCommon.SharpPair, `QuantumCommon.SharpTarget, `QuantumCommon.TensorCongruence, `QuantumCommon.Threshold, `QuantumCommon.TiltWords, `QuantumCommon.Transport, `QuantumCommon.TransposeTest, `QuantumCommon.UnifiedPos, `QuantumCommon.Weight, `QuantumCommon.WordLower, `QuantumCommon.WordMoment, `QuantumCommon.WordPower]

lean_lib QuantumErasure where
  roots := #[`QuantumErasure.Coordinates, `QuantumErasure.Readout, `QuantumErasure.Stochastic]

lean_lib QuantumUnified where
  roots := #[`QuantumUnified.Basic, `QuantumUnified.CircleTranspose.RationalObstruction, `QuantumUnified.CircleTranspose.ToeplitzSchur, `QuantumUnified.MultiCatalysis.BinaryCancellation, `QuantumUnified.MultiCatalysis.TripleActivation]

lean_lib ZeroInterDuality where
  roots := #[`ZeroInterDuality.Basic]

@[default_target]
lean_lib OrderRates where
  roots := #[`Audit, `Base, `Blocks, `Bound, `Boundary, `Cases, `Chord, `Common, `Converse, `Counter, `Diag, `Diagonal, `Ends, `Entropy, `Exponents, `Gauge, `Gaussian, `GeneralTensor, `Gram, `Joint, `Main, `Mix, `Moment, `NatCert, `Obstruction, `OrderRates, `OrderTransport, `PTP, `Petz, `Power, `Product, `Rate, `Rates30, `Renyi, `Roots, `Small, `States, `Strict, `TargetPair, `Tensor, `TiltLimit, `Tradeoff, `Truncate, `Views, `Zeros]
