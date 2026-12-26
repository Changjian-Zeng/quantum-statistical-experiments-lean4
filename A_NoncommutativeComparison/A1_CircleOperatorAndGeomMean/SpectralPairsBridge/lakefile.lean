import Lake
open Lake DSL

package SpectralPairsBridge

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

lean_lib BlockDiagMemory where
  roots := #[`BlockDiagMemory.Basic]

lean_lib QuantumUnified where
  roots := #[`QuantumUnified.Basic]

lean_lib QuantumCommon where
  roots := #[`QuantumCommon.Core, `QuantumCommon.Positive, `QuantumCommon.PositiveOrder]

@[default_target]
lean_lib SpectralPairsBridge where
  roots := #[`AllCharts, `AllSamples, `AnalyticLift, `ArrowForm, `AtomicMoments, `Audit, `BasisOrder, `BiSequence, `BinaryGerm, `BinaryRoots, `BlockGap, `BlockTest, `ClusterBranch, `ClusterData, `ClusterRoot, `CommutingCurve, `Compression, `CubicGerm, `CubicPath, `CubicRoot, `CurveAnalytic, `DistinctTest, `DoubleCluster, `DoubleRoot, `DoubleSpace, `EdgeLimits, `EndTerms, `EqualRatios, `ExpSequence, `FiniteTest, `FrequencyIndex, `Interval, `JointDiagonal, `LeadingAtoms, `LeadingPower, `LocalProducts, `LocalRecovery, `MatrixArguments, `NoCollision, `OneSide, `PairCluster, `PairMaps, `Pencil, `PermutationTest, `PositiveComparison, `ProductRates, `RankChange, `RankedCubic, `RankedRecovery, `Reconstruction, `RepeatedGerm, `SampleSeparation, `SeriesSeparation, `ShiftedSquare, `SimpleForm, `SingleCurve, `SmallGerm, `StaticAtoms, `StaticOrder, `Stochastic, `TailBounds, `TaylorTerms, `TraceAnalytic, `TrianglePhase, `WeightedRoots]
