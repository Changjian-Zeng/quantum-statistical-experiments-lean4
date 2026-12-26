import Lake
open Lake DSL

package DirectionalReturn

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

lean_lib BlockDiagMemory where
  roots := #[`BlockDiagMemory.Basic]

lean_lib CatalystCenterPetz where
  roots := #[`CatalystCenterPetz.Basic, `CatalystCenterPetz.CatalystBootstrapLemmas, `CatalystCenterPetz.CatalystCenterReduction, `CatalystCenterPetz.FixedPointCommutant, `CatalystCenterPetz.SpectralLoewnerCalculus, `CatalystCenterPetz.StarAlgebraBlockDecomp]

lean_lib CommonReturn where
  roots := #[`CommonReturn, `CommonReturn.Absorb, `CommonReturn.Cyclic, `CommonReturn.Delivery, `CommonReturn.Rates, `CommonReturn.Result, `CommonReturn.Strict, `CommonReturn.Uniform]

lean_lib LatticeReturn where
  roots := #[`LatticeReturn, `LatticeReturn.Core, `LatticeReturn.Delivery, `LatticeReturn.FamilyContact, `LatticeReturn.FamilyLaws, `LatticeReturn.FamilyRatio, `LatticeReturn.FamilyScale, `LatticeReturn.FarBounds, `LatticeReturn.FarLimits, `LatticeReturn.FarMain, `LatticeReturn.FarSelection, `LatticeReturn.Kernel, `LatticeReturn.LocalCentral, `LatticeReturn.LocalDecay, `LatticeReturn.LocalExpansion, `LatticeReturn.LocalLimit, `LatticeReturn.LocalOscillation, `LatticeReturn.LocalScale, `LatticeReturn.Moments, `LatticeReturn.Near, `LatticeReturn.RateGap, `LatticeReturn.RateSlope, `LatticeReturn.Realization, `LatticeReturn.ReturnError, `LatticeReturn.ReturnGrid, `LatticeReturn.ReturnKernel, `LatticeReturn.ReturnPhysical, `LatticeReturn.ReturnWords, `LatticeReturn.TwoLetters, `LatticeReturn.Zones]

lean_lib PowerMajorization where
  roots := #[`PowerMajorization.AtomLaws, `PowerMajorization.Core, `PowerMajorization.OrderBlackwell, `PowerMajorization.OrderInterpolation, `PowerMajorization.OrderSeparation, `PowerMajorization.OrderTests]

lean_lib QuantumCat where
  roots := #[`QuantumCat.Basic, `QuantumCat.IntertwiningChoi, `QuantumCat.PureQuantumCatalysis, `QuantumCat.SubmonoidRealization]

lean_lib QuantumCommon where
  roots := #[`QuantumCommon.Amplify, `QuantumCommon.AngleBound, `QuantumCommon.AngleClassical, `QuantumCommon.AngleData, `QuantumCommon.Applications, `QuantumCommon.BitActivation, `QuantumCommon.BitCeiling, `QuantumCommon.BlockRate, `QuantumCommon.CatBlocks, `QuantumCommon.CatCompress, `QuantumCommon.CenterEntry, `QuantumCommon.ChoiceRate, `QuantumCommon.Classical, `QuantumCommon.Consecutive, `QuantumCommon.Control, `QuantumCommon.Core, `QuantumCommon.CriticalBlocks, `QuantumCommon.CriticalRates, `QuantumCommon.CriticalYield, `QuantumCommon.Decode, `QuantumCommon.Discard, `QuantumCommon.Distinction, `QuantumCommon.Dominance, `QuantumCommon.EffectTensor, `QuantumCommon.Factor, `QuantumCommon.FaithfulYield, `QuantumCommon.FiveCeiling, `QuantumCommon.Fixed, `QuantumCommon.FullDistinction, `QuantumCommon.FullFiber, `QuantumCommon.Join, `QuantumCommon.Joint, `QuantumCommon.KrausRange, `QuantumCommon.Laws, `QuantumCommon.Matched, `QuantumCommon.Measurement, `QuantumCommon.Memory, `QuantumCommon.MinProfile, `QuantumCommon.NativeRate, `QuantumCommon.Necessary, `QuantumCommon.Obstructions, `QuantumCommon.Operational, `QuantumCommon.OverlapYield, `QuantumCommon.Pairs, `QuantumCommon.Parallel, `QuantumCommon.Policies, `QuantumCommon.PolicyBoundary, `QuantumCommon.Positive, `QuantumCommon.PositiveCenter, `QuantumCommon.RankLift, `QuantumCommon.RateEdges, `QuantumCommon.RateSup, `QuantumCommon.Realize, `QuantumCommon.Reuse, `QuantumCommon.RowGeometry, `QuantumCommon.Section, `QuantumCommon.Select, `QuantumCommon.SharpLength, `QuantumCommon.SignedBase, `QuantumCommon.SignedBound, `QuantumCommon.SignedSpan, `QuantumCommon.SpanAdaptive, `QuantumCommon.SpanOne, `QuantumCommon.SpanPrefix, `QuantumCommon.SupportChannel, `QuantumCommon.SynthesisCore, `QuantumCommon.TensorRange, `QuantumCommon.Threshold, `QuantumCommon.Transport, `QuantumCommon.Unified]

lean_lib QuantumCritical where
  roots := #[`QuantumCritical.Basic, `QuantumCritical.CriticalDecoupling.DecouplingMaster, `QuantumCritical.CriticalDecoupling.FiveDimCatalytic, `QuantumCritical.CriticalDecoupling.FourteenDimNoCatalyst, `QuantumCritical.CriticalDecoupling.LaurentBlackwell, `QuantumCritical.CriticalDecoupling.RootFidelityIntertwining, `QuantumCritical.MatrixCalculus]

lean_lib QuantumErasure where
  roots := #[`QuantumErasure.Coordinates, `QuantumErasure.Readout, `QuantumErasure.Stochastic]

lean_lib QuantumFlags where
  roots := #[`QuantumFlags.AtomCounts, `QuantumFlags.BlockLengths, `QuantumFlags.ChannelExclusion, `QuantumFlags.ChannelOps, `QuantumFlags.ClassicalReplacement, `QuantumFlags.ClassicalReturn, `QuantumFlags.ClosedFlow, `QuantumFlags.CommonChannel, `QuantumFlags.CommonSupport, `QuantumFlags.CountCuts, `QuantumFlags.CycleSeparation, `QuantumFlags.CycleStates, `QuantumFlags.DiagonalPerturb, `QuantumFlags.DiscardWords, `QuantumFlags.EffectRows, `QuantumFlags.EffectScalars, `QuantumFlags.FiniteSeparation, `QuantumFlags.FiniteTest, `QuantumFlags.FlagEquivalence, `QuantumFlags.FlagRows, `QuantumFlags.FlatExclusion, `QuantumFlags.FlattenChannel, `QuantumFlags.ForwardBlock, `QuantumFlags.FrameBlocks, `QuantumFlags.GeneralForward, `QuantumFlags.KrausPullback, `QuantumFlags.LabelBlocks, `QuantumFlags.LabelOutput, `QuantumFlags.LogSum, `QuantumFlags.LogWindow, `QuantumFlags.MaskCoupling, `QuantumFlags.MaskCriterion, `QuantumFlags.MaskWords, `QuantumFlags.MeasureBlocks, `QuantumFlags.MeasureChannel, `QuantumFlags.MeasuredSeparation, `QuantumFlags.MixedBlocks, `QuantumFlags.ObservationBridge, `QuantumFlags.OrderedCounts, `QuantumFlags.OverlapRigid, `QuantumFlags.PackedInput, `QuantumFlags.PairData, `QuantumFlags.PairStates, `QuantumFlags.PeakLabels, `QuantumFlags.PhysicalReturn, `QuantumFlags.PrepareChannel, `QuantumFlags.PureExclusion, `QuantumFlags.PureFlags, `QuantumFlags.RateFloor, `QuantumFlags.RayFrames, `QuantumFlags.RayOverlap, `QuantumFlags.SeparationBundle, `QuantumFlags.ShapeChannel, `QuantumFlags.SingleBound, `QuantumFlags.Source, `QuantumFlags.SourceCopies, `QuantumFlags.StableMargin, `QuantumFlags.Subsample, `QuantumFlags.SupportRange, `QuantumFlags.TaggedKraus, `QuantumFlags.TangentPath, `QuantumFlags.Target, `QuantumFlags.TraceRadius, `QuantumFlags.WideGain, `QuantumFlags.WordChannels]

lean_lib SpectralReturn where
  roots := #[`SpectralReturn, `SpectralReturn.Attachment, `SpectralReturn.Bit, `SpectralReturn.BitBasis, `SpectralReturn.Boundary, `SpectralReturn.Channel, `SpectralReturn.Core, `SpectralReturn.Cuts, `SpectralReturn.Diameter, `SpectralReturn.Expansion, `SpectralReturn.Factors, `SpectralReturn.FidelBasis, `SpectralReturn.FidelTails, `SpectralReturn.Fidelity, `SpectralReturn.Grid, `SpectralReturn.GridLaw, `SpectralReturn.HarmSquare, `SpectralReturn.Harmonic, `SpectralReturn.Law, `SpectralReturn.Level, `SpectralReturn.Obstruction, `SpectralReturn.Operational, `SpectralReturn.Products, `SpectralReturn.Result, `SpectralReturn.Width, `SpectralReturn.Window, `SpectralReturn.WindowBound, `SpectralReturn.WindowLimit, `SpectralReturn.WindowSeries]

lean_lib SymmetricReturn where
  roots := #[`SymmetricReturn, `SymmetricReturn.Approximation, `SymmetricReturn.Broad, `SymmetricReturn.BroadIntegral, `SymmetricReturn.BroadProduct, `SymmetricReturn.ChannelRows, `SymmetricReturn.ChannelTests, `SymmetricReturn.Core, `SymmetricReturn.Dimension, `SymmetricReturn.Existence, `SymmetricReturn.Implementation, `SymmetricReturn.PlainCut, `SymmetricReturn.PlainKernel, `SymmetricReturn.Reflection, `SymmetricReturn.Result, `SymmetricReturn.SampleFinite, `SymmetricReturn.Window, `SymmetricReturn.WindowCenter, `SymmetricReturn.WindowZones]

lean_lib ZeroInterDuality where
  roots := #[`ZeroInterDuality.Basic, `ZeroInterDuality.JointExponentFidelityDuality, `ZeroInterDuality.SpectralCalculus, `ZeroInterDuality.SymmetricCompression, `ZeroInterDuality.ZeroInterRateAndCyclicCatalyst]

@[default_target]
lean_lib DirectionalReturn where
  roots := #[`AuxiliaryRadius, `DirectionalReturn, `DirectionalReturn.Audit, `DirectionalReturn.ClassicShape, `DirectionalReturn.Classical, `DirectionalReturn.ClassicalBound, `DirectionalReturn.Direction, `DirectionalReturn.First, `DirectionalReturn.Moment, `DirectionalReturn.Result, `DirectionalReturn.Reverse, `DirectionalReturn.Scalar, `FlagCriteria, `FlagFamilies, `FlagOverlap, `GaussianBarrier, `GaussianCompact, `GaussianCuts, `GaussianDual, `GaussianMargin, `GaussianPhysical, `GaussianRange, `GaussianRatio, `GaussianRoot, `GaussianSampling, `GaussianSeparation, `GaussianSlice, `GaussianSupport, `GaussianTest, `GaussianThreshold, `GaussianTranslation, `GaussianValue, `GaussianWeights, `GaussianWindow, `GaussianWitness, `GaussianWords, `ListRate, `MeasuredRadius, `MeasurementBlocks, `MeasurementFidelity, `MeasurementPoint, `MeasurementScore, `MeasurementTail, `RadiusCosh, `RadiusReturn, `RadiusThreshold, `RadiusTilt, `RadiusValue, `RowKernels, `RowLists]
