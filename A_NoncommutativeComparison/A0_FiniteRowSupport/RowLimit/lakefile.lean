import Lake
open Lake DSL

package RowLimit

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

lean_lib BlockDiagMemory where
  roots := #[`BlockDiagMemory.Basic]

lean_lib CatalystCenterPetz where
  roots := #[`CatalystCenterPetz.Basic, `CatalystCenterPetz.CatalystBootstrapLemmas, `CatalystCenterPetz.CatalystCenterReduction, `CatalystCenterPetz.FixedPointCommutant, `CatalystCenterPetz.SpectralLoewnerCalculus, `CatalystCenterPetz.StarAlgebraBlockDecomp]

lean_lib MixtureScale where
  roots := #[`MixtureScale.Base, `MixtureScale.Comparison, `MixtureScale.Continuity, `MixtureScale.Exponential, `MixtureScale.Flat, `MixtureScale.Observations, `MixtureScale.Range, `MixtureScale.Representation, `MixtureScale.Utility]

lean_lib PositiveCharacters where
  roots := #[`PositiveCharacters, `PositiveCharacters.Base, `PositiveCharacters.Bounds, `PositiveCharacters.Drift, `PositiveCharacters.Factor, `PositiveCharacters.Forms, `PositiveCharacters.Result, `PositiveCharacters.Scalar, `PositiveCharacters.Signs, `PositiveCharacters.Weights]

lean_lib QuantumCommon where
  roots := #[`QuantumCommon.Amplify, `QuantumCommon.AngleBound, `QuantumCommon.AngleClassical, `QuantumCommon.AngleData, `QuantumCommon.Applications, `QuantumCommon.BinarySelect, `QuantumCommon.BlockRate, `QuantumCommon.CalibBoost, `QuantumCommon.CalibBound, `QuantumCommon.CalibFinal, `QuantumCommon.CalibInverse, `QuantumCommon.CalibMix, `QuantumCommon.CalibReports, `QuantumCommon.CalibState, `QuantumCommon.CenterEntry, `QuantumCommon.ChoiceRate, `QuantumCommon.Classical, `QuantumCommon.Control, `QuantumCommon.Core, `QuantumCommon.Decode, `QuantumCommon.Discard, `QuantumCommon.Dominance, `QuantumCommon.EffectTensor, `QuantumCommon.Factor, `QuantumCommon.Fixed, `QuantumCommon.Join, `QuantumCommon.Joint, `QuantumCommon.KrausRange, `QuantumCommon.Laws, `QuantumCommon.Matched, `QuantumCommon.Measurement, `QuantumCommon.Memory, `QuantumCommon.NativeRate, `QuantumCommon.Necessary, `QuantumCommon.Obstructions, `QuantumCommon.Operational, `QuantumCommon.Pairs, `QuantumCommon.Parallel, `QuantumCommon.Policies, `QuantumCommon.Positive, `QuantumCommon.PositiveCenter, `QuantumCommon.RankLift, `QuantumCommon.RateEdges, `QuantumCommon.RateSup, `QuantumCommon.Reuse, `QuantumCommon.RowGeometry, `QuantumCommon.Section, `QuantumCommon.Select, `QuantumCommon.SignedBase, `QuantumCommon.SignedBound, `QuantumCommon.SignedRecognize, `QuantumCommon.SignedSpan, `QuantumCommon.SignedTest, `QuantumCommon.SpanAdaptive, `QuantumCommon.SpanConst, `QuantumCommon.SpanCriterion, `QuantumCommon.SpanLength, `QuantumCommon.SpanMerge, `QuantumCommon.SpanOne, `QuantumCommon.SpanPrefix, `QuantumCommon.Sufficient, `QuantumCommon.SupportChannel, `QuantumCommon.SynthesisCore, `QuantumCommon.TensorRange, `QuantumCommon.Threshold, `QuantumCommon.Transport, `QuantumCommon.Unified]

lean_lib QuantumErasure where
  roots := #[`QuantumErasure.Coordinates, `QuantumErasure.Readout, `QuantumErasure.Stochastic]

lean_lib ZeroInterDuality where
  roots := #[`ZeroInterDuality.Basic]

@[default_target]
lean_lib RowLimit where
  roots := #[`Audit, `DifferentialInterior, `DifferentialLaw, `DifferentialSupport, `ListRate, `ListSpectrum, `MaskHigh, `MaskInterior, `MaskLaw, `MaskLetter, `MaskLow, `MaskPad, `MaskProbe, `MaskStrict, `MaskSupport, `MaximumCone, `MaximumLimit, `MaximumPad, `MaximumRatio, `MaximumScale, `MaximumShift, `MaximumSupport, `RowBlend, `RowBounds, `RowCancellation, `RowChoice, `RowCompare, `RowCuts, `RowDifferential, `RowDistinct, `RowDrift, `RowEntropy, `RowExchange, `RowExtend, `RowFamilies, `RowForms, `RowIdentities, `RowKernels, `RowLayer, `RowLift, `RowLimit, `RowLists, `RowMaps, `RowMask, `RowMasked, `RowMaximum, `RowMeans, `RowMonotone, `RowObservations, `RowOptimal, `RowOptimum, `RowPeak, `RowPowered, `RowProject, `RowRaw, `RowScalars, `RowScale, `RowSpectrum, `RowSystems, `RowTail, `RowTotal, `RowTransform, `RowView, `SpectralClasses, `SpectralCone, `SpectralDomain, `SpectralGauge, `SpectralInverse, `SpectralLetters, `SpectralMaximum, `SpectralOrder, `SpectralOverlap, `SpectralPublic, `SpectralRows, `SpectralStrict, `SpectralSupport, `SpectralTable, `TransformCenter, `TransformCharacter, `TransformClassical, `TransformDerivation, `TransformFactor, `TransformFrame, `TransformGain, `TransformIntegral, `TransformLinear, `TransformMass, `TransformMinor, `TransformParts, `TransformPivot, `TransformRead, `TransformReal, `TransformScale, `TransformWeights]
