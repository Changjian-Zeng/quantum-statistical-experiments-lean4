import Lake
open Lake DSL

package MixedDecision

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

lean_lib ZeroInterDuality where
  roots := #[`ZeroInterDuality.Basic, `ZeroInterDuality.SpectralCalculus, `ZeroInterDuality.SymmetricCompression]

lean_lib BlockDiagMemory where
  roots := #[`BlockDiagMemory.Basic]

lean_lib QuantumErasure where
  roots := #[`QuantumErasure.Readout]

@[default_target]
lean_lib MixedDecision where
  roots := #[`Audit, `BinaryLower, `CombinedControl, `CommonCutoff, `CommonEigenvalue, `CommonFrame, `CommonLevel, `CommutingPowers, `ControlCombination, `CrossAbsorption, `DecisionBounds, `DecisionChannel, `DecisionEquivalence, `DiagonalDecision, `EdgeColumns, `ExponentialPairs, `Folded, `FoldedAbelian, `FoldedAbsorption, `FoldedBoth, `FoldedCommutation, `FoldedDecay, `FoldedDecisions, `FoldedIntersection, `FoldedPowers, `FoldedRelative, `FoldedSimulation, `FrameRemainder, `FrameResidual, `FrameRestriction, `FrameSpan, `FrameSquare, `FrameTrace, `GramBound, `GramConstruction, `GramDecision, `GramEnvelope, `GramFixed, `GramForm, `GramGroup, `GramReadout, `GramTruncation, `GramWeight, `HalfTrace, `HarmonicControl, `HarmonicFloor, `IncidentEdges, `InteriorExponent, `InteriorWindow, `JoinedDeviation, `JoinedFrames, `JointColumns, `JointCross, `JointFrame, `JointPowerBound, `JointRegion, `JointReplacement, `JointSlots, `JointSpan, `KeptColumns, `KeptEdges, `KeptLoss, `LargeSpace, `LeastDistance, `LeastQuantum, `MergedAdditivity, `MergedColumns, `MergedHarmonic, `MergedPairs, `MixedDecision, `MixedPrecision, `MixedSimulation, `MixedTrace, `MomentTable, `PairEstimates, `PairRegion, `PhysicalRisk, `PowerOverlap, `PowerTensor, `PowerTilt, `ProductOverlap, `QuantumBinaryLower, `QuantumCutoff, `RelativeRate, `ResidualColumns, `ResidualCross, `ResidualExistence, `ResidualInvariant, `ResidualSpectrum, `ResidualWeights, `ResidualWriteback, `RetainedLevel, `RetainedPower, `RetainedWeight, `RiskGeometry, `SchattenCycle, `SharedProduct, `SharedProjection, `SharedRange, `SharedThird, `SharedTrace, `SpectralCells, `SpectralColumns, `SpectralCommute, `SpectralLoss, `SpectralMoment, `SpectralOverlap, `SpectralTruncation, `SquaredMoment, `TiltedCells, `TraceDimension, `TraceSeparation, `TripleChart, `TripleCutoff, `TripleOverlap, `UnitSpectral, `VariableWeights, `WeightTransfer, `WordChannel, `WordWindow, `Writeback]
