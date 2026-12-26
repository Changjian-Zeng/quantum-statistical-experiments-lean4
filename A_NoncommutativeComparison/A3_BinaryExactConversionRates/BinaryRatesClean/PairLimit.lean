import PartnerLimit
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

noncomputable section
namespace CircleRead
open Matrix Filter Topology JointGrid QCert PeakForms TargetForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1200000

variable {L : Type} [Fintype L]

theorem pair_limit (W : Packet L) {k : ℕ → PhaseLabel (Pairs L)}
    {i : PhaseLabel (Pairs L)} (h : Tendsto (fun n => gapMass (k n) i) atTop (𝓝 0)) :
    Tendsto (fun n => overlap (readOp (k n)) (partner (k n)) W) atTop
      (𝓝 (overlap (readOp i) (partner i) W)) := by
  let X := sidePacket Prod.fst W
  let Y := sidePacket Prod.snd W
  have sq : Tendsto (fun n => CFC.sqrt (readOp (k n) X)) atTop (𝓝 (CFC.sqrt (readOp i X))) :=
    (CFC.continuousOn_sqrt.continuousWithinAt (read_pos i X).posSemidef.nonneg).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨read_limit X h,
        Eventually.of_forall fun n => (read_pos (k n) X).posSemidef.nonneg⟩)
  exact (sq.mul (partner_limit Y h)).mul sq

theorem pair_trace_limit (W : Packet L) {k : ℕ → PhaseLabel (Pairs L)}
    {i : PhaseLabel (Pairs L)} (h : Tendsto (fun n => gapMass (k n) i) atTop (𝓝 0))
    (q : ℝ) (r : 0 < q) :
    Tendsto (fun n => traceValue (overlap (readOp (k n)) (partner (k n))) q W) atTop
      (𝓝 (traceValue (overlap (readOp i) (partner i)) q W)) :=
  trace_limit (fun n => overlap_pos (compatible_read (k n)) (compatible_read (reflect (k n))) W)
    (overlap_pos (compatible_read i) (compatible_read (reflect i)) W) (pair_limit W h) q r

theorem pair_trace_pos (W : Packet L) [Nonempty W.D] (i : PhaseLabel (Pairs L))
    (q : ℝ) (r : 0 < q) : 0 < traceValue (overlap (readOp i) (partner i)) q W :=
  trace_pos r (overlap_pos (compatible_read i) (compatible_read (reflect i))) W inferInstance

end CircleRead
#print axioms CircleRead.pair_limit
#print axioms CircleRead.pair_trace_limit
#print axioms CircleRead.pair_trace_pos
