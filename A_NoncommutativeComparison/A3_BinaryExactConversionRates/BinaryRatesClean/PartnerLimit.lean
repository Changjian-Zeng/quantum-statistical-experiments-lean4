import TraceContinuity

noncomputable section
namespace CircleRead
open Matrix Filter Topology JointGrid QCert PeakForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {L : Type} [Fintype L]

theorem reflect_gap (k j : PhaseLabel L) :
    gapMass (reflect k) (reflect j) = gapMass k j :=
  congrArg ENNReal.toReal (star_directions.measure_preimage (gap_meas k j).nullMeasurableSet)

theorem partner_limit (W : Packet L) {k : ℕ → PhaseLabel L}
    {i : PhaseLabel L} (h : Tendsto (fun n => gapMass (k n) i) atTop (𝓝 0)) :
    Tendsto (fun n => partner (k n) W) atTop (𝓝 (partner i W)) :=
  read_limit W (k := fun n => reflect (k n)) (i := reflect i) (by simpa only [reflect_gap] using h)

theorem single_trace_limit (W : Packet L) {k : ℕ → PhaseLabel L}
    {i : PhaseLabel L} (h : Tendsto (fun n => gapMass (k n) i) atTop (𝓝 0))
    (q : ℝ) (r : 0 < q) :
    Tendsto (fun n => traceValue (partner (k n)) q W) atTop (𝓝 (traceValue (partner i) q W)) :=
  trace_limit (fun n => read_pos (reflect (k n)) W) (read_pos (reflect i) W)
    (partner_limit W h) q r

theorem single_trace_pos (W : Packet L) [Nonempty W.D] (i : PhaseLabel L)
    (q : ℝ) (r : 0 < q) : 0 < traceValue (partner i) q W :=
  trace_pos r (read_pos (reflect i)) W inferInstance

end CircleRead
#print axioms CircleRead.reflect_gap
#print axioms CircleRead.partner_limit
#print axioms CircleRead.single_trace_limit
#print axioms CircleRead.single_trace_pos
