import ScalarFamily

noncomputable section
namespace SingleSign
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge JointGrid WindowBridge Filter JointLift
open scoped MatrixOrder ComplexOrder Kronecker Topology
set_option maxHeartbeats 1600000

variable {I D F O : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype F] [DecidableEq F] [Fintype O] [DecidableEq O]

variable {L : Type} {w : L → ℝ} {f : Packet L → ℝ}

variable [Fintype L]

def logLine (hw : OpenPowers w) (r : Reading w f) : (L → ℝ) →+ ℝ where
  toFun := fun x => log (f (lineTest w x))
  map_zero' := by
    change log (f (lineTest w (fun _ => 0))) = 0
    rw [line_const hw r,log_exp]
  map_add' := by
    intro x y
    rw [line_add hw r,log_mul (line_pos hw r x).ne' (line_pos hw r y).ne']

theorem logLine_const (hw : OpenPowers w) (r : Reading w f) (c : ℝ) :
    logLine hw r (fun _ => c) = c := by
  change log (f (lineTest w (fun _ => c))) = _
  rw [line_const hw r,log_exp]

theorem logLine_mono (hw : OpenPowers w) (r : Reading w f) :
    Monotone (logLine hw r) := by
  intro x y h
  exact Real.log_le_log (line_pos hw r x) (line_mono hw r h)

theorem logLine_cont (hw : OpenPowers w) (r : Reading w f) :
    Continuous (logLine hw r) := by
  suffices h : LipschitzWith 1 (logLine hw r) from h.continuous
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  simp only [NNReal.coe_one,one_mul,dist_eq_norm,← map_sub,Real.norm_eq_abs]
  have H (i : L) : |(x-y) i| ≤ ‖x-y‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm (x-y) i
  apply abs_le.mpr
  constructor
  · rw [← logLine_const hw r (-‖x-y‖)]
    exact logLine_mono hw r (show (fun _ : L => -‖x-y‖) ≤ x-y from fun i => (abs_le.mp (H i)).1)
  · rw [← logLine_const hw r ‖x-y‖]
    exact logLine_mono hw r (show x-y ≤ (fun _ : L => ‖x-y‖) from fun i => (abs_le.mp (H i)).2)

theorem logLine_scale (hw : OpenPowers w) (r : Reading w f) (x : L → ℝ) (t : ℝ) :
    logLine hw r (t • x) = t * logLine hw r x :=
  map_smul ((logLine hw r).toRealLinearMap (logLine_cont hw r)) t x

end SingleSign
#print axioms SingleSign.logLine
#print axioms SingleSign.logLine_const
#print axioms SingleSign.logLine_mono
#print axioms SingleSign.logLine_cont
#print axioms SingleSign.logLine_scale
