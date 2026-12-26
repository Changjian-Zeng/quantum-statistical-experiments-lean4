import ScalarLog

noncomputable section
namespace SingleSign
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge JointGrid WindowBridge Filter JointLift
open scoped MatrixOrder ComplexOrder Kronecker Topology
set_option maxHeartbeats 1600000

variable {I D F O : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype F] [DecidableEq F] [Fintype O] [DecidableEq O]

variable {L : Type} {w : L → ℝ} {f : Packet L → ℝ}

variable [DecidableEq L]

def coeff (w : L → ℝ) (f : Packet L → ℝ) (i : L) : ℝ :=
  log (f (lineTest w (Pi.single i 1)))

variable [Fintype L]

theorem coeff_nonneg (hw : OpenPowers w) (r : Reading w f) (i : L) :
    0 ≤ coeff w f i := by
  change 0 ≤ logLine hw r (Pi.single i 1)
  rw [← map_zero (logLine hw r)]
  apply logLine_mono hw r
  intro j
  simp only [Pi.single_apply,Pi.zero_apply]
  split <;> simp

theorem single_log (hw : OpenPowers w) (r : Reading w f) (i : L) (t : ℝ) :
    logLine hw r (Pi.single i t) = t * coeff w f i := by
  have e : Pi.single i t = t • (Pi.single i 1 : L → ℝ) := by
    funext j
    simp [Pi.single_apply, mul_ite]
  rw [e,logLine_scale]
  rfl

theorem log_expansion (hw : OpenPowers w) (r : Reading w f) (x : L → ℝ) :
    logLine hw r x = ∑ i, x i * coeff w f i := by
  have e : ∑ i, Pi.single i (x i) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [← e,map_sum]
  exact Finset.sum_congr rfl fun i _ => single_log hw r i _

theorem coeff_sum (hw : OpenPowers w) (r : Reading w f) :
    ∑ i, coeff w f i = 1 := by
  simpa only [logLine_const,one_mul] using
    (log_expansion hw r (fun _ => 1)).symm

theorem line_formula (hw : OpenPowers w) (r : Reading w f) (x : L → ℝ) :
    f (lineTest w x) = exp (∑ i, x i * coeff w f i) := by
  rw [← log_expansion hw r]
  exact (exp_log (line_pos hw r x)).symm

theorem shift_inactive (hw : OpenPowers w) (r : Reading w f)
    {P : L → Prop} (off : ∀ i, ¬ P i → coeff w f i = 0)
    {x : L → ℝ} (hx : ∀ i, P i → x i = 0) (X : Packet L) :
    f (shiftBy w x X) = f X := by
  have e : ∑ i, x i * coeff w f i = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : P i
    · rw [hx i h,zero_mul]
    · rw [off i h,mul_zero]
  rw [shift_read hw r,line_formula hw r,e,exp_zero,one_mul]

end SingleSign
#print axioms SingleSign.coeff
#print axioms SingleSign.coeff_nonneg
#print axioms SingleSign.single_log
#print axioms SingleSign.log_expansion
#print axioms SingleSign.coeff_sum
#print axioms SingleSign.line_formula
#print axioms SingleSign.shift_inactive
