import PinOrdUnitary

noncomputable section
namespace PinOrd
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge Real Filter Topology
open JointGrid SingleSign CongruentForms
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1600000

variable {L : Type} {w : L → ℝ} {f : Packet L → ℝ}

theorem ClosedReading.line_pos (r : ClosedReading w f) (x : L → ℝ) :
    0 < f (lineTest w x) := r.pos _ ⟨()⟩

variable [Fintype L]

def axis (r : ClosedReading w f) : (L → ℝ) →+ ℝ where
  toFun := fun x => log (f (lineTest w x))
  map_zero' := by
    change log (f (lineTest w (fun _ => 0))) = 0
    rw [r.scalar,log_exp]
  map_add' := by
    intro x y
    rw [r.line_add,log_mul (r.line_pos x).ne' (r.line_pos y).ne']

theorem axis_const (r : ClosedReading w f) (c : ℝ) :
    axis r (fun _ => c) = c := by
  change log (f (lineTest w (fun _ => c))) = _
  rw [r.scalar,log_exp]

theorem axis_mono (r : ClosedReading w f) :
    Monotone (axis r) := by
  intro x y h
  exact Real.log_le_log (r.line_pos x) (r.line_mono h)

theorem axis_cont (r : ClosedReading w f) :
    Continuous (axis r) := by
  suffices h : LipschitzWith 1 (axis r) from h.continuous
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  simp only [NNReal.coe_one,one_mul,dist_eq_norm,← map_sub,Real.norm_eq_abs]
  have H (i : L) : |(x-y) i| ≤ ‖x-y‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm (x-y) i
  apply abs_le.mpr
  constructor
  · rw [← axis_const r (-‖x-y‖)]
    exact axis_mono r (show (fun _ : L => -‖x-y‖) ≤ x-y from fun i => (abs_le.mp (H i)).1)
  · rw [← axis_const r ‖x-y‖]
    exact axis_mono r (show x-y ≤ (fun _ : L => ‖x-y‖) from fun i => (abs_le.mp (H i)).2)

theorem axis_scale (r : ClosedReading w f) (x : L → ℝ) (t : ℝ) :
    axis r (t • x) = t * axis r x :=
  map_smul ((axis r).toRealLinearMap (axis_cont r)) t x

variable [DecidableEq L]

theorem axis_nonneg (r : ClosedReading w f) (i : L) :
    0 ≤ coeff w f i := by
  change 0 ≤ axis r (Pi.single i 1)
  rw [← map_zero (axis r)]
  apply axis_mono r
  intro j
  simp only [Pi.single_apply,Pi.zero_apply]
  split <;> simp

theorem axis_single (r : ClosedReading w f) (i : L) (t : ℝ) :
    axis r (Pi.single i t) = t * coeff w f i := by
  have e : Pi.single i t = t • (Pi.single i 1 : L → ℝ) := by
    funext j
    simp [Pi.single_apply, mul_ite]
  rw [e,axis_scale]
  rfl

theorem axis_expansion (r : ClosedReading w f) (x : L → ℝ) :
    axis r x = ∑ i, x i * coeff w f i := by
  have e : ∑ i, Pi.single i (x i) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [← e,map_sum]
  exact Finset.sum_congr rfl fun i _ => axis_single r i _

theorem axis_sum (r : ClosedReading w f) :
    ∑ i, coeff w f i = 1 := by
  simpa only [axis_const,one_mul] using
    (axis_expansion r (fun _ => 1)).symm

theorem axis_formula (r : ClosedReading w f) (x : L → ℝ) :
    f (lineTest w x) = exp (∑ i, x i * coeff w f i) := by
  rw [← axis_expansion r]
  exact (exp_log (r.line_pos x)).symm

theorem axis_inactive (r : ClosedReading w f)
    {P : L → Prop} (off : ∀ i, ¬ P i → coeff w f i = 0)
    {x : L → ℝ} (hx : ∀ i, P i → x i = 0) (X : Packet L) :
    f (shiftBy w x X) = f X := by
  have e : ∑ i, x i * coeff w f i = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : P i
    · rw [hx i h,zero_mul]
    · rw [off i h,mul_zero]
  rw [r.scale,axis_formula r,e,exp_zero,one_mul]

end PinOrd
#print axioms PinOrd.ClosedReading.line_pos
#print axioms PinOrd.axis
#print axioms PinOrd.axis_const
#print axioms PinOrd.axis_mono
#print axioms PinOrd.axis_cont
#print axioms PinOrd.axis_scale
#print axioms PinOrd.axis_nonneg
#print axioms PinOrd.axis_single
#print axioms PinOrd.axis_expansion
#print axioms PinOrd.axis_sum
#print axioms PinOrd.axis_formula
#print axioms PinOrd.axis_inactive
