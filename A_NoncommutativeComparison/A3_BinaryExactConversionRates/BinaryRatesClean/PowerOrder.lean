import LabelBridge
noncomputable section
namespace WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 3000000

variable {H I U : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
    [Fintype U] {A : Sq H} {J : Matrix H I ℂ} {E : U → Sq H} {v : U → ℝ}

def powerSum (P : U → Sq I) (v : U → ℝ) (s : ℝ) : Sq I :=
  ∑ i, (v i ^ (-s)) • P i

omit [Fintype I] in
theorem mean_power {P : U → Sq I} (hn : ∑ i, P i = 1) (hv : ∀ i, 0 < v i)
    (t s : ℝ) (hs : s ≠ 0) :
    mean P (label v t) (moment s) 0 =
      (s⁻¹:ℝ) • (exp (-s*t) • powerSum P v s - (1:Sq I)) := by
  unfold mean powerSum
  conv_rhs => rw [← hn, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [zero_add, moment, ite_eq_right hs, label, Real.rpow_def_of_pos (hv i),
      show s*(-log (v i)-t) = -s*t + log (v i)* -s by ring, exp_add,Complex.coe_smul,
      div_eq_inv_mul, mul_smul,sub_smul,one_smul,mul_smul]

theorem power_weight {C : ℝ} (h : AtSpectrum A v E) (he : ∑ i, E i = 1)
    (hv : ∀ i, v i ∈ Set.Icc (exp (-C)) 1) (hj : Jᴴ*J = 1) :
    JdWeight A (J*Jᴴ) (exp (C/2)^2) := by
  have ex : (∑ i, v i • E i) = A := by simpa only [Complex.coe_smul] using h.expand
  have ep (i : U) : 0 ≤ E i := (atAngle_proj_pos (h.herm i) (h.idem i)).nonneg
  have au : A ≤ 1 := by
    rw [← ex,← he]
    refine Finset.sum_le_sum fun i _ => ?_
    simpa only [one_smul] using smul_le_smul_of_nonneg_right (hv i).2 (ep i)
  have al : (1:Sq H) ≤ (exp (C/2)^2) • A := by
    rw [← ex,← he, Finset.smul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [smul_smul]
    have b : 1 ≤ exp (C/2)^2 * v i := by
      have e := mul_le_mul_of_nonneg_left (hv i).1 (sq_nonneg (exp (C/2)))
      rw [pow_two, ← exp_add, ← exp_add, show C/2+C/2 + -C = 0 by ring, exp_zero] at e
      simpa only [pow_two, ← exp_add] using e
    simpa only [one_smul] using smul_le_smul_of_nonneg_right b (ep i)
  have proj : J*Jᴴ ≤ 1 := by
    have f := contraction_conjTranspose_mul_self (M := Jᴴ)
      (by rw [conjTranspose_conjTranspose,hj]; exact Matrix.le_iff.mp le_rfl)
    rw [conjTranspose_conjTranspose] at f
    exact Matrix.le_iff.mpr f
  have r := (Matrix.le_iff.mp au).mul_mul_conjTranspose_same (J*Jᴴ)
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one] at r
  have eq : (J*Jᴴ)*(J*Jᴴ)ᴴ = J*Jᴴ := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Jᴴ, hj, Matrix.one_mul]
  rw [eq] at r
  exact (Matrix.le_iff.mpr r).trans (proj.trans al)

omit [Fintype U] in
theorem label_bound {C t : ℝ} (ht : t ≤ 0) (hv : ∀ i, v i ∈ Set.Icc (exp (-C)) 1)
    (i : U) : label v t i ∈ Set.Icc 0 (0+(C-t)) := by
  have e := log_le_log (exp_pos _) (hv i).1
  rw [log_exp] at e
  have b := log_nonpos ((exp_pos _).le.trans (hv i).1) (hv i).2
  unfold label
  constructor <;> linarith

end WindowBridge
#print axioms WindowBridge.powerSum
#print axioms WindowBridge.mean_power
#print axioms WindowBridge.power_weight
#print axioms WindowBridge.label_bound
