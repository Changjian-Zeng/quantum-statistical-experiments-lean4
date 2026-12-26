import FrameData
noncomputable section
namespace NearForms
open ExteriorPowers RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}
open Filter Topology

variable {η b K θ z R S a B w : ℝ} {n : ℕ}

theorem frame_gap (h : exp z < R/S) (s : 0 < S) :
    ∃ η : ℝ, 0 < η ∧ exp (z+6*η) * S ≤ R := by
  have l : z < log (R/S) := (exp_lt_exp.mp (h.trans_eq
    (exp_log ((exp_pos z).trans h)).symm))
  refine ⟨(log (R/S)-z)/6, by linarith, (le_div_iff₀ s).mp ?_⟩
  rw [show z + 6*((log (R/S)-z)/6) = log (R/S) by ring,exp_log ((exp_pos z).trans h)]

theorem frame_value (s : 0 < S) (gap : exp (z+6*η) * S ≤ R)
    (bw : b ≤ η) (k : K * θ ≤ b) (mass : exp (-K*θ*n) < a)
    (cost : w < exp (n*z)) :
    1/a * exp (3*η*n) * w * S^n ≤ exp (-(2*b*n)) * R^n := by
  have ap := (exp_pos _).trans mass
  have i : 1/a ≤ exp (b*n) := by
    rw [one_div]
    refine (inv_anti₀ (exp_pos _) mass.le).trans ?_
    rw [← exp_neg,exp_le_exp,neg_mul,neg_mul,neg_neg]
    exact mul_le_mul_of_nonneg_right k (Nat.cast_nonneg _)
  have iz : 1/a * exp (3*η*n) * w ≤ exp (-(2*b*n)) * exp (z+6*η)^n := by
    refine (mul_le_mul_of_nonneg_left cost.le (by positivity : 0 ≤ 1/a * exp (3*η*n))).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right i
      (exp_pos _).le) (exp_pos _).le).trans ?_
    rw [← exp_nat_mul,← exp_add,← exp_add,← exp_add,exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right bw (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  refine (mul_le_mul_of_nonneg_right iz (pow_nonneg s.le n)).trans ?_
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) gap _) (exp_pos _).le

theorem frame_error (r : 3*b ≤ B) (k : K * θ ≤ b) (mass : exp (-K*θ*n) < a) :
    3 * exp (-(B*n)) / a ≤ 3 * exp (-(2*b*n)) := by
  rw [div_le_iff₀ ((exp_pos _).trans mass)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left mass.le (by positivity))
  rw [mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 3)
  rw [exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_right r (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    mul_le_mul_of_nonneg_right k (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

end NearForms
#print axioms NearForms.frame_gap
#print axioms NearForms.frame_value
#print axioms NearForms.frame_error
