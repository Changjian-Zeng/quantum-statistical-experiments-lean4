import QuantumCommon.JdWeight
import QuantumCommon.JdPositive
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2000000
variable {I : Type} [Fintype I] [DecidableEq I] {A V W : Sq I} {c d : ℝ}

theorem jdWeight_pow (hv : JdWeight A V c) (hc : 0 ≤ c) (n : ℕ) :
    JdWeight A (V^n) (c^n) := by
  induction n with
  | zero => simp [JdWeight]
  | succ n ih =>
    rw [pow_succ' V,pow_succ c]
    exact jdWeight_mul hv ih (pow_nonneg hc n)

theorem jdWeight_scale (ha : 0 ≤ A) (hv : JdWeight A V c) (hc : 0 ≤ c)
    {b : ℝ} (hb : 1 ≤ b) : JdWeight A (b⁻¹ • V) c := by
  have ht : b⁻¹*b⁻¹ ≤ 1 := by
    have h : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
    exact (mul_le_of_le_one_left (inv_nonneg.mpr (by linarith)) h).trans h
  unfold JdWeight
  rw [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  refine le_trans (smul_le_smul_of_nonneg_left hv (by positivity : 0 ≤ b⁻¹*b⁻¹)) ?_
  rw [smul_smul]
  exact smul_le_smul_of_nonneg_right (mul_le_of_le_one_left hc ht) ha

theorem jdWeight_iter (ha : 0 ≤ A) (hv : JdWeight A V (c^2)) (hc : 1 ≤ c) (l : ℕ) :
    ∃ x : ℝ, 1 ≤ x ∧ 9*x = (9*c)^(2^l) ∧ JdWeight A (jdPositive V l) (x^2) := by
  induction l with
  | zero => exact ⟨c,hc,by norm_num,hv⟩
  | succ l ih =>
    obtain ⟨x,hx,he,hv'⟩ := ih
    have h : 1 ≤ x^2 := one_le_pow₀ hx
    refine ⟨9*x^2,by linarith,?_,?_⟩
    · rw [pow_succ (2:ℕ) l, pow_mul, ← he]
      ring
    · rw [jdPositive]
      exact jdWeight_pow (jdWeight_three ha hv' h) (by positivity) 2

theorem jdWeight_final (ha : 0 ≤ A) (hv : JdWeight A V (c^2)) (hc : 1 ≤ c)
    {b : ℝ} (hb : 1 ≤ b) (l n : ℕ) :
    JdWeight A ((b⁻¹ • jdPositive V l)^n) ((9*c)^(2*n*2^l)) := by
  obtain ⟨x,hx,he,h⟩ := jdWeight_iter ha hv hc l
  have e := jdWeight_pow (jdWeight_scale ha h (sq_nonneg _) hb) (sq_nonneg _) n
  apply jdWeight_mono ha e
  rw [mul_comm (2*n),pow_mul,← he,pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (by linarith : 0 ≤ x)
    (show x ≤ 9*x by linarith) 2) n

end QuantumCommon
