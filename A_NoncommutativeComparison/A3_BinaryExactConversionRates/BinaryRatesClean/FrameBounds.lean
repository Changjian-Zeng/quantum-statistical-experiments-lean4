import LayerConclusion

noncomputable section
namespace NearForms
open Matrix QCert JointGrid CongruentForms RayForms Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1000000

theorem frame_bounds {L : Type} [Fintype L] (X : Packet L) :
    ∃ C : ℝ, ∀ n : ℕ, 0 < n → ∃ m M : ℝ, 0 < m ∧ 0 < M ∧
      (∀ i, m • (1 : Sq (symPacket X n).D) ≤ (symPacket X n).val i) ∧
      (∀ i, (symPacket X n).val i ≤ M • (1 : Sq (symPacket X n).D)) ∧
      2 * M / m ≤ Real.exp (C * n) := by
  obtain ⟨x, y, hx, hy, lo, hi⟩ := packet_interval X
  refine ⟨log (2 * y / x), fun n hn => ⟨x^n, y^n, pow_pos hx n, pow_pos hy n,
    fun i => signed_sym_lower hx.le (lo i) n, fun i => ?_, ?_⟩⟩
  · have e := symAct_mono (X.hp i).posSemidef (hi i) n
    rw [symAct_smul, symAct_one] at e
    exact e
  · rw [mul_comm _ (n : ℝ), exp_nat_mul, exp_log (by positivity), div_pow, mul_pow]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) hn.ne') (pow_pos hy n).le)
      (pow_pos hx n).le

end NearForms
#print axioms NearForms.frame_bounds
