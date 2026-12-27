import NcFloorFactor

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {D : Type} [Fintype D] [DecidableEq D] {A K C W : Sq D} {μ : ℝ}

theorem FloorFactor.restore (h : FloorFactor K A μ C W) {F : Sq D}
    (hl : K*F = F) (hr : F*K = F) : C*(W*F*Wᴴ)*Cᴴ = F := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h.solve,hl,Matrix.mul_assoc,
    ← conjTranspose_mul,h.solve,h.adj,hr]

theorem FloorFactor.norm (h : FloorFactor K A μ C W) (F : Sq D) :
    ‖W*F*Wᴴ‖ ≤ μ⁻¹ * ‖F‖ := by
  apply (l2_opNorm_mul _ _).trans
  rw [l2_opNorm_conjTranspose]
  apply (mul_le_mul_of_nonneg_right (l2_opNorm_mul W F) (norm_nonneg _)).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right h.small (norm_nonneg _)

theorem FloorFactor.dom (h : FloorFactor K A μ C W) {F : Sq D} (hf : F.PosSemidef)
    {p : ℝ} (hp : 0 < p) (hF : p • F ≤ A) :
    ‖W*F*Wᴴ‖ ≤ p⁻¹ := by
  have hh := (floor_sandwich_le hF W).trans h.cap
  rw [Matrix.mul_smul,Matrix.smul_mul] at hh
  exact (floor_norm_iff _ (hf.mul_mul_conjTranspose_same W) (inv_pos.mpr hp).le).mpr
    (floor_order_convert hp hh)

theorem floor_single_norm (a b : D) : ‖single a b (1:ℂ)‖ ≤ 1 := by
  have h : ‖single b b (1:ℂ)‖ ≤ 1 := by
    have he := l2_opNorm_conjTranspose_mul_self (single b b (1:ℂ))
    rw [conjTranspose_single,star_one,single_mul_single_same,mul_one] at he
    nlinarith
  have he := l2_opNorm_conjTranspose_mul_self (single a b (1:ℂ))
  rw [conjTranspose_single,star_one,single_mul_single_same,mul_one] at he
  nlinarith

theorem floor_entry_norm (F : Sq D) {r : ℝ} (h : ∀ a b, ‖F a b‖ ≤ r) :
    ‖F‖ ≤ (Fintype.card D : ℝ)^2 * r := by
  have he : F = ∑ a, ∑ b, F a b • single a b (1:ℂ) := by
    ext i j
    simp [Matrix.sum_apply,Matrix.single_apply,ite_and]
  calc
    _ = ‖∑ a, ∑ b, F a b • single a b (1:ℂ)‖ := congrArg norm he
    _ ≤ ∑ _a : D, ∑ _b : D, r := by
      apply (norm_sum_le _ _).trans
      refine sum_le_sum fun a _ => (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
      rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (floor_single_norm a b)).trans (h a b)
    _ = _ := by simp [sq,mul_assoc]

end NoncommutingTargetRates
