import SignedLayer

noncomputable section
namespace RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory ExteriorPowers
open scoped MatrixOrder ComplexOrder Kronecker

set_option maxHeartbeats 950000

variable {L J : Type} [Fintype L] [Fintype J] {c : L → ℝ} {g : Packet L → ℝ}
    {X Y : Packet L} {n : ℕ}

theorem layer_scale (h : Ordinary c g) (v : Layer X Y n J) (i : J)
    {b : ℝ} (hb : 0 < b) (le : (v.U i)ᴴ * v.U i ≤ b • (1 : Sq ↥(typeSet X.D n))) :
    ∃ (U : Matrix (Fin n → Y.D) ↥(typeSet X.D n) ℂ) (s : L → ℝ),
      Uᴴ * U ≤ 1 ∧ (∀ l, 0 ≤ s l) ∧
      (∀ l, U * symAct (X.val l) n * Uᴴ ≤ s l • tensorPowerMat (Y.val l) n) ∧
      weightFactor c s = weightFactor c (v.s i) / b ∧
      ∀ w : ↥(typeSet X.D n) → ℂ, (∑ k, ‖(U *ᵥ w) k‖ ^ 2) =
        (∑ k, ‖(v.U i *ᵥ w) k‖ ^ 2) / b := by
  have hi := inv_pos.mpr hb
  refine ⟨Real.sqrt b⁻¹ • v.U i, fun l => b⁻¹ * v.s i l, ?_,
    fun l => mul_nonneg hi.le (v.nn i l), ?_, ?_, ?_⟩
  · rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Real.mul_self_sqrt hi.le]
    simpa only [inv_smul_smul₀ hb.ne'] using smul_le_smul_of_nonneg_left le hi.le
  · intro l
    rw [Matrix.smul_mul, conjTranspose_smul, star_trivial, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, Real.mul_self_sqrt hi.le, ← smul_smul]
    exact smul_le_smul_of_nonneg_left (v.order i l) hi.le
  · have prod : weightFactor c (fun l => b⁻¹ * v.s i l) =
        weightFactor c (fun _ => b⁻¹) * weightFactor c (v.s i) := by
      unfold weightFactor
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun l _ => mul_rpow hi.le (v.nn i l)
    rw [prod, weight_const h.degree hi, div_eq_inv_mul]
  · intro w
    rw [smul_mulVec, div_eq_inv_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt hi.le]

end RayForms

#print axioms RayForms.layer_scale
