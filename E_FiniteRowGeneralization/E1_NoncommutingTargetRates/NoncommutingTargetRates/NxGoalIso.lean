import NxChainDefs

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert CentralTargetRates SupportCompletion
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
variable {m : ℕ} {T D U Q : Type} [Fintype D] [Fintype U] [Fintype Q]
    [DecidableEq D] [DecidableEq U] [DecidableEq Q] {e ε b : ℝ}

omit [DecidableEq D] in
theorem goal_state (F : Matrix D U ℂ) (hf : Fᴴ*F = 1) {X : Sq U} (hx : IsQuantumState X) :
    IsQuantumState (F*X*Fᴴ) := by
  exact ⟨hx.1.mul_mul_conjTranspose_same _,by rw [trace_mul_cycle,hf,Matrix.one_mul,hx.2]⟩

omit [DecidableEq D] in
theorem goal_cost (F : Matrix D U ℂ) (hf : Fᴴ*F = 1) {X : Sq U} (hx : SplitCost X b) :
    SplitCost (F*X*Fᴴ) b := by
  obtain ⟨A,B,ha,hb,he,ht⟩ := hx
  refine ⟨_,_,ha.mul_mul_conjTranspose_same F,hb.mul_mul_conjTranspose_same F,?_,?_⟩
  · rw [he,Matrix.mul_sub,Matrix.sub_mul]
  rwa [trace_mul_cycle,trace_mul_cycle F B,hf,Matrix.one_mul,Matrix.one_mul]

theorem goal_norm (F : Matrix D U ℂ) (hf : Fᴴ*F = 1) (X : Sq U) :
    ‖F*X*Fᴴ‖ ≤ ‖X‖ := by
  have hn : ‖(1:Sq U)‖ ≤ 1 := by
    rw [floor_norm_iff _ PosSemidef.one zero_le_one,one_smul]
  calc
    _ ≤ ‖F*X‖ * ‖Fᴴ‖ := l2_opNorm_mul _ _
    _ ≤ ‖F‖*‖X‖ * ‖Fᴴ‖ := mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ ‖X‖ := by
      rw [l2_opNorm_conjTranspose,mul_right_comm,← l2_opNorm_conjTranspose_mul_self,hf]
      exact mul_le_of_le_one_left (norm_nonneg _) hn

omit [DecidableEq D] in
theorem goal_range_le (F : Matrix D U ℂ) (hf : Fᴴ*F = 1) {X Y : Sq U}
    (h : LinearMap.range X.mulVecLin ≤ LinearMap.range Y.mulVecLin) :
    LinearMap.range (F*X*Fᴴ).mulVecLin ≤ LinearMap.range (F*Y*Fᴴ).mulVecLin := by
  rintro _ ⟨v,rfl⟩
  obtain ⟨w,hw⟩ := h (show X *ᵥ Fᴴ *ᵥ v ∈ LinearMap.range X.mulVecLin from ⟨_,rfl⟩)
  rw [mulVecLin_apply] at hw
  refine ⟨F *ᵥ w,?_⟩
  simp only [mulVecLin_apply,← Matrix.mulVec_mulVec]
  rw [Matrix.mulVec_mulVec w Fᴴ F,hf,Matrix.one_mulVec,hw]

omit [DecidableEq D] in
theorem goal_range (F : Matrix D U ℂ) (hf : Fᴴ*F = 1) {X Y : Sq U}
    (h : LinearMap.range X.mulVecLin = LinearMap.range Y.mulVecLin) :
    LinearMap.range (F*X*Fᴴ).mulVecLin = LinearMap.range (F*Y*Fᴴ).mulVecLin :=
  le_antisymm (goal_range_le F hf h.le) (goal_range_le F hf h.ge)

omit [DecidableEq U] in
theorem goal_cancel (F : Matrix D U ℂ) (hf : F*Fᴴ = 1) (X : Sq D) :
    F * (Fᴴ * X * F) * Fᴴ = X := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hf,Matrix.one_mul,Matrix.mul_assoc,hf,Matrix.mul_one]

end NoncommutingTargetRates
