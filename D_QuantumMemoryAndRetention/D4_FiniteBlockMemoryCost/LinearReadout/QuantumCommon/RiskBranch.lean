import QuantumCommon.PairEnergy

/-! A measured branch has the Born probabilities on the diagonal. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory

variable {F O : Type} [Fintype F] [Fintype O] {d : ℕ}

omit [Fintype O] in
private theorem risk_branch_proj (L : Matrix O F ℂ) (z : F → ℂ) :
    L * vecProj z * Lᴴ = vecProj (L *ᵥ z) := by
  simp only [vecProj, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]

omit [Fintype O] in
theorem risk_branch_apply (x : Fin d → F → ℂ) (p : Fin d → ℝ)
    (L : Matrix O F ℂ) (t : O) :
    (L * (∑ i, (p i : ℂ) • vecProj (x i)) * Lᴴ) t t = (branchLaw x p L t : ℂ) := by
  simp only [branchLaw, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    risk_branch_proj, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecProj_apply,
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_sum,
    Complex.ofReal_mul]

private theorem risk_branch_trace (L : Matrix O F ℂ) (z : F → ℂ) :
    (Lᴴ * L * vecProj z).trace.re = ∑ t, ‖(L *ᵥ z) t‖^2 := by
  rw [Matrix.mul_assoc, trace_mul_comm, vecProj, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
  change (vecProj (L *ᵥ z)).trace.re = _
  rw [vecProj_trace, ← Complex.ofReal_sum, Complex.ofReal_re]

theorem risk_branch_sum (x : Fin d → F → ℂ) (p : Fin d → ℝ) (L : Matrix O F ℂ) :
    ∑ t, branchLaw x p L t =
      (Lᴴ * L * (∑ i, (p i : ℂ) • vecProj (x i))).trace.re := by
  unfold branchLaw
  rw [Finset.sum_comm]
  simp only [Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, risk_branch_trace, Finset.mul_sum]

end QuantumCommon



