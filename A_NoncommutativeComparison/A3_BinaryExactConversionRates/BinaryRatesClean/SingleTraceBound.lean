import TraceNorm

noncomputable section
namespace ArcOrder
open Matrix JointGrid QCert RegularBridge CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1200000

variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    {M : Sq D} {N : Sq E} {K : Type*} [Fintype K]

theorem single_bound (m : M.PosDef) (n : N.PosDef) (J : K → Matrix E D ℂ)
    {c : ℝ} (hc : 0 < c) (e : (1 : Sq D) ≤ c • ∑ k, (J k)ᴴ * J k)
    (a : ∀ k, J k * M * (J k)ᴴ ≤ N) : ‖M‖ ≤ (c * Fintype.card K) * ‖N‖ := by
  have u := (Matrix.le_iff.mp e).mul_mul_conjTranspose_same (CFC.sqrt M)
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, form_root_self,
    CFC.sqrt_mul_sqrt_self _ m.posSemidef.nonneg, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sum, Matrix.sum_mul, ← Matrix.le_iff] at u
  have b (k : K) : ‖CFC.sqrt M * ((J k)ᴴ * J k) * CFC.sqrt M‖ ≤ ‖N‖ := by
    have h := pair_term m m n n (a k) (a k)
    rwa [CFC.sqrt_mul_sqrt_self _ n.posSemidef.nonneg] at h
  apply (CStarAlgebra.norm_le_norm_of_le_of_nonneg u m.posSemidef.nonneg).trans
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc.le
  apply (norm_sum_le _ _).trans
  exact (Finset.sum_le_sum (fun k _ => b k)).trans_eq (by simp)

theorem single_trace_bound (m : M.PosDef) (n : N.PosDef) (J : K → Matrix E D ℂ)
    {c : ℝ} (hc : 0 < c) (e : (1 : Sq D) ≤ c • ∑ k, (J k)ᴴ * J k)
    (a : ∀ k, J k * M * (J k)ᴴ ≤ N) {s : ℝ} (r : 0 < s) :
    (massPower M s).trace.re ≤
      (Fintype.card D : ℝ) * (c * Fintype.card K) ^ s * (massPower N s).trace.re := by
  have h := Real.rpow_le_rpow (norm_nonneg _) (single_bound m n J hc e a) r.le
  have t : 0 ≤ c * (Fintype.card K : ℝ) := mul_nonneg hc.le (Nat.cast_nonneg _)
  rw [Real.mul_rpow t (norm_nonneg _)] at h
  apply (trace_norm m r).2.trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left (trace_norm n r).1 (Real.rpow_nonneg t _)))
    (Nat.cast_nonneg _)

end ArcOrder
#print axioms ArcOrder.single_bound
#print axioms ArcOrder.single_trace_bound
