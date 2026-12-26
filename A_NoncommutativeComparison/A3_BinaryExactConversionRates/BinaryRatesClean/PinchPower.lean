import CompleteStep

noncomputable section
namespace JointLift
open Matrix QuantumCommon QCert RegularBridge WindowBridge JointGrid Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 2600000

variable {I D O : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype O] [DecidableEq O] {s : ℝ}

def powSum (s : ℝ) (H : Sq D) : ℝ := (massPower H ((1-s)⁻¹)).trace.re

omit [DecidableEq I] in
theorem rpow_average {w x : I → ℝ} (hu : s < 1) (hw : ∀ i, 0 ≤ w i)
    (ht : ∑ i, w i = 1) (hx : ∀ i, 0 ≤ x i) :
    Signed s ((∑ i, w i * x i) ^ ((1-s)⁻¹)) (∑ i, w i * (x i ^ ((1-s)⁻¹))) := by
  have p := sub_pos.mpr hu
  have a : ∀ i ∈ Finset.univ, x i ∈ Set.Ici (0 : ℝ) := fun i _ => hx i
  constructor
  · intro h
    have e : 1 ≤ (1-s)⁻¹ := (one_le_inv₀ p).mpr (sub_le_self _ h.le)
    exact (convexOn_rpow e).map_sum_le (fun i _ => hw i) ht a
  · intro h
    have e : (1-s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    exact (concaveOn_rpow (inv_nonneg.mpr p.le) e).le_map_sum (fun i _ => hw i) ht a

omit [DecidableEq I] [DecidableEq D] in
theorem sub_eval_trace (P : Sq D) (Q : I → Sq I) (f : D → I) (x : I → ℝ) :
    (P * (binEval Q x).submatrix f f).trace.re =
      ∑ j, (P * (Q j).submatrix f f).trace.re * x j := by
  have e : (binEval Q x).submatrix f f = binEval (fun j => (Q j).submatrix f f) x := by
    ext i k : 1
    simp only [binEval, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply]
  rw [e, binEval, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  simp only [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_comm]

theorem compress_power {H : Sq I} (hp : H.PosSemidef) (hu : s < 1)
    (f : D → I) (hf : Function.Injective f) :
    Signed s (powSum s (H.submatrix f f))
      ((massPower H ((1-s)⁻¹)).submatrix f f).trace.re := by
  obtain ⟨Q,x,q,_,hx,eq⟩ := unit_spectrum hp
  obtain ⟨P,a,p,pt,ha,ep⟩ := unit_spectrum (hp.submatrix f)
  have k (i : D) : Signed s (a i ^ ((1-s)⁻¹))
      (P i * (massPower H ((1-s)⁻¹)).submatrix f f).trace.re := by
    let w := fun j => (P i * (Q j).submatrix f f).trace.re
    have hw (j : I) : 0 ≤ w j := altTrace_nonneg (atAngle_proj_pos (p.herm i) (p.idem i))
      ((atAngle_proj_pos (q.herm j) (q.idem j)).submatrix f)
    have ht : ∑ j, w j = 1 := by
      have one : binEval Q (fun _ => 1) = 1 := by simpa only [binEval,one_smul] using q.total
      have t := sub_eval_trace (P i) Q f (fun _ => 1)
      simp only [one, Matrix.submatrix_one f hf, pt, mul_one] at t
      exact t.symm
    have h : P i * binEval P a = a i • P i := by
      rw [binEval, Matrix.mul_sum, Finset.sum_eq_single i]
      · rw [Matrix.mul_smul, p.idem]
      · intro j _ ne
        rw [Matrix.mul_smul, p.orth i j ne.symm, smul_zero]
      · simp
    have t := sub_eval_trace (P i) Q f x
    rw [eq, ← ep, h, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, pt, mul_one, zero_mul, sub_zero] at t
    rw [t, ← eq, mass_eval q hx, sub_eval_trace]
    exact rpow_average hu hw ht hx
  have add (M : Sq D) : M.trace.re = ∑ i, (P i * M).trace.re := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, p.total, Matrix.one_mul]
  rw [powSum, ← ep, mass_eval p ha, eval_unit_trace pt, add ((massPower _ _).submatrix f f)]
  exact ⟨fun h => Finset.sum_le_sum fun i _ => (k i).1 h,
    fun h => Finset.sum_le_sum fun i _ => (k i).2 h⟩

theorem pinch_power {H : Sq (D ⊕ O)} (hp : H.PosSemidef) (hu : s < 1) :
    Signed s (powSum s (H.submatrix Sum.inl Sum.inl) + powSum s (H.submatrix Sum.inr Sum.inr))
      (powSum s H) := by
  have a := compress_power hp hu Sum.inl Sum.inl_injective
  have b := compress_power hp hu Sum.inr Sum.inr_injective
  have t (M : Sq (D ⊕ O)) : M.trace.re =
      (M.submatrix Sum.inl Sum.inl).trace.re + (M.submatrix Sum.inr Sum.inr).trace.re := by
    rw [Matrix.trace, Fintype.sum_sum_type, Complex.add_re]
    rfl
  rw [show powSum s H = (massPower H ((1-s)⁻¹)).trace.re by rfl, t]
  exact ⟨fun h => add_le_add (a.1 h) (b.1 h), fun h => add_le_add (a.2 h) (b.2 h)⟩

end JointLift

#print axioms JointLift.powSum
#print axioms JointLift.rpow_average
#print axioms JointLift.sub_eval_trace
#print axioms JointLift.compress_power
#print axioms JointLift.pinch_power
