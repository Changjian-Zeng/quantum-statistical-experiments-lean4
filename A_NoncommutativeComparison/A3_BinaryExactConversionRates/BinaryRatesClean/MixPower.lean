import PowerBlocks

noncomputable section
namespace JointLift
open Matrix QuantumCommon QCert RegularBridge WindowBridge JointGrid Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 2200000

variable {D : Type} [Fintype D] [DecidableEq D] {s a b : ℝ} {X Y : Sq D}

theorem powSum_scale (hx : X.PosSemidef) (ha : 0 ≤ a) (s : ℝ) :
    powSum s (a • X) = a ^ ((1-s)⁻¹) * powSum s X := by
  obtain ⟨P,v,p,t,hv,e⟩ := unit_spectrum hx
  have f : a • binEval P v = binEval P (fun i => a * v i) := by
    simp only [binEval, Finset.smul_sum, mul_smul]
  unfold powSum
  rw [← e, f, mass_eval p (fun i => mul_nonneg ha (hv i)), mass_eval p hv,
    eval_unit_trace t, eval_unit_trace t, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_rpow ha (hv i)

theorem trace_average {P : Sq D} (hp : P.PosSemidef) (ht : P.trace.re = 1)
    (hx : X.PosSemidef) (hu : s < 1) :
    Signed s ((P * X).trace.re ^ ((1-s)⁻¹))
      (P * massPower X ((1-s)⁻¹)).trace.re := by
  obtain ⟨Q,x,q,_,hv,e⟩ := unit_spectrum hx
  let w := fun i => (P * Q i).trace.re
  have w0 (i : D) : 0 ≤ w i := altTrace_nonneg hp (atAngle_proj_pos (q.herm i) (q.idem i))
  have w1 : ∑ i, w i = 1 := by
    unfold w
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, q.total, Matrix.mul_one, ht]
  have f (y : D → ℝ) : (P * binEval Q y).trace.re = ∑ i, w i * y i :=
    sub_eval_trace P Q id y
  rw [← e, mass_eval q hv, f, f]
  exact rpow_average hu w0 w1 hv

theorem trace_mix {P : Sq D} (hp : P.PosSemidef) (ht : P.trace.re = 1)
    (hx : X.PosSemidef) (hy : Y.PosSemidef) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hu : s < 1) :
    Signed s ((P * (a • X + b • Y)).trace.re ^ ((1-s)⁻¹))
      (a * (P * massPower X ((1-s)⁻¹)).trace.re +
       b * (P * massPower Y ((1-s)⁻¹)).trace.re) := by
  have x : (P * X).trace.re ∈ Set.Ici (0:ℝ) := altTrace_nonneg hp hx
  have y : (P * Y).trace.re ∈ Set.Ici (0:ℝ) := altTrace_nonneg hp hy
  have j := (trace_average hp ht hx hu).scale ha
  have k := (trace_average hp ht hy hu).scale hb
  have p := sub_pos.mpr hu
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, Complex.add_re,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  constructor
  · intro h
    have e : 1 ≤ (1-s)⁻¹ := (one_le_inv₀ p).mpr (sub_le_self _ h.le)
    exact ((convexOn_rpow e).2 x y ha hb hab).trans (add_le_add (j.1 h) (k.1 h))
  · intro h
    have e : (1-s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    exact (add_le_add (j.2 h) (k.2 h)).trans
      ((concaveOn_rpow (inv_nonneg.mpr p.le) e).2 x y ha hb hab)

theorem powSum_mix (hx : X.PosSemidef) (hy : Y.PosSemidef) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hu : s < 1) :
    Signed s (powSum s (a • X + b • Y)) (a * powSum s X + b * powSum s Y) := by
  obtain ⟨P,v,p,t,hv,e⟩ := unit_spectrum ((hx.smul ha).add (hy.smul hb))
  have f (i : D) : (P i * (a • X + b • Y)).trace.re = v i := by
    have h : P i * binEval P v = v i • P i := by
      rw [binEval, Matrix.mul_sum, Finset.sum_eq_single i]
      · rw [Matrix.mul_smul, p.idem]
      · intro j _ ne
        rw [Matrix.mul_smul, p.orth i j ne.symm, smul_zero]
      · simp
    rw [← e, h, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, t, mul_one, zero_mul, sub_zero]
  have k (i : D) := trace_mix (atAngle_proj_pos (p.herm i) (p.idem i)) (t i) hx hy ha hb hab hu
  simp only [f] at k
  have add (M : Sq D) : M.trace.re = ∑ i, (P i * M).trace.re := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, p.total, Matrix.one_mul]
  unfold powSum
  rw [← e, mass_eval p hv, eval_unit_trace t, add (massPower X _), add (massPower Y _),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact ⟨fun h => Finset.sum_le_sum fun i _ => (k i).1 h,
    fun h => Finset.sum_le_sum fun i _ => (k i).2 h⟩

end JointLift

#print axioms JointLift.powSum_scale
#print axioms JointLift.trace_average
#print axioms JointLift.trace_mix
#print axioms JointLift.powSum_mix
