import TestTransfer

noncomputable section
namespace RegularBridge
open WindowBridge Matrix QuantumCommon QCert Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000

variable {I F D T J : Type} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
    [Fintype D] [Fintype T] [Fintype J] {R : D → Sq I} {P : T → Sq F}
    {a m : D → ℝ} {x : T → ℝ} {W : J → Matrix I F ℂ} {s : ℝ}

theorem eval_pair (r : ProjectionFamily R) (f : D → ℝ) (i : D) :
    R i * binEval R f = f i • R i ∧ binEval R f * R i = f i • R i := by
  classical
  constructor
  · rw [binEval,Matrix.mul_sum,Finset.sum_eq_single i,Matrix.mul_smul,r.idem]
    · intro j _ ne
      rw [Matrix.mul_smul,r.orth i j ne.symm,smul_zero]
    · simp
  · rw [binEval,Matrix.sum_mul,Finset.sum_eq_single i,Matrix.smul_mul,r.idem]
    · intro j _ ne
      rw [Matrix.smul_mul,r.orth j i ne,smul_zero]
    · simp

theorem eval_intertwine (r : ProjectionFamily R) (p : ProjectionFamily P)
    {B : Matrix I F ℂ} (inter : B * binEval P x = binEval R a * B)
    (f : ℝ → ℝ) : B * binEval P (fun k => f (x k)) =
      binEval R (fun i => f (a i)) * B := by
  have l (u : T → ℝ) (i : D) (k : T) :
      R i * (B * binEval P u) * P k = u k • (R i * B * P k) := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc _ (binEval P u),(eval_pair p u k).2,Matrix.mul_smul]
  have g (u : D → ℝ) (i : D) (k : T) :
      R i * (binEval R u * B) * P k = u i • (R i * B * P k) := by
    rw [← Matrix.mul_assoc,(eval_pair r u i).1,Matrix.smul_mul,Matrix.smul_mul]
  have e (i : D) (k : T) : R i * (B * binEval P (fun j => f (x j))) * P k =
      R i * (binEval R (fun j => f (a j)) * B) * P k := by
    rw [l,g]
    by_cases hz : R i * B * P k = 0
    · rw [hz,smul_zero,smul_zero]
    have d := sub_eq_zero.mpr ((l x i k).symm.trans (by rw [inter,g]))
    rw [← sub_smul,smul_eq_zero] at d
    rw [sub_eq_zero.mp (d.resolve_right hz)]
  have e' (i : D) := Finset.sum_congr (s₁ := Finset.univ) rfl fun k _ => e i k
  simp only [← Matrix.mul_sum,p.total,Matrix.mul_one] at e'
  have t := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => e' i
  simpa only [← Matrix.sum_mul,r.total,Matrix.one_mul] using t

omit [DecidableEq I] in
theorem eval_unit_trace (rt : ∀ i, (R i).trace.re = 1) (u : D → ℝ) :
    (binEval R u).trace.re = ∑ i, u i := by
  simp only [binEval,Matrix.trace_sum,Complex.re_sum,Matrix.trace_smul,Complex.smul_re,
    smul_eq_mul,rt,mul_one]

theorem eval_mass (r : ProjectionFamily R) (p : ProjectionFamily P)
    (rt : ∀ i, (R i).trace.re = 1) (pt : ∀ k, (P k).trace.re = 1)
    (hw : ∑ j, (W j)ᴴ * W j = 1) (wm : ∑ j, W j * (W j)ᴴ = binEval R m)
    (inter : ∀ j, W j * binEval P x = binEval R a * W j) (f : ℝ → ℝ) :
    (∑ k, f (x k)) = ∑ i, f (a i) * m i := by
  have e (j : J) :
      ((W j)ᴴ * W j * binEval P (fun k => f (x k))).trace =
      (binEval R (fun i => f (a i)) * (W j * (W j)ᴴ)).trace := by
    rw [Matrix.mul_assoc,eval_intertwine r p (inter j),Matrix.trace_mul_comm,Matrix.mul_assoc]
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => e j
  rw [← Matrix.trace_sum,← Matrix.trace_sum,← Matrix.sum_mul,← Matrix.mul_sum,hw,wm,
    Matrix.one_mul,spectral_mul r] at eq
  rw [← eval_unit_trace pt (fun k => f (x k)),eq,eval_unit_trace rt]

theorem regular_transport (hu : s < 1) (hm : ∀ i, 0 < m i) (ha : ∀ i, 0 ≤ a i)
    (r : ProjectionFamily R) (p : ProjectionFamily P)
    (rt : ∀ i, (R i).trace.re = 1) (pt : ∀ k, (P k).trace.re = 1)
    (hw : ∑ j, (W j)ᴴ * W j = 1) (wm : ∑ j, W j * (W j)ᴴ = binEval R m)
    (inter : ∀ j, W j * binEval P x = binEval R (fun i => (m i)^(s-1)*a i) * W j) :
    momentSize a s = momentSize x s := by
  have e := eval_mass r p rt pt hw wm inter (fun t => t ^ ((1-s)⁻¹))
  have k (i : D) : ((m i) ^ (s-1) * a i) ^ ((1-s)⁻¹) * m i = (a i)^((1-s)⁻¹) := by
    have u := sub_pos.mpr hu
    rw [mul_rpow (rpow_nonneg (hm i).le _) (ha i),← rpow_mul (hm i).le,
      show (s-1)*(1-s)⁻¹ = -1 by field_simp; ring, rpow_neg_one]
    have := hm i
    field_simp
  simp only [k] at e
  rw [momentSize,momentSize,e]

end RegularBridge
#print axioms RegularBridge.eval_pair
#print axioms RegularBridge.eval_intertwine
#print axioms RegularBridge.eval_unit_trace
#print axioms RegularBridge.eval_mass
#print axioms RegularBridge.regular_transport
