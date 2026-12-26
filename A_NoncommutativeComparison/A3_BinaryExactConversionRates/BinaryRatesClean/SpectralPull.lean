import BridgeAudit

noncomputable section
namespace RegularBridge
open Matrix QuantumCommon QCert Real WindowBridge
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1300000

variable {I F V U : Type} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
    [Fintype V] [Fintype U] {R : V → Sq I} {P : U → Sq F} {x : V → ℝ} {z : U → ℝ}

theorem expo_left (r : ProjectionFamily R) (x : V → ℝ) (s : ℝ) (i : V) :
    R i * expo R x s = exp (s*x i) • R i := by
  classical
  rw [expo,binEval,Matrix.mul_sum,Finset.sum_eq_single i,Matrix.mul_smul,r.idem]
  · intro j _ ne
    rw [Matrix.mul_smul,r.orth i j ne.symm,smul_zero]
  · simp

theorem expo_right (r : ProjectionFamily R) (x : V → ℝ) (s : ℝ) (i : V) :
    expo R x s * R i = exp (s*x i) • R i := by
  classical
  rw [expo,binEval,Matrix.sum_mul,Finset.sum_eq_single i,Matrix.smul_mul,r.idem]
  · intro j _ ne
    rw [Matrix.smul_mul,r.orth j i ne,smul_zero]
  · simp

theorem pull_iff (r : ProjectionFamily R) (p : ProjectionFamily P) (W : Matrix I F ℂ)
    (x : V → ℝ) (z : U → ℝ) (s b : ℝ) :
    W * expo P z s = exp (s*b) • (expo R x s * W) ↔
    ∀ i j, exp (s*z j) • (R i * W * P j) = exp (s*(b+x i)) • (R i * W * P j) := by
  have e (i : V) (j : U) :
      R i * (W * expo P z s) * P j = exp (s*z j) • (R i * W * P j) := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc _ (expo P z s),expo_right p,Matrix.mul_smul]
  have f (i : V) (j : U) :
      R i * (exp (s*b) • (expo R x s * W)) * P j =
        exp (s*(b+x i)) • (R i * W * P j) := by
    rw [Matrix.mul_smul,← Matrix.mul_assoc,expo_left r,Matrix.smul_mul,Matrix.smul_mul,
      Matrix.smul_mul,smul_smul,← exp_add,← mul_add]
  constructor
  · intro a i j
    rw [← e,← f,a]
  · intro a
    have k (i : V) (j : U) := (e i j).trans ((a i j).trans (f i j).symm)
    have k' (i : V) := Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => k i j
    simp only [← Matrix.mul_sum,p.total,Matrix.mul_one] at k'
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => k' i
    simpa only [← Matrix.sum_mul,r.total,Matrix.one_mul] using h

theorem spectral_pull (r : ProjectionFamily R) (p : ProjectionFamily P)
    {h b : ℝ} (hp : 0 < h) {W : Matrix I F ℂ}
    (e : W * expo P z h = exp (h*b) • (expo R x h * W)) (s : ℝ) :
    W * expo P z s = exp (s*b) • (expo R x s * W) := by
  rw [pull_iff r p] at e ⊢
  intro i j
  by_cases hz : R i * W * P j = 0
  · rw [hz,smul_zero,smul_zero]
  have a := sub_eq_zero.mpr (e i j)
  rw [← sub_smul,smul_eq_zero] at a
  have he := exp_injective (sub_eq_zero.mp (a.resolve_right hz))
  rw [mul_left_cancel₀ hp.ne' he]

theorem spectral_pull_sum {D : Type} [Fintype D] (r : ProjectionFamily R) (p : ProjectionFamily P)
    {h : ℝ} (hp : 0 < h) {b : D → ℝ} {W : D → Matrix I F ℂ}
    (hw : ∑ j, (W j)ᴴ * W j = 1)
    (e : ∀ j, W j * expo P z h = exp (h*b j) • (expo R x h * W j)) (s : ℝ) :
    expo P z s = ∑ j, exp (s*b j) • ((W j)ᴴ * expo R x s * W j) := by
  calc
    _ = (∑ j, (W j)ᴴ * W j) * expo P z s := by rw [hw,Matrix.one_mul]
    _ = _ := by
      rw [Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_assoc,spectral_pull r p hp (e j),Matrix.mul_smul,Matrix.mul_assoc]

end RegularBridge
#print axioms RegularBridge.expo_left
#print axioms RegularBridge.expo_right
#print axioms RegularBridge.pull_iff
#print axioms RegularBridge.spectral_pull
#print axioms RegularBridge.spectral_pull_sum
