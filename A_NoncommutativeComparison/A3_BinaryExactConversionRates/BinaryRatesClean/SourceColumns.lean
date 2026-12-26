import CentralControl

noncomputable section
namespace RegularBridge
open WindowBridge Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerResolvent
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {I F H O U Z D : Type} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
    [Fintype H] [DecidableEq H] [Fintype O] [DecidableEq O] [Fintype U] [Fintype Z] [Fintype D]
    {R : U → Sq H} {Q : Z → Sq O} {x : U → ℝ} {y : Z → ℝ} {A : Sq H} {B : Sq O}
    {N : ℕ} {L : ℝ}

omit [DecidableEq H] in
theorem log_expo (a : AtSpectrum A x R) :
    expo R (fun i => log (x i)) 1 = A := by
  simpa only [expo,binEval,one_mul,fun i => exp_log (a.pos i),Complex.coe_smul] using a.expand

omit [Fintype H] [DecidableEq H] in
theorem log_label (R : U → Sq H) (x : U → ℝ) (s : ℝ) :
    expo R (label x 0) s = expo R (fun i => log (x i)) (-s) := by
  simp only [label,sub_zero,expo,neg_mul,mul_neg]

omit [Fintype I] [DecidableEq I] [DecidableEq H] in
theorem expo_effect (J : Matrix H I ℂ) (R : U → Sq H) (x : U → ℝ) (s : ℝ) :
    expo (effect J R) x s = Jᴴ * expo R x s * J := by
  simp only [expo,binEval,effect,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]

omit [Fintype I] [DecidableEq I] [DecidableEq H] in
theorem expo_effect_tensor (J : Matrix H I ℂ) (R : U → Sq H) (x : U → ℝ) (s : ℝ) (N : ℕ) :
    tensorPowerMat (expo (effect J R) x s) N =
      (rect J N)ᴴ * tensorPowerMat (expo R x s) N * rect J N := by
  rw [expo_effect,rect_star]
  change rect (Jᴴ * expo R x s * J) N = rect Jᴴ N * rect (expo R x s) N * rect J N
  rw [rect_mul,rect_mul]

theorem column_intertwine (a : AtSpectrum A x R) (q : AtSpectrum B y Q)
    (rt : ∑ i, R i = 1) (qt : ∑ i, Q i = 1)
    {b : ℝ} {V : Matrix (Fin N → H) O ℂ}
    (e : V * B = exp (-b) • (tensorPowerMat A N * V)) (s : ℝ) :
    V * expo Q (label y 0) s = exp (s*b) • (tensorPowerMat (expo R (label x 0) s) N * V) := by
  have rp : ProjectionFamily R := ⟨a.herm,a.idem,a.orth,rt⟩
  have qp : ProjectionFamily Q := ⟨q.herm,q.idem,q.orth,qt⟩
  have k : V * expo Q (fun j => log (y j)) 1 = exp (1*(-b)) •
      (expo (fun f : Fin N → U => jdInitialWord (fun j => R (f j)))
        (fun f => ∑ j, log (x (f j))) 1 * V) := by
    rw [expo_tensor R (fun j => log (x j)),log_expo a,log_expo q,one_mul]
    exact e
  have h := spectral_pull (projection_tensor rp N) qp one_pos k (-s)
  rw [expo_tensor R (fun j => log (x j)),neg_mul_neg] at h
  rw [log_label, log_label]
  exact h

theorem source_columns (a : AtSpectrum A x R) (q : AtSpectrum B y Q)
    (rt : ∑ i, R i = 1) (qt : ∑ i, Q i = 1)
    (hx : ∀ i, label x 0 i ∈ Set.Icc 0 L)
    {J : Matrix H I ℂ} {T : Matrix O F ℂ} (hj : Jᴴ*J = 1)
    {V : D → Matrix (Fin N → H) O ℂ} {W : D → Matrix (Fin N → I) F ℂ} {b : D → ℝ}
    (hw : ∑ j, (W j)ᴴ * W j = 1)
    (e : ∀ j, V j * B = exp (-b j) • (tensorPowerMat A N * V j))
    (f : ∀ j, V j * T = rect J N * W j)
    (g : ∀ j, W j * Tᴴ = (rect J N)ᴴ * V j) :
    RegularSource (effect T Q) (label y 0) N L := by
  refine ⟨I,U,D,inferInstance,inferInstance,inferInstance,inferInstance,effect J R,
    label x 0,W,b,effect_pos a J,effect_sum rt hj,hx,hw,?_⟩
  intro j s
  rw [expo_effect,expo_effect_tensor,← Matrix.mul_assoc,← Matrix.mul_assoc,g,
    Matrix.mul_assoc _ (V j),column_intertwine a q rt qt (e j),Matrix.mul_smul,Matrix.smul_mul]
  simp only [Matrix.mul_assoc,f]

end RegularBridge
#print axioms RegularBridge.log_expo
#print axioms RegularBridge.log_label
#print axioms RegularBridge.expo_effect
#print axioms RegularBridge.expo_effect_tensor
#print axioms RegularBridge.column_intertwine
#print axioms RegularBridge.source_columns
