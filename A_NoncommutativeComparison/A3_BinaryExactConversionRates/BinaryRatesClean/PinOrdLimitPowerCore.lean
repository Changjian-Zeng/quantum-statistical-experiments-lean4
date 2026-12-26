import PinOrdLimitPower

noncomputable section
namespace PinOrd
open Matrix QuantumCommon QCert MeasureTheory Topology Filter Set
open scoped Matrix.Norms.Frobenius ComplexConjugate
set_option maxHeartbeats 1800000

open Real RegularBridge WindowBridge ArcOrder
open scoped MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] {A : I → Sq I} {m f g : I → ℝ}
    {P J : Sq I}

theorem diag_smul (A : I → Sq I) (f : I → ℝ) (r : ℝ) :
    r • binEval A f = binEval A (fun i => r*f i) := by
  simp only [binEval,Finset.smul_sum,smul_smul]

theorem diag_const (p : ProjectionFamily A) (r : ℝ) :
    r • (1 : Sq I) = binEval A (fun _ => r) := by
  rw [binEval,← Finset.smul_sum,p.total]

theorem diag_positive (p : ProjectionFamily A) (h : ∀ i, 0 ≤ f i) :
    (binEval A f).PosSemidef :=
  Matrix.posSemidef_sum _ fun i _ => (atAngle_proj_pos (p.herm i) (p.idem i)).smul (h i)

theorem diag_compare (p : ProjectionFamily A) (h : ∀ i, f i ≤ g i) :
    binEval A f ≤ binEval A g :=
  Finset.sum_le_sum fun i _ =>
    smul_le_smul_of_nonneg_right (h i) (atAngle_proj_pos (p.herm i) (p.idem i)).nonneg

theorem diag_order (p : ProjectionFamily A) (t : ∀ i, (A i).trace.re = 1)
    (h : binEval A f ≤ binEval A g) (i : I) : f i ≤ g i := by
  have z := mul_trace_mono (atAngle_proj_pos (p.herm i) (p.idem i)) h
  rwa [(eval_pair p f i).1,(eval_pair p g i).1,Matrix.trace_smul,Matrix.trace_smul,
    Complex.smul_re,Complex.smul_re,t,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at z

theorem diag_projector (p : ProjectionFamily A) (t : ∀ i, (A i).trace.re = 1)
    (q : Projector (binEval A f)) (i : I) : f i = 0 ∨ f i = 1 := by
  have e := q.square
  rw [WindowBridge.spectral_mul p] at e
  have z := le_antisymm (diag_order p t e.le i) (diag_order p t e.ge i)
  exact mul_eq_zero.mp (show f i * (f i - 1) = 0 by linarith) |>.imp_right sub_eq_zero.mp

theorem diag_inverse (p : ProjectionFamily A) (hp : ∀ i, 0 < m i) :
    (binEval A m)⁻¹ = binEval A (fun i => (m i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [WindowBridge.spectral_mul p]
  simpa only [binEval,fun i => mul_inv_cancel₀ (hp i).ne',one_smul] using p.total

theorem power_diag (p : ProjectionFamily A) (hp : ∀ i, 0 < m i)
    (H s : ℝ) (n : ℕ) :
    scaledPower (binEval A m) H s n =
      binEval A (fun i => exp ((H*n+log (m i))*s)) := by
  rw [scaledPower,mass_power p hp,diag_smul]
  congr 1
  funext i
  rw [rpow_def_of_pos (hp i),← exp_add,add_mul]

theorem power_pos (hp : P.PosDef) (H s : ℝ) (n : ℕ) :
    (scaledPower P H s n).PosDef := by
  obtain ⟨A,m,p,t,e⟩ := mass_spectrum hp
  rw [← e,power_diag p t]
  exact JointGrid.eval_definite (fun i => (atAngle_proj_pos (p.herm i) (p.idem i)).nonneg)
    p.total (fun _ => exp_pos _)

theorem power_commute (hp : P.PosDef) (H s : ℝ) (n : ℕ) (c : Commute P J) :
    Commute (scaledPower P H s n) J := by
  unfold Commute SemiconjBy scaledPower
  rw [Matrix.mul_smul, Matrix.smul_mul,mass_commute hp c.eq]

theorem power_inverse (hp : P.PosDef) (c : Commute J P) : Commute J P⁻¹ := by
  obtain ⟨A,m,p,t,e⟩ := mass_spectrum hp
  rw [← e] at c ⊢
  rw [diag_inverse p t]
  exact eval_intertwine p p c.eq (fun x => x⁻¹)

theorem power_unit (hp : P.PosDef) (H s : ℝ) (n : ℕ) :
    scaledPower P H s n * scaledPower P H (-s) n = 1 := by
  obtain ⟨A,m,p,t,e⟩ := mass_spectrum hp
  rw [← e,power_diag p t,power_diag p t,WindowBridge.spectral_mul p]
  simpa only [binEval,← exp_add,mul_neg,add_neg_cancel,exp_zero,one_smul] using p.total

theorem power_expand (hp : P.PosDef) (H s : ℝ) (n : ℕ) :
    scaledPower P H s n * P * scaledPower P H s n =
      exp (2*H*n*s) • massPower P (1+2*s) := by
  obtain ⟨A,m,p,t,e⟩ := mass_spectrum hp
  rw [← e,power_diag p t,mass_power p t,WindowBridge.spectral_mul p,WindowBridge.spectral_mul p,
    diag_smul]
  congr 1
  funext i
  rw [rpow_def_of_pos (t i)]
  conv_lhs => lhs; rhs; rw [← exp_log (t i)]
  rw [← exp_add,← exp_add,← exp_add]
  congr 1
  ring

end PinOrd
#print axioms PinOrd.diag_smul
#print axioms PinOrd.diag_const
#print axioms PinOrd.diag_positive
#print axioms PinOrd.diag_compare
#print axioms PinOrd.diag_order
#print axioms PinOrd.diag_projector
#print axioms PinOrd.diag_inverse
#print axioms PinOrd.power_diag
#print axioms PinOrd.power_pos
#print axioms PinOrd.power_commute
#print axioms PinOrd.power_inverse
#print axioms PinOrd.power_unit
#print axioms PinOrd.power_expand
