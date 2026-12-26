import MatrixPeak

noncomputable section
namespace PeakForms
open JointGrid SingleSign CongruentForms RegularBridge WindowBridge Matrix QuantumCommon QCert Real BlockDiagMemory
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {I J L : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {D : ℝ} {M : ∀ X : Packet L, Sq X.D}

theorem mass_exponential {P : J → Sq I} (p : ProjectionFamily P) (x : J → ℝ) (s : ℝ) :
    massPower (expo P x 1) s = expo P x s := by
  rw [expo,expo,mass_power p (fun _ => exp_pos _)]
  congr 1
  funext i
  rw [one_mul,rpow_def_of_pos (exp_pos _),log_exp,mul_comm]

theorem mass_tensor {A : Sq I} (ha : A.PosDef) (s : ℝ) (n : ℕ) :
    massPower (tensorPowerMat A n) s = tensorPowerMat (massPower A s) n := by
  obtain ⟨P,x,p,hx,e⟩ := mass_spectrum ha
  have a : expo P (fun i => log (x i)) 1 = A := by
    simpa only [expo,one_mul,exp_log (hx _)] using e
  rw [← a,← expo_tensor,mass_exponential (projection_tensor p n),mass_exponential p]
  exact expo_tensor P (fun i => log (x i)) s n

theorem mass_trace_tensor {A : Sq I} (ha : A.PosDef) (s : ℝ) (n : ℕ) :
    (massPower (tensorPowerMat A n) s).trace.re = (massPower A s).trace.re ^ n := by
  have pos : (massPower A s).PosSemidef := by
    obtain ⟨P,x,p,hx,e⟩ := mass_spectrum ha
    rw [← e,mass_power p hx]
    exact Matrix.posSemidef_sum _ fun i _ =>
      (atAngle_proj_pos (p.herm i) (p.idem i)).smul (rpow_nonneg (hx i).le _)
  have hv : (massPower A s).trace = ((massPower A s).trace.re : ℂ) :=
    Complex.ext rfl (Complex.nonneg_iff.mp pos.trace_nonneg).2.symm
  rw [mass_tensor ha,tensorPowerMat_trace,hv,← Complex.ofReal_pow,Complex.ofReal_re,
    Complex.ofReal_re]

theorem trace_tensor (_hd : 0 < D) (hp : ∀ X, (M X).PosDef)
    (ht : ∀ (X : Packet L) (n : ℕ), M (X.tensor n) = tensorPowerMat (M X) n)
    (X : Packet L) (n : ℕ) : traceValue M D (X.tensor n) = traceValue M D X ^ n := by
  rw [traceValue,ht]
  exact mass_trace_tensor (hp X) D n

end PeakForms
#print axioms PeakForms.mass_exponential
#print axioms PeakForms.mass_tensor
#print axioms PeakForms.mass_trace_tensor
#print axioms PeakForms.trace_tensor