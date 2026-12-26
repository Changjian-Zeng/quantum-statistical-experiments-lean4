import MatrixPeak

noncomputable section
namespace PeakForms
open JointGrid SingleSign CongruentForms RegularBridge WindowBridge Matrix QuantumCommon QCert Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {L : Type} {D : ℝ} {M : ∀ X : Packet L, Sq X.D}

theorem trace_pos (_hd : 0 < D) (hp : ∀ X, (M X).PosDef) (X : Packet L)
    (ne : Nonempty X.D) : 0 < traceValue M D X := by
  obtain ⟨P,x,_,p,t,hx,_,e,_⟩ := joint_spectrum (hp X) (hp X).posSemidef rfl
  rw [traceValue_eval p t (fun i => (hx i).le) e]
  exact Finset.sum_pos (fun i _ => rpow_pos_of_pos (hx i) _) Finset.univ_nonempty

theorem trace_empty (M : ∀ X : Packet L, Sq X.D) (D : ℝ) (X : Packet L) [IsEmpty X.D] :
    traceValue M D X = 0 := by
  simp [traceValue,Matrix.trace]

theorem mass_rescale {I : Type} [Fintype I] [DecidableEq I] {H : Sq I}
    (h : H.PosSemidef) (D : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    massPower (t • H) D = t^D • massPower H D := by
  obtain ⟨P,x,p,_,hx,e⟩ := unit_spectrum h
  have act : t • binEval P x = binEval P (fun i => t*x i) := by
    simp only [binEval,Finset.smul_sum,mul_smul]
  rw [← e,act,mass_eval p (fun i => mul_nonneg ht (hx i)),mass_eval p hx]
  simp only [binEval,Real.mul_rpow ht (hx _),Finset.smul_sum,mul_smul]

theorem trace_scale (_hd : 0 < D) (hp : ∀ X, (M X).PosDef)
    (hs : ∀ (X : Packet L) {t : ℝ} (ht : 0<t),
      M (packetOf (fun i => t • X.val i) (fun i => (X.hp i).smul ht)) = t • M X)
    (X : Packet L) {t : ℝ} (ht : 0 < t) :
    traceValue M D (packetOf (fun i => t • X.val i) (fun i => (X.hp i).smul ht)) =
      t ^ D * traceValue M D X := by
  rw [traceValue,traceValue,hs X ht]
  change (massPower (t • M X) D).trace.re = _
  rw [mass_rescale (hp X).posSemidef D ht.le,Matrix.trace_smul,Complex.smul_re,smul_eq_mul]

end PeakForms
#print axioms PeakForms.trace_pos
#print axioms PeakForms.trace_empty
#print axioms PeakForms.mass_rescale
#print axioms PeakForms.trace_scale
