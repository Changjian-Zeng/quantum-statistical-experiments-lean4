import JointGauge
noncomputable section
namespace JointGrid
open RegularBridge
open WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 3000000

variable {D O F I J K : Type} [Fintype D] [DecidableEq D] [Fintype O] [DecidableEq O]
    [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] {s t u : ℝ} {X : Sq D} {Y : Sq O} {B : Sq F}
    {Φ : CPTPMap D O} {Ψ : CPTPMap O F}

def Point (Φ : CPTPMap D O) (X : Sq D) (Y : Sq O) (s t : ℝ) : Prop :=
  ∀ T : Sq D, T.PosSemidef →
    Signed s (exp (-s*t) * gauge s (Y * Φ.apply T * Yᴴ)) (gauge s (X*T*Xᴴ))

theorem Point.trans (a : Point Φ X Y s t) (b : Point Ψ Y B s u) :
    Point (Ψ.comp Φ) X B s (t+u) := by
  intro T h
  rw [CPTPMap.comp_apply,mul_add,exp_add,mul_assoc]
  exact ((b _ (Φ.apply_posSemidef h)).scale (exp_pos _).le).trans (a _ h)

theorem Point.mono (a : Point Φ X Y s t) (le : t ≤ u) : Point Φ X Y s u := by
  intro T h
  have hp := gauge_nonneg ((Φ.apply_posSemidef h).mul_mul_conjTranspose_same Y) s
  refine Signed.trans ?_ (a _ h)
  exact ⟨fun p => mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left le (by linarith : -s ≤ 0))) hp,fun p =>
      mul_le_mul_of_nonneg_right (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left le (by linarith : 0 ≤ -s))) hp⟩

theorem Point.congr (a : Point Φ X Y s t) {Γ : CPTPMap D O} (eq : ∀ T, Φ.apply T = Γ.apply T) :
    Point Γ X Y s t := by
  intro T h
  rw [← eq]
  exact a _ h

omit [DecidableEq I] in
theorem trace_eq_size {A : I → Sq I} (ht : ∀ i, (A i).trace.re = 1) (x : I → ℝ) (s : ℝ) :
    traceSize A x s = momentSize x s := by
  rw [traceSize,eval_unit_trace ht,momentSize]

theorem point_grid {g : ℝ} {N : ℕ} :
    Point Φ X Y s (g/4*N) ↔ GridEstimate Φ X Y N g s := by
  constructor
  · intro h T tp R r A a rp rt hr ap at' ha e f
    have c := h T tp
    rw [← e,← f,gauge_eval rp rt hr,gauge_eval ap at' ha] at c
    rwa [trace_eq_size at']
  · intro h T tp
    obtain ⟨R,r,rp,rt,hr,e⟩ := unit_spectrum (tp.mul_mul_conjTranspose_same X)
    obtain ⟨A,a,ap,at',ha,f⟩ := unit_spectrum ((Φ.apply_posSemidef tp).mul_mul_conjTranspose_same Y)
    have c := h T tp R r A a rp rt hr ap at' ha e f
    rw [trace_eq_size at'] at c
    rwa [← e,← f,gauge_eval rp rt hr,gauge_eval ap at' ha]

end JointGrid
#print axioms JointGrid.Point
#print axioms JointGrid.Point.trans
#print axioms JointGrid.Point.mono
#print axioms JointGrid.Point.congr
#print axioms JointGrid.trace_eq_size
#print axioms JointGrid.point_grid
