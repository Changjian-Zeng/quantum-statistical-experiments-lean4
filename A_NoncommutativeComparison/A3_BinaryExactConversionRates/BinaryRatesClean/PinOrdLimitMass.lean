import PinOrdLimitWindow

noncomputable section
namespace PinOrd
open Matrix QuantumCommon QCert MeasureTheory Topology Filter Set
open scoped Matrix.Norms.Frobenius ComplexConjugate
set_option maxHeartbeats 1800000

open scoped MatrixOrder ComplexOrder
open ArcOrder
variable {I : Type} [Fintype I] [DecidableEq I]
    {P Q A E L H : Sq I} {l u v : ℝ}

theorem Projector.compress (q : Projector Q) (p : P.PosSemidef) (c : Commute P Q) :
    P*Q ≤ P := by
  have k := p.mul_mul_conjTranspose_same (1-Q)
  rw [conjTranspose_sub,conjTranspose_one,q.hermitian.eq,Matrix.sub_mul,Matrix.one_mul,
    c.symm.eq,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.mul_assoc P,
    q.square,sub_self,sub_zero] at k
  exact Matrix.le_iff.mpr k

theorem Window.dimension (q : Window A Q l u) (p : A.PosSemidef) :
    l * Q.trace.re ≤ A.trace.re := by
  have z := (trace_order q.lower).trans (q.toProjector.trace_bound p)
  rwa [Matrix.trace_smul,Complex.smul_re,smul_eq_mul] at z

theorem Window.capped (q : Window A Q l u) (a : P ≤ A) (h : 0 ≤ u) :
    Q * P * Q ≤ u • (1 : Sq I) := by
  have z := (Matrix.le_iff.mp a).mul_mul_conjTranspose_same Q
  rw [q.hermitian.eq,Matrix.mul_sub,Matrix.sub_mul,(q.center A (.refl _)).symm.eq,
    Matrix.mul_assoc A,q.square] at z
  exact (Matrix.le_iff.mpr z).trans (q.upper.trans (smul_le_smul_of_nonneg_left q.bound h))

omit [DecidableEq I] in
theorem Window.slice (e : Window P E l u) (h : H.PosSemidef) :
    (P * E * H).trace.re ≤ u * (E * H).trace.re := by
  have z := mul_trace_mono h e.upper
  rwa [Matrix.trace_mul_comm H,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_mul_comm H,
    Complex.smul_re,smul_eq_mul] at z

theorem Window.low (e : Window P E l u) (a : P.PosSemidef) (t : P ≤ A)
    (c : Commute A P) (j : Projector L) (d : ∀ B, Commute B A → Commute B L)
    (b : A*L ≤ (l/2) • L) (hl : 0 < l) :
    (P * E * L).trace.re ≤ 0 := by
  have el := d E (e.center A c).symm
  have k := e.toProjector.product j el
  have r := e.lower.trans ((e.toProjector.compress a (e.center P (.refl _))).trans t)
  have z := mul_trace_mono k.pos r
  rw [Matrix.mul_smul,Matrix.mul_assoc E,el.symm.eq,← Matrix.mul_assoc,e.square,
    Matrix.trace_smul,Complex.smul_re,smul_eq_mul,Matrix.mul_assoc E,
    (d A (.refl _)).symm.eq] at z
  have y := mul_trace_mono e.pos b
  rw [Matrix.mul_smul,Matrix.trace_smul,Complex.smul_re,smul_eq_mul] at y
  have u0 : (E*L).trace.re = 0 := by
    have w := (Complex.nonneg_iff.mp k.pos.trace_nonneg).1
    nlinarith
  simpa only [u0,mul_zero] using e.slice j.pos

theorem Window.cover (e : Window P E l u) (a : P.PosSemidef) (t : P ≤ A) (p : A.PosSemidef)
    (c : Commute A P) (hl : 0 < l) (hu : 0 ≤ u) (hv : l/2 ≤ v) :
    ∃ Q : Sq I, Window A Q (l/2) v ∧
      (P*E).trace.re - u/v * A.trace.re ≤ (P*(Q*E)).trace.re := by
  obtain ⟨Q,L,H,q,j,k,d,b,r,f⟩ := window_split p.isHermitian hv
  refine ⟨Q,q,?_⟩
  have uq := q.center P c.symm
  have eq := e.center Q uq.symm
  have x := e.low a t c j d b hl
  have m := (trace_order r).trans (k.trace_bound p)
  rw [Matrix.trace_smul,Complex.smul_re,smul_eq_mul] at m
  have h := e.slice k.pos
  rw [Matrix.trace_mul_comm E H] at h
  have y : (P*E*H).trace.re ≤ u/v * A.trace.re := by
    have vp : 0 < v := by linarith
    have s := h.trans (mul_le_mul_of_nonneg_left (e.toProjector.trace_bound k.pos) hu)
    refine s.trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ vp,mul_assoc, mul_comm _ v]
    exact mul_le_mul_of_nonneg_left m hu
  have z := congrArg (fun R : Sq I => (P*E*R).trace.re) f
  rw [Matrix.mul_add,Matrix.mul_add,Matrix.mul_one,Matrix.trace_add,Matrix.trace_add,
    Complex.add_re,Complex.add_re,Matrix.mul_assoc P E Q,eq.symm.eq] at z
  linarith

end PinOrd
#print axioms PinOrd.Projector.compress
#print axioms PinOrd.Window.dimension
#print axioms PinOrd.Window.capped
#print axioms PinOrd.Window.slice
#print axioms PinOrd.Window.low
#print axioms PinOrd.Window.cover
