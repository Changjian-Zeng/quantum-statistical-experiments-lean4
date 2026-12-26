import QuantumDivergenceIdentification.Operators

noncomputable section
namespace QuantumDivergenceIdentification
open DivergenceBarycenter NestOrder Set
open scoped ENNReal

open Matrix QuantumCommon QCert BlockDiagMemory NestTensor
open scoped Kronecker MatrixOrder ComplexOrder

open JointGrid WordFixed CongruentForms CircleRead ArcOrder RegularBridge WindowBridge PeakForms Real
set_option maxHeartbeats 2000000

def evaluate (a : Operator) (q : ℝ) (x : Frame) :=
  (massPower (a.val x) q).trace.re

theorem eval_pos (a : Operator) (q : ℝ) (x : Frame) [Nonempty x.D] : 0 < evaluate a q x := by
  have h : (massPower (a.val x) q).PosDef := by simpa using (PinRev.mass_angle (a.pos x) (-q)).2
  exact (Complex.pos_iff.mp h.trace_pos).1

theorem eval_iso (a : Operator) (q : ℝ) {x y : Frame} (h : Iso x y) :
    evaluate a q x = evaluate a q y := by
  obtain ⟨U,h₁,h₂,e⟩ := h
  have g : a.val x * U = U * a.val y := by
    simpa using a.link x y U 0 (by simpa using e)
  have l := mass_intertwine (a.pos y).posSemidef (a.pos x).posSemidef g.symm q
  have t := Matrix.trace_mul_comm Uᴴ (U * massPower (a.val y) q)
  rw [← Matrix.mul_assoc,h₁,Matrix.one_mul,l,Matrix.mul_assoc,h₂,Matrix.mul_one] at t
  exact congrArg Complex.re t.symm

theorem eval_prod (a : Operator) (q : ℝ) (x y : Frame) :
    evaluate a q (x.prod y) = evaluate a q x * evaluate a q y := by
  have pos : (massPower (a.val x) q).PosDef := by
    simpa using (PinRev.mass_angle (a.pos x) (-q)).2
  have im := (Complex.nonneg_iff.mp pos.posSemidef.trace_nonneg).2
  unfold evaluate
  rw [a.prod]
  change (massPower (a.val x ⊗ₖ a.val y) q).trace.re = _
  rw [PinRev.mass_product (a.pos x) (a.pos y),trace_kronecker,Complex.mul_re,← im,zero_mul,sub_zero]

theorem eval_sum (a : Operator) (q : ℝ) (x y : Frame) :
    evaluate a q (x.sum y) = evaluate a q x + evaluate a q y := by
  unfold evaluate
  rw [a.sum]
  change (massPower (fromBlocks (a.val x) 0 0 (a.val y)) q).trace.re = _
  rw [power_direct_sum (a.pos x) (a.pos y)]
  exact congrArg Complex.re (blk_trace _ _)

theorem eval_scale (a : Operator) {q : ℝ} (e : a.weight * q = 1)
    (x : Frame) {c : ℝ} (hc : 0 < c) :
    evaluate a q (x.scaled (log c)) = c * evaluate a q x := by
  have r := a.link (x.scaled (log c)) x (1 : Sq x.D) (log c)
    (fun i t => by change (exp (-t*log c) • x.val i t) * (1 : Sq x.D) = exp (-t*log c) • ((1 : Sq x.D) * x.val i t); simp)
  change (show Sq x.D from a.val (x.scaled (log c))) * (1 : Sq x.D) =
    exp (a.weight * log c) • ((1 : Sq x.D) * a.val x) at r
  have h : (show Sq x.D from a.val (x.scaled (log c))) = exp (a.weight * log c) • a.val x := by
    exact (Matrix.mul_one (show Sq x.D from a.val (x.scaled (log c)))).symm.trans
      (r.trans (by rw [Matrix.one_mul]))
  change (massPower (show Sq x.D from a.val (x.scaled (log c))) q).trace.re = _
  rw [h,mass_rescale (a.pos x).posSemidef q (exp_pos _).le,← exp_mul,
    mul_right_comm,e,one_mul,exp_log hc,trace_smul,Complex.smul_re]
  rfl

theorem eval_flag (a : Operator) {q : ℝ} (e : a.weight * q = 1)
    (x y : Frame) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    evaluate a q ((x.scaled (log c)).sum (y.scaled (log d))) =
      c * evaluate a q x + d * evaluate a q y := by
  rw [eval_sum,eval_scale a e _ hc,eval_scale a e _ hd]

end QuantumDivergenceIdentification
