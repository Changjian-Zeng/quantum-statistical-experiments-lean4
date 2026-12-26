import FrameResidual

noncomputable section
namespace MultipleDecisions
open Matrix Real
variable {H : Type} [Fintype H] {T S P Q : Matrix H H ℂ}

theorem FrameProjection.cross (t : FrameProjection T) (s : FrameProjection S) :
    (T * S).trace.re = ∑ i, ∑ j, ‖(T * S) i j‖ ^ 2 := by
  rw [← frame_hs_sum,conjTranspose_mul,t.hermitian.eq,s.hermitian.eq,← Matrix.mul_assoc,
    Matrix.mul_assoc S T T,t.square,trace_mul_comm (S*T) S,← Matrix.mul_assoc,s.square,
    trace_mul_comm S T]

theorem FrameProjection.cross_nonneg (t : FrameProjection T) (s : FrameProjection S) :
    0 ≤ (T * S).trace.re := by
  rw [t.cross s]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem residual_cross_split (T S P Q : Matrix H H ℂ) :
    (T * S).trace.re =
      ((T-P) * (S-Q)).trace.re + (P * (S-Q)).trace.re +
      ((T-P) * Q).trace.re + (P * Q).trace.re := by
  simp only [Matrix.sub_mul,Matrix.mul_sub,trace_sub,Complex.sub_re]
  ring

theorem residual_cross_loss (r : FrameResidual T P) (s : FrameResidual S Q) :
    0 ≤ (T*S).trace.re - ((T-P)*(S-Q)).trace.re ∧
    (T*S).trace.re - ((T-P)*(S-Q)).trace.re ≤ (P*S).trace.re + (T*Q).trace.re := by
  have a := r.common.cross_nonneg s.common
  constructor
  · have b := r.common.cross_nonneg s.projection
    have c := r.projection.cross_nonneg s.common
    linarith only [a,b,c,residual_cross_split T S P Q]
  · simp only [Matrix.sub_mul,Matrix.mul_sub,trace_sub,Complex.sub_re]
    linarith only [a]

theorem residual_cross_contraction (r : FrameResidual T P) (s : FrameResidual S Q) :
    (∑ i, ∑ j, ‖((T-P)*(S-Q)) i j‖^2) ≤ ∑ i, ∑ j, ‖(T*S) i j‖^2 := by
  rw [← r.projection.cross s.projection,← r.retained.cross s.retained]
  exact sub_nonneg.mp (residual_cross_loss r s).1

theorem residual_subspace_cross (r : FrameResidual T P) (s : FrameProjection S) :
    (P*S).trace.re ≤ (T*S).trace.re ∧ ((T-P)*S).trace.re ≤ (T*S).trace.re := by
  have m := r.projection.cross_nonneg s
  rw [Matrix.sub_mul,trace_sub,Complex.sub_re] at m ⊢
  exact ⟨sub_nonneg.mp m,sub_le_self _ (r.common.cross_nonneg s)⟩

variable {I J : Type} {K : I → Type} {L : J → Type}
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [∀ i, Fintype (K i)] [∀ j, Fintype (L j)]
  {U : ∀ i, Matrix H (K i) ℂ} {W : ∀ j, Matrix H (L j) ℂ}

theorem residual_block_cross (s : FrameProjection S)
    (d : (∑ i, ∑ j, ‖(P - ∑ k, frameBlock U k) i j‖ ^ 2) ≤ blockCross U) :
    (P*S).trace.re ≤ (∑ k, (frameBlock U k * S).trace.re) +
      √S.trace.re * √(blockCross U) := by
  let D := P - ∑ k, frameBlock U k
  have u := frame_trace_cauchy S D
  rw [s.hermitian.eq,s.square,frame_hs_sum,trace_mul_comm S D] at u
  have v : (D*S).trace.re ≤ √S.trace.re * √(blockCross U) :=
    (Complex.re_le_norm _).trans (u.trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt d) (Real.sqrt_nonneg _)))
  unfold D at v
  rw [Matrix.sub_mul,Matrix.sum_mul,trace_sub,trace_sum,Complex.sub_re,Complex.re_sum] at v
  exact (sub_le_iff_le_add'.mp v)

theorem residual_two_sided (r : FrameResidual T P) (s : FrameResidual S Q)
    (d : (∑ i, ∑ j, ‖(P - ∑ k, frameBlock U k) i j‖ ^ 2) ≤ blockCross U)
    (e : (∑ i, ∑ j, ‖(Q - ∑ k, frameBlock W k) i j‖ ^ 2) ≤ blockCross W) :
    (T*S).trace.re - ((T-P)*(S-Q)).trace.re ≤
      ((∑ k, (frameBlock U k * S).trace.re) + √S.trace.re * √(blockCross U)) +
      ((∑ k, (frameBlock W k * T).trace.re) + √T.trace.re * √(blockCross W)) := by
  apply (residual_cross_loss r s).2.trans
  rw [trace_mul_comm T Q]
  exact add_le_add (residual_block_cross s.retained d) (residual_block_cross r.retained e)

end MultipleDecisions
