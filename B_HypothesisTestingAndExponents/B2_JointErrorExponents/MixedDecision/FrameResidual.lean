import CommonFrame

noncomputable section
namespace MultipleDecisions
open Matrix

variable {H : Type} [Fintype H] {T S P Q A : Matrix H H ℂ}

structure FrameProjection (T : Matrix H H ℂ) : Prop where
  hermitian : T.IsHermitian
  square : T * T = T

structure FrameResidual (T P : Matrix H H ℂ) : Prop where
  retained : FrameProjection T
  common : FrameProjection P
  contained : T * P = P

theorem FrameResidual.adjoint (h : FrameResidual T P) : P * T = P := by
  have m := congrArg Matrix.conjTranspose h.contained
  rwa [conjTranspose_mul,h.common.hermitian.eq,h.retained.hermitian.eq] at m

theorem FrameResidual.projection (h : FrameResidual T P) : FrameProjection (T-P) := by
  refine ⟨h.retained.hermitian.sub h.common.hermitian,?_⟩
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,h.retained.square,h.contained,h.adjoint,
    h.common.square,sub_self,sub_zero]

theorem FrameResidual.split (h : FrameResidual T P) :
    T * (T-P) = T-P ∧ (T-P) * T = T-P ∧ (T-P) * P = 0 ∧ P * (T-P) = 0 := by
  simp [Matrix.sub_mul,Matrix.mul_sub,h.retained.square,h.contained,h.adjoint,h.common.square]

theorem residual_reduces (ht : Commute T A) (hp : Commute P A) : Commute (T-P) A :=
  ht.sub_left hp

variable {I : Type} {K : I → Type} [Fintype I] [∀ i, Fintype (K i)]
  {U : ∀ i, Matrix H (K i) ℂ}

theorem frame_residual (h : FrameSpan (joinFrame U) P) (ht : FrameProjection T)
    (hb : ∀ i, T * frameBlock U i = frameBlock U i) : FrameResidual T P := by
  refine ⟨ht,⟨h.hermitian,h.square⟩,?_⟩
  classical
  have m := frame_columns_zero (M := T-1) h
    (fun i => by rw [Matrix.sub_mul,hb,Matrix.one_mul,sub_self])
  rw [Matrix.sub_mul,Matrix.one_mul] at m
  exact sub_eq_zero.mp m

theorem frame_residual_products (h : FrameSpan (joinFrame U) P) (ht : FrameProjection T)
    (B : I → Matrix H H ℂ) (hb : ∀ i, frameBlock U i = T * B i) : FrameResidual T P :=
  frame_residual h ht (fun i => by rw [hb,← Matrix.mul_assoc,ht.square])

theorem FrameResidual.annihilates (r : FrameResidual T P) (h : FrameSpan (joinFrame U) P)
    (i : I) : (T-P) * frameBlock U i = 0 ∧ frameBlock U i * (T-P) = 0 := by
  obtain ⟨l,u⟩ := frame_fixes_block h i
  constructor
  · calc
      _ = (T-P) * (P * frameBlock U i) := by rw [l]
      _ = 0 := by rw [← Matrix.mul_assoc,r.split.2.2.1,Matrix.zero_mul]
  · calc
      _ = frameBlock U i * P * (T-P) := by rw [u]
      _ = 0 := by rw [Matrix.mul_assoc,r.split.2.2.2,Matrix.mul_zero]

theorem residual_product_zero (r : FrameResidual T P) (s : FrameResidual S Q)
    (h : FrameSpan (joinFrame U) P) (i : I) (e : frameBlock U i = T * S) :
    (T-P) * (S-Q) = 0 := by
  calc
    _ = (T-P) * T * (S * (S-Q)) := by rw [r.split.2.1,s.split.1]
    _ = 0 := by rw [← Matrix.mul_assoc,Matrix.mul_assoc _ T S,← e,
      (r.annihilates h i).1,Matrix.zero_mul]

end MultipleDecisions
