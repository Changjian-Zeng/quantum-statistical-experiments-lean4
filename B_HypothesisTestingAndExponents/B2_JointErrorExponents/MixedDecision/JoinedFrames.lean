import FrameSquare

noncomputable section
namespace MultipleDecisions
open Matrix Real
open scoped MatrixOrder ComplexOrder
variable {H I : Type} {K : I → Type} [Fintype H] [Fintype I] [∀ i, Fintype (K i)]

def joinFrame (U : ∀ i, Matrix H (K i) ℂ) : Matrix H (Σ i, K i) ℂ :=
  Matrix.of fun r z => U z.1 r z.2

def frameBlock (U : ∀ i, Matrix H (K i) ℂ) (i : I) : Matrix H H ℂ :=
  U i * (U i)ᴴ

omit [Fintype H] in
theorem frame_join_sum (U : ∀ i, Matrix H (K i) ℂ) :
    joinFrame U * (joinFrame U)ᴴ = ∑ i, frameBlock U i := by
  ext a b
  simp only [joinFrame,frameBlock,Matrix.mul_apply,Matrix.sum_apply,conjTranspose_apply,
    Matrix.of_apply,Fintype.sum_sigma]

theorem frame_fixes_block {U : ∀ i, Matrix H (K i) ℂ} {P : Matrix H H ℂ}
    (h : FrameSpan (joinFrame U) P) (i : I) :
    P * frameBlock U i = frameBlock U i ∧ frameBlock U i * P = frameBlock U i := by
  have hu : P * U i = U i := by
    ext a b
    exact congrArg (fun M => M a ⟨i,b⟩) h.fixes
  have e : P * frameBlock U i = frameBlock U i := by
    unfold frameBlock
    rw [← Matrix.mul_assoc,hu]
  have f := congrArg Matrix.conjTranspose e
  have g : (frameBlock U i)ᴴ = frameBlock U i :=
    (Matrix.posSemidef_self_mul_conjTranspose _).isHermitian.eq
  rw [conjTranspose_mul,g,h.hermitian.eq] at f
  exact ⟨e,f⟩

theorem frame_columns_zero {U : ∀ i, Matrix H (K i) ℂ} {P : Matrix H H ℂ}
    (h : FrameSpan (joinFrame U) P) {M : Matrix H H ℂ} (e : ∀ i, M * frameBlock U i = 0) :
    M * P = 0 := by
  have q : M * (joinFrame U * (joinFrame U)ᴴ) = 0 := by
    rw [frame_join_sum,Matrix.mul_sum]
    simp [e]
  have z : (M * joinFrame U)ᴴ = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [conjTranspose_conjTranspose,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc M,
      q,Matrix.zero_mul]
  have v := congrArg Matrix.conjTranspose z
  rw [conjTranspose_conjTranspose,conjTranspose_zero] at v
  obtain ⟨B,t⟩ := h.factors
  rw [t,← Matrix.mul_assoc,v,Matrix.zero_mul]

variable [DecidableEq I] [∀ i, DecidableEq (K i)]

omit [Fintype I] [DecidableEq I] in
theorem frame_block_square {U : ∀ i, Matrix H (K i) ℂ} (hu : ∀ i, (U i)ᴴ * U i = 1)
    (i : I) : frameBlock U i * frameBlock U i = frameBlock U i := by
  unfold frameBlock
  rw [← Matrix.mul_assoc,Matrix.mul_assoc (U i),hu,Matrix.mul_one]

def blockCross (U : ∀ i, Matrix H (K i) ℂ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else (frameBlock U i * frameBlock U j).trace.re

theorem frame_gram_cross {U : ∀ i, Matrix H (K i) ℂ} (hu : ∀ i, (U i)ᴴ * U i = 1) :
    ((1 - (joinFrame U)ᴴ * joinFrame U)^2).trace.re = blockCross U := by
  let F := joinFrame U
  have s : (Fᴴ * F).trace = (1 : Matrix (Σ i, K i) (Σ i, K i) ℂ).trace := by
    rw [trace_mul_comm,frame_join_sum,trace_sum,trace_one,Fintype.card_sigma,Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [frameBlock,trace_mul_comm,hu,trace_one]
  have v : (Fᴴ * F * (Fᴴ * F)).trace = ((∑ i, frameBlock U i)*(∑ i, frameBlock U i)).trace := by
    rw [← frame_join_sum]
    change _ = (F * Fᴴ * (F * Fᴴ)).trace
    rw [← Matrix.mul_assoc,trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  have r : (Fᴴ * F).trace = (∑ i, frameBlock U i).trace := by
    rw [trace_mul_comm,frame_join_sum]
  change ((1 - Fᴴ * F)^2).trace.re = _
  rw [sq,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,trace_sub,
    trace_sub,trace_sub,← s,sub_self,zero_sub,neg_sub,v,r,Matrix.sum_mul,
    trace_sum,trace_sum,Complex.sub_re,Complex.re_sum,Complex.re_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum,trace_sum,Complex.re_sum]
  conv_lhs =>
    rhs
    rw [← frame_block_square hu i]
  rw [← Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  have a : ∑ j, (if i = j then 0 else (frameBlock U i * frameBlock U j).trace.re) =
      ∑ j ∈ Finset.univ.erase i, (frameBlock U i * frameBlock U j).trace.re := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),ite_eq_left rfl,add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ite_eq_right (Ne.symm (Finset.mem_erase.mp hj).1)]
  exact a.symm

end MultipleDecisions
