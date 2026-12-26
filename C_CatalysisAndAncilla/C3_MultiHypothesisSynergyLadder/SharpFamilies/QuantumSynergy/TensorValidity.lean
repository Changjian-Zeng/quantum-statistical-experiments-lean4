import CatalystCenterPetz.CatalystCenterReduction
import MultiHypCatalysis.SynergyPhaseHierarchy

/-! Every subset product is a valid catalyst for the reduction theorem.
The empty product is the constant one-dimensional experiment. -/
namespace QuantumSynergy
open MultiHypCatalysis

private theorem real_overlap {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (ha : A.IsHermitian) (hb : B.IsHermitian) : (A * B).trace.im = 0 := by
  have eq : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, ha.eq, hb.eq,
      Matrix.trace_mul_comm]
  have h := congrArg Complex.im eq
  rw [RCLike.star_def, Complex.conj_im] at h
  linarith

private theorem tensor_pair {h n m : ℕ} (X : Experiment h n) (Y : Experiment h m)
    (hx : IsPairwiseNonOrthogonal X) (hy : IsPairwiseNonOrthogonal Y) :
    IsPairwiseNonOrthogonal (expTensor X Y) := by
  refine ⟨Nat.mul_pos hx.1 hy.1, fun i => ⟨?_, ?_⟩, fun i j => ?_⟩
  · exact CatalystCenterPetz.isPSD_matTensor (hx.2.1 i).1 (hy.2.1 i).1
  · rw [expTensor, matTensor_trace, (hx.2.1 i).2, (hy.2.1 i).2, one_mul]
  · simp only [expTensor, matTensor_mul, matTensor_trace, Complex.mul_re,
      real_overlap (hx.2.1 i).1.1 (hx.2.1 j).1.1, zero_mul, sub_zero]
    exact mul_pos (hx.2.2 i j) (hy.2.2 i j)

variable {h r : ℕ} {d : Fin r → ℕ}

private theorem list_valid (K : (a : Fin r) → Experiment h (d a))
    (hn : ∀ a, IsPairwiseNonOrthogonal (K a)) (s : List (Fin r)) :
    IsPairwiseNonOrthogonal (listTensorExp K s) := by
  induction s with
  | nil =>
    change IsPairwiseNonOrthogonal (trivialOneDimExp h)
    refine ⟨Nat.one_pos, fun _ => ⟨isPSD_one 1, ?_⟩, fun i j => ?_⟩ <;>
      simp [trivialOneDimExp]
  | cons a s ih =>
    exact tensor_pair (K a) (listTensorExp K s) (hn a) ih

theorem tensor_valid (K : (a : Fin r) → Experiment h (d a))
    (hn : ∀ a, IsPairwiseNonOrthogonal (K a)) (D : Finset (Fin r)) :
    CatalystCenterPetz.IsPairwiseNonOrthogonal (subsetTensorExp K D) :=
  list_valid K hn (finsetToOrderedList D)

end QuantumSynergy
