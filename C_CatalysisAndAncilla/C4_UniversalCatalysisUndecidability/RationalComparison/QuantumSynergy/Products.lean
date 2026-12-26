import QuantumSynergy.TensorValidity
import MultiHypCatalysis.SixHypUndecidability

/-! Physical validity and trace overlap of products of six-row experiments. -/
namespace QuantumSynergy
open MultiHypCatalysis

theorem joint_valid {a b : ℕ} (K : Experiment 6 a) (J : Experiment 6 b)
    (hk : IsValidExperiment K) (hj : IsValidExperiment J) :
    IsValidExperiment (expTensor K J) := by
  intro i
  refine ⟨CatalystCenterPetz.isPSD_matTensor (hk i).1 (hj i).1, ?_⟩
  rw [expTensor, matTensor_trace, (hk i).2, (hj i).2, one_mul]

private theorem overlap_im {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (ha : A.IsHermitian) (hb : B.IsHermitian) : (A * B).trace.im = 0 := by
  have eq : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, ha.eq, hb.eq,
      Matrix.trace_mul_comm]
  have h := congrArg Complex.im eq
  rw [RCLike.star_def, Complex.conj_im] at h
  linarith

theorem joint_nonorth {a b : ℕ} (K : Experiment 6 a) (J : Experiment 6 b)
    (hk : IsPairwiseNonOrthogonal K) (hj : IsPairwiseNonOrthogonal J) :
    IsPairwiseNonOrthogonal (expTensor K J) := by
  refine ⟨Nat.mul_pos hk.1 hj.1, joint_valid K J hk.2.1 hj.2.1, fun i j => ?_⟩
  simp only [expTensor, matTensor_mul, matTensor_trace, Complex.mul_re,
    overlap_im (hk.2.1 i).1.1 (hk.2.1 j).1.1, zero_mul, sub_zero]
  exact mul_pos (hk.2.2 i j) (hj.2.2 i j)

theorem trivial_nonorth : IsPairwiseNonOrthogonal (trivialOneDimExp 6) := by
  refine ⟨Nat.one_pos, fun _ => ⟨isPSD_one 1, ?_⟩, fun i j => ?_⟩ <;>
    simp [trivialOneDimExp]

end QuantumSynergy
