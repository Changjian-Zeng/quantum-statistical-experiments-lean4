import QuantumUnified.CircleTranspose.RationalObstruction

namespace QuantumCommon
open QuantumUnified QuantumUnified.CircleTranspose

/-- Simultaneous transposition has a positive trace-preserving inverse
on the entire experiment, with one operation for all hypotheses. -/
theorem transpose_ptp_both {h d : ℕ} (X : Experiment h d) :
    PTPConvertible X (expTranspose X) ∧ PTPConvertible (expTranspose X) X := by
  have hinv : expTranspose (expTranspose X) = X := by
    funext i
    exact Matrix.transpose_transpose (X i)
  have hrev := ptpConvertible_expTranspose (expTranspose X)
  rw [hinv] at hrev
  exact ⟨ptpConvertible_expTranspose X, hrev⟩

/-- A single pair of faithful three-dimensional experiments separates
positive trace-preserving conversion from quantum channels in both directions
at one copy. -/
theorem q13_separation :
    IsFaithfulExperiment q13GaussianExp ∧
    IsFaithfulExperiment (expTranspose q13GaussianExp) ∧
    PTPConvertible q13GaussianExp (expTranspose q13GaussianExp) ∧
    PTPConvertible (expTranspose q13GaussianExp) q13GaussianExp ∧
    ¬ ExactConvertible q13GaussianExp (expTranspose q13GaussianExp) ∧
    ¬ ExactConvertible (expTranspose q13GaussianExp) q13GaussianExp := by
  obtain ⟨hx, hy, hxy, _, _, hf, hr⟩ := q13_transpose_strict_cptp_obstruction
  exact ⟨hx, hy, hxy, (transpose_ptp_both q13GaussianExp).2, hf, hr⟩

end QuantumCommon
