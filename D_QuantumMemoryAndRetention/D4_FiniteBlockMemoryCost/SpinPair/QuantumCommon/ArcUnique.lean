import QuantumCommon.ArcFrameUnique
import QuantumCommon.ArcTrace

noncomputable section
namespace QuantumCommon
open Matrix

private theorem arc_log_diag (p : ℝ) :
    arcLog p = diagonal (fun i : Fin 2 =>
      (Real.log ((1-p) ^ (1-i.val) * p ^ i.val) : ℂ)) := by
  unfold arcLog
  congr 1
  funext i
  fin_cases i <;> simp

set_option maxHeartbeats 900000 in
/-- The supported logarithm is independent of the diagonalizing frame,
    including for a repeated eigenvalue and Lean's zero-on-kernel convention. -/
theorem arc_log_unique {p q : ℝ} {U V : Matrix (Fin 2) (Fin 2) ℂ}
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (he : U * spinDiag p 1 * Uᴴ = V * spinDiag q 1 * Vᴴ) :
    U * arcLog p * Uᴴ = V * arcLog q * Vᴴ := by
  unfold spinDiag at he
  rw [arc_log_diag,arc_log_diag]
  exact arc_frame_unique (ι := Fin 2) (p := fun i => (1-p) ^ (1-i.val) * p ^ i.val)
    (q := fun i => (1-q) ^ (1-i.val) * q ^ i.val)
    hu hv he (fun t => (Real.log t : ℂ))

end QuantumCommon
