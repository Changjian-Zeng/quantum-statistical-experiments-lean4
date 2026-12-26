import QuantumCommon.WinBase

/-! A fixed qubit pair with a four-step shift between its two scales. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped Kronecker ComplexOrder

def winD : Fin 2 → ℝ := ![16/17,1/17]

def winAux : Fin 2 → Sq (Fin 2) := ![realDiag winD, vecProj binTwoE]

theorem winD_pos (i : Fin 2) : 0 < winD i := by
  fin_cases i <;> norm_num [winD]

theorem winD_sum : ∑ i, winD i = 1 := by
  norm_num [winD, Fin.sum_univ_two]

theorem winAux_states : ∀ i, IsQuantumState (winAux i) :=
  binActivation_states winD_pos winD_sum binTwoE_unit

theorem winAux_noncommuting : winAux 0 * winAux 1 ≠ winAux 1 * winAux 0 := by
  intro h
  have h01 := congrArg (fun M : Sq (Fin 2) => M 0 1) h
  change (realDiag winD * vecProj binTwoE) 0 1 = (vecProj binTwoE * realDiag winD) 0 1 at h01
  rw [realDiag, diagonal_mul, mul_diagonal] at h01
  have he : vecProj binTwoE 0 1 = ((1/2:ℝ) : ℂ) :=
    (mul_comm _ _).trans (binTwoE_weight 0)
  norm_num [he,winD] at h01

theorem winAux_tensor {I : Type} [DecidableEq I] (x : I → ℝ) (u : I → ℂ) :
    (fun i : Fin 2 => ![realDiag x,vecProj u] i ⊗ₖ winAux i) =
      ![realDiag (binTwoLift x winD),vecProj (binTwoVec u binTwoE)] := by
  rw [binTwoDiag, binTwoProj]
  funext i
  fin_cases i <;> rfl

end QuantumCommon
