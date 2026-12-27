import BlockDiagMemory.Basic
import Base

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped ComplexOrder

def anchorInput (i : Fin 3) : Sq (Fin 3) :=
  diagonal fun j => ((![![1/2,1/2,0], ![9/20,1/20,1/2], ![1/20,9/20,1/2]] i j : ℝ) : ℂ)

def anchorGoal (i : Fin 3) : Sq (Fin 3) :=
  diagonal fun j => ((![![1,0,0], ![4/5,3/25,2/25], ![4/5,2/25,3/25]] i j : ℝ) : ℂ)

theorem anchor_input_state (i : Fin 3) : IsQuantumState (anchorInput i) := by
  constructor
  · apply PosSemidef.diagonal
    intro j
    fin_cases i <;> fin_cases j <;> norm_num [Complex.nonneg_iff]
  · fin_cases i <;> norm_num [anchorInput, trace_diagonal, Fin.sum_univ_three]

theorem anchor_goal_state (i : Fin 3) : IsQuantumState (anchorGoal i) := by
  constructor
  · apply PosSemidef.diagonal
    intro j
    fin_cases i <;> fin_cases j <;> norm_num [Complex.nonneg_iff]
  · fin_cases i <;> norm_num [anchorGoal, trace_diagonal, Fin.sum_univ_three]

theorem anchor_left_order : (anchorInput 2 + anchorInput 0 - anchorInput 1).PosSemidef := by
  unfold anchorInput
  rw [diagonal_add, diagonal_sub, posSemidef_diagonal_iff]
  intro j
  fin_cases j <;> norm_num [Complex.nonneg_iff]

theorem anchor_right_order : (anchorInput 1 + anchorInput 0 - anchorInput 2).PosSemidef := by
  unfold anchorInput
  rw [diagonal_add, diagonal_sub, posSemidef_diagonal_iff]
  intro j
  fin_cases j <;> norm_num [Complex.nonneg_iff]

theorem anchor_events : (anchorGoal 0 1 1).re = 0 ∧ (anchorGoal 1 1 1).re = 3/25 ∧
    (anchorGoal 2 1 1).re = 2/25 := by
  norm_num [anchorGoal]

end QuantumCommon
