import QuantumCommon.IndexEntireFrameArithmetic
import QuantumCommon.IndexEntireFrameOrientation
import Diag
import States

/-! Four faithful qubit states with a persistent obstruction to simultaneous transposition. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder
set_option maxHeartbeats 1200000

/-- The maximally mixed state and three states polarized along the Pauli axes. -/
def indexPauli : Fin 4 → Sq (Fin 2) :=
  ![(1/2 : ℂ) • (1 : Sq (Fin 2)),
    !![1/2, 1/4; 1/4, 1/2],
    !![1/2, -Complex.I/4; Complex.I/4, 1/2],
    !![3/4, 0; 0, 1/4]]

private theorem indexPauli_positive (i : Fin 4) : (indexPauli i).PosDef := by
  have h (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : (realDiag ![a,b]).PosDef := by
    apply realDiag_pos
    intro j
    fin_cases j
    · exact ha
    · exact hb
  have g (z : ℂ) :
      (realDiag ![1/4,1/4] + !![(1/2:ℂ); z/2] * !![(1/2:ℂ); z/2]ᴴ).PosDef :=
    (h (1/4) (1/4) (by norm_num) (by norm_num)).add_posSemidef
      (posSemidef_self_mul_conjTranspose _)
  fin_cases i
  · convert h (1/2) (1/2) (by norm_num) (by norm_num) using 1
    ext j k
    fin_cases j <;> fin_cases k <;> norm_num [indexPauli, realDiag, diagonal_apply, Matrix.one_apply]
  · convert g 1 using 1
    ext j k
    simp only [Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply]
    fin_cases j <;> fin_cases k <;>
      norm_num [indexPauli,realDiag,diagonal_apply]
  · convert g Complex.I using 1
    ext j k
    simp only [Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply]
    fin_cases j <;> fin_cases k <;>
      norm_num [indexPauli,realDiag,diagonal_apply] <;>
      ring_nf
    norm_num
  · convert h (3/4) (1/4) (by norm_num) (by norm_num) using 1
    ext j k
    fin_cases j <;> fin_cases k <;> norm_num [indexPauli, realDiag, diagonal_apply]

theorem indexPauli_state (i : Fin 4) : State (indexPauli i) := by
  refine ⟨indexPauli_positive i, ?_⟩
  fin_cases i <;> norm_num [indexPauli, Matrix.trace, Fin.sum_univ_two]

theorem indexPauli_trace :
    (indexPauli 1 * indexPauli 2 * indexPauli 3).trace = (8 + Complex.I) / 32 ∧
    (indexPauli 3 * indexPauli 2 * indexPauli 1).trace = (8 - Complex.I) / 32 := by
  constructor <;> norm_num [indexPauli, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply] <;> ring

theorem indexPauli_no_block {n : ℕ} (hn : 0 < n) :
    ¬ plainBlocks indexPauli (fun j => (indexPauli j)ᵀ) n n ∧
    ¬ plainBlocks (fun j => (indexPauli j)ᵀ) indexPauli n n := by
  refine index_power_transpose_obstruction 0 1 2 3 (c := 1/2) (by norm_num) rfl
    (indexPauli_positive 1).1 (indexPauli_positive 2).1 ?_
  rw [indexPauli_trace.1, indexPauli_trace.2]
  exact index_orientation_distinct hn

end QuantumCommon
