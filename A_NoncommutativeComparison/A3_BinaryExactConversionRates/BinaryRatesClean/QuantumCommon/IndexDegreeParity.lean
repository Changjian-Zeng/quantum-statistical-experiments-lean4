import QuantumCommon.IndexDegreeHalf
import QuantumCommon.IndexOrderParity

/-! The same two midpoint operations distinguish two parity classes. -/
noncomputable section
namespace QuantumCommon
open Matrix
set_option maxHeartbeats 500000

/-- Start at row one, combine with row two, then combine with row zero. -/
def indexParityWord : List (Fin 3 × Set.Icc (0:ℝ) 1) :=
  [(0, ⟨1/2, by constructor <;> norm_num⟩), (2, ⟨1/2, by constructor <;> norm_num⟩)]

theorem indexParityX_path :
    ∃ M, IndexPath indexParityX 1 indexParityWord M ∧ M.trace.re = 24/34 := by
  let u : Fin 4 → ℝ := ![16/34, 1/34, 4/34, 4/34]
  let v : Fin 4 → ℝ := ![16/34, 4/34, 2/34, 2/34]
  refine ⟨diagLaw v, ?_, ?_⟩
  · rw [indexParityWord, IndexPath]
    refine ⟨diagLaw u, ?_, indexDegree_diag_half u (indexParityP 0) v ?_⟩
    · rw [IndexPath]
      refine ⟨indexParityX 1, by rw [IndexPath], indexDegree_diag_half (indexParityP 1)
        (indexParityP 2) u ?_⟩
      intro i
      fin_cases i <;> norm_num [u,indexParityP]
    · intro i
      fin_cases i <;> norm_num [u,v,indexParityP]
  · rw [diagLaw, trace_diagonal, ← Complex.ofReal_sum, Complex.ofReal_re]
    norm_num [v, Fin.sum_univ_succ]

theorem indexParityY_path :
    ∃ M, IndexPath indexParityY 1 indexParityWord M ∧ M.trace.re = 21/34 := by
  let u : Fin 4 → ℝ := ![1/34, 16/34, 4/34, 4/34]
  let v : Fin 4 → ℝ := ![1/34, 4/34, 8/34, 8/34]
  refine ⟨diagLaw v, ?_, ?_⟩
  · rw [indexParityWord, IndexPath]
    refine ⟨diagLaw u, ?_, indexDegree_diag_half u (indexParityQ 0) v ?_⟩
    · rw [IndexPath]
      refine ⟨indexParityY 1, by rw [IndexPath], indexDegree_diag_half (indexParityQ 1)
        (indexParityQ 2) u ?_⟩
      intro i
      fin_cases i <;> norm_num [u,indexParityQ]
    · intro i
      fin_cases i <;> norm_num [u,v,indexParityQ]
  · rw [diagLaw, trace_diagonal, ← Complex.ofReal_sum, Complex.ofReal_re]
    norm_num [v, Fin.sum_univ_succ]

end QuantumCommon
