import QuantumCommon.IndexEntireFrameQubit
import QuantumCommon.IndexEntireFrameTranspose
import QuantumCommon.IndexRecognition
import QuantumCommon.MeanDualPencil

/-! Ordered mean paths do not characterize physical conversion of noncommuting
states, even for faithful qubits at every positive block length. -/
namespace QuantumCommon
open QCert Matrix
open scoped ComplexOrder
set_option maxHeartbeats 1200000

variable {I τ : Type} [Fintype I] [DecidableEq I]

theorem indexAligned_transpose (X : τ → Sq I) (n : ℕ) :
    IndexAligned X (fun i => (X i)ᵀ) n n := by
  intro i l M N h g
  rw [indexPath_transpose_trace h g]

/-- Even the characteristic polynomial of an arbitrary complex linear
combination of different path outputs has no orientation information. -/
theorem indexPath_transpose_pencil (X : τ → Sq I) {κ : Type} [Fintype κ]
    (i : κ → τ) (l : κ → List (τ × Set.Icc (0:ℝ) 1)) (u : κ → ℂ)
    (M N : κ → Sq I) (h : ∀ k, IndexPath X (i k) (l k) (M k))
    (g : ∀ k, IndexPath (fun j => (X j)ᵀ) (i k) (l k) (N k)) :
    (∑ k, u k • N k).charpoly = (∑ k, u k • M k).charpoly := by
  have e : N = fun k => (M k)ᵀ :=
    funext fun k => indexPath_unique (g k) (indexPath_transpose (h k))
  rw [e]
  exact mean_dual_pencil u M

theorem indexPauli_noncommuting : ¬ Commute (indexPauli 1) (indexPauli 2) := by
  intro h
  have he := indexPauli_trace.1
  rw [h.eq, trace_mul_cycle, Matrix.mul_assoc] at he
  have hf := indexPauli_trace.2
  rw [Matrix.mul_assoc] at hf
  apply index_orientation_distinct (n := 1) one_pos
  simpa using he.symm.trans hf

theorem indexPauli_transpose_state (i : Fin 4) : State (indexPauli i)ᵀ :=
  ⟨(indexPauli_state i).1.transpose, by rw [trace_transpose, (indexPauli_state i).2]⟩

theorem indexPauli_no_larger_block {n m : ℕ} (hn : 0 < n) (hm : n ≤ m) :
    ¬ plainBlocks indexPauli (fun j => (indexPauli j)ᵀ) n m ∧
    ¬ plainBlocks (fun j => (indexPauli j)ᵀ) indexPauli n m := by
  have hx := fun i => (indexPauli_state i).2
  have hy := fun i => (indexPauli_transpose_state i).2
  exact ⟨fun h => (indexPauli_no_block hn).1 ((plain_stable _ _ hx hy).down h hm),
    fun h => (indexPauli_no_block hn).2 ((plain_stable _ _ hy hx).down h hm)⟩

/-- All paths match at every equal length, but no positive pair of lengths
gives ordinary exact conversions in both directions. -/
theorem indexPauli_separation :
    let X := indexPauli
    let Y := fun j => (X j)ᵀ
    (∀ i, State (X i)) ∧ (∀ i, State (Y i)) ∧ ¬ Commute (X 1) (X 2) ∧
      (∀ n, IndexAligned X Y n n) ∧
      ∀ p q : ℕ, 0 < p → 0 < q → ¬ (plainBlocks X Y q p ∧ plainBlocks Y X p q) := by
  refine ⟨indexPauli_state, indexPauli_transpose_state, indexPauli_noncommuting,
    indexAligned_transpose _, ?_⟩
  intro p q hp hq h
  rcases le_total q p with hle | hle
  · exact (indexPauli_no_larger_block hq hle).1 h.1
  · exact (indexPauli_no_larger_block hp hle).2 h.2

end QuantumCommon
