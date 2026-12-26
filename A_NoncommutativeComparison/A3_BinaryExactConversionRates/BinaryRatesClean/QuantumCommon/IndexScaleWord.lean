import QuantumCommon.IndexDegreeParity
import QuantumCommon.IndexOrderScaleBlock
import QuantumCommon.IndexSeparation

/-! Uniform dimensional separation, with three hypotheses and four letters. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J}
    {F G : ℕ → ℕ → Prop} {r : ℝ} {i : τ}
    {l : List (τ × Set.Icc (0:ℝ) 1)} {M : Sq I} {N : Sq J}

variable {t : ℝ}

theorem indexScale_rates (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    IsLUB (eventualRates (indexAllPairs (indexScaleX t) (indexScaleY t))) 1 ∧
    IsLUB (eventualRates (indexAllPairs (indexScaleY t) (indexScaleX t))) 1 :=
  indexUnit_rate 0 1 (indexScaleX_state ht) (indexScaleY_state ht)
    (indexScaleX_pos ht 0) (indexScaleY_pos ht 0) (indexScaleX_ne ht)
    (fun _ _ => indexAllPairs_witness 0) (fun _ _ => indexAllPairs_witness 0)
    (indexScale_all_forward ht) (indexScale_all_reverse ht)
    (indexAllPairs_one (indexScaleX_state ht) (indexScaleY_state ht) (indexScale_all_forward ht))
    (indexAllPairs_one (indexScaleY_state ht) (indexScaleX_state ht) (indexScale_all_reverse ht))

theorem indexScaleX_path (ht : 0 < t) :
    ∃ M, IndexPath (indexScaleX t) 1 indexParityWord M ∧
      M.trace.re = (1 + t^2 + 2*t^3)/(2+2*t^4) := by
  let d := 2 + 2*t^4
  let u : Fin 4 → ℝ := ![1/d, t^4/d, t^2/d, t^2/d]
  let v : Fin 4 → ℝ := ![1/d, t^2/d, t^3/d, t^3/d]
  refine ⟨diagLaw v, ?_, ?_⟩
  · rw [indexParityWord, IndexPath]
    refine ⟨diagLaw u, ?_, indexDegree_diag_half u (indexScaleP t 0) v ?_⟩
    · rw [IndexPath]
      refine ⟨indexScaleX t 1, by rw [IndexPath],
        indexDegree_diag_half (indexScaleP t 1) (indexScaleP t 2) u ?_⟩
      intro i
      fin_cases i <;> norm_num [u,indexScaleP,d] <;>
        repeat' first | apply And.intro | positivity | ring1 | rw [← inv_pow, sq]
    · intro i
      fin_cases i <;> norm_num [u,v,indexScaleP,d] <;>
        repeat' first | apply And.intro | positivity | ring1 | rw [← inv_pow, sq]
  · rw [diagLaw, trace_diagonal, ← Complex.ofReal_sum, Complex.ofReal_re]
    norm_num [v, d, Fin.sum_univ_succ]
    ring

theorem indexScaleY_path (ht : 0 < t) :
    ∃ M, IndexPath (indexScaleY t) 1 indexParityWord M ∧
      M.trace.re = (t^4 + t^2 + 2*t)/(2+2*t^4) := by
  let d := 2 + 2*t^4
  let u : Fin 4 → ℝ := ![t^4/d, 1/d, t^2/d, t^2/d]
  let v : Fin 4 → ℝ := ![t^4/d, t^2/d, t/d, t/d]
  refine ⟨diagLaw v, ?_, ?_⟩
  · rw [indexParityWord, IndexPath]
    refine ⟨diagLaw u, ?_, indexDegree_diag_half u (indexScaleQ t 0) v ?_⟩
    · rw [IndexPath]
      refine ⟨indexScaleY t 1, by rw [IndexPath],
        indexDegree_diag_half (indexScaleQ t 1) (indexScaleQ t 2) u ?_⟩
      intro i
      fin_cases i <;> norm_num [u,indexScaleQ,d] <;>
        repeat' first | apply And.intro | positivity | ring1 | rw [← inv_pow, sq]
    · intro i
      fin_cases i <;> norm_num [u,v,indexScaleQ,d] <;>
        repeat' first | apply And.intro | positivity | ring1
  · rw [diagLaw, trace_diagonal, ← Complex.ofReal_sum, Complex.ofReal_re]
    norm_num [v, d, Fin.sum_univ_succ]
    ring

end QuantumCommon
