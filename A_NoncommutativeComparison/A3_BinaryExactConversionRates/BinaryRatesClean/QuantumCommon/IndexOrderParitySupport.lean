import QuantumCommon.IndexOrderCommon
import QuantumCommon.IndexOrderExample
import QuantumCommon.IndexOrderParity
import QuantumCommon.Policies

/-! Each pair of auxiliary rows has a common coordinate, but no single
coordinate survives the intersection over all rows. -/

namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 400000

theorem indexStar_no_common : ¬ IndexCommon indexStarD :=
  fun h => indexCommon_pair indexStarD_state h 1 2 indexStarD_orthogonal

theorem indexParity_pair : PairwiseAux indexParityD := by
  refine ⟨by decide,indexParityD_state,?_⟩
  intro i j
  unfold indexParityD
  rw [diagonal_mul_diagonal,trace_diagonal]
  simp only [← Complex.ofReal_mul,← Complex.ofReal_sum,Complex.ofReal_re]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_succ,indexParityR]

theorem indexParity_overlap (i j : Fin 3) : indexParityD i * indexParityD j ≠ 0 := by
  intro he
  have hp := indexParity_pair.2.2 i j
  rw [he,trace_zero,Complex.zero_re] at hp
  exact lt_irrefl _ hp

theorem indexParity_no_common : ¬ IndexCommon indexParityD := by
  intro h
  obtain ⟨v,hv,he⟩ := indexCommon_range indexParityD_state h
  apply hv
  funext i
  obtain ⟨w,hw⟩ := he i
  change indexParityD i *ᵥ w = v at hw
  rw [← hw,indexParityD,mulVec_diagonal]
  simp [indexParityR]

end QuantumCommon
