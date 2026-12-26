import QuantumCommon.LoopGram

namespace QuantumCommon
open Matrix

private theorem loop_stack_zero (x : Fin 4 × Fin 2 → ℂ) (hx : loopStack *ᵥ x = 0) : x = 0 := by
  funext ⟨i,t⟩
  have h (e : Fin 6) :
      (loopEdge 0 e *ᵥ fun j => x (0,j)) t + (loopEdge 1 e *ᵥ fun j => x (1,j)) t +
      (loopEdge 2 e *ᵥ fun j => x (2,j)) t + (loopEdge 3 e *ᵥ fun j => x (3,j)) t = 0 := by
    have he := congrFun hx (finProdFinEquiv (e,t))
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four,
      loopStack, Matrix.of_apply, loop_edge_apply, Pi.zero_apply] at he
    exact he
  have h01 : x (0,t) + x (1,t) = 0 := by simpa [loopEdge] using h 0
  have h02 : x (0,t) + x (2,t) = 0 := by simpa [loopEdge] using h 1
  have h03 : x (0,t) + x (3,t) = 0 := by simpa [loopEdge] using h 2
  have h23 : x (2,t) + x (3,t) = 0 := by simpa [loopEdge] using h 5
  have h0 : x (0,t) = 0 := by linear_combination (h02 + h03 - h23) / 2
  rw [h0, zero_add] at h01 h02 h03
  fin_cases i
  · exact h0
  · exact h01
  · exact h02
  · exact h03

theorem loop_stack_injective : Function.Injective loopStack.mulVec := by
  intro x y h
  apply sub_eq_zero.mp
  apply loop_stack_zero
  rw [Matrix.mulVec_sub, h, sub_self]

theorem loop_stack_rank : loopStack.rank = 8 := by
  have hinj : Function.Injective loopStack.mulVecLin := loop_stack_injective
  change Module.finrank ℂ (LinearMap.range loopStack.mulVecLin) = 8
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin]
  rfl

end QuantumCommon
