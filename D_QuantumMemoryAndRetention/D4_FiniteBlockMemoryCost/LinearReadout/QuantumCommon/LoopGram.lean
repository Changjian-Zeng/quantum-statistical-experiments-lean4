import QuantumCommon.LoopData

namespace QuantumCommon
open Matrix

theorem loopFlip_star : loopFlipᴴ = loopFlip := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [loopFlip, Matrix.conjTranspose_apply]

theorem loopSign_star : loopSignᴴ = loopSign := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [loopSign, Matrix.conjTranspose_apply]

theorem loopFlip_square : loopFlip * loopFlip = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [loopFlip, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem loopSign_square : loopSign * loopSign = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [loopSign, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem loopU_unit (i j : Fin 4) : loopU i j * loopU j i = 1 := by
  fin_cases i <;> fin_cases j <;> norm_num [loopU, loopFlip_square, loopSign_square]

theorem loop_edge_apply (i : Fin 4) (e : Fin 6) (x y : Fin 2) :
    loopV i (finProdFinEquiv (e,x)) y = loopEdge i e x y := by
  simp [loopV]

private theorem loop_gram_sum (i j : Fin 4) :
    (loopV i)ᴴ * loopV j = ∑ e, (loopEdge i e)ᴴ * loopEdge j e := by
  ext x y
  rw [Matrix.mul_apply, ← (finProdFinEquiv (m := 6) (n := 2)).sum_comp,
    Fintype.sum_prod_type, Matrix.sum_apply]
  simp only [Matrix.conjTranspose_apply, loop_edge_apply, Matrix.mul_apply]

set_option maxHeartbeats 800000 in
theorem loop_gram (i j : Fin 4) :
    (loopV i)ᴴ * loopV j =
      if i = j then (3:ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) else loopU i j := by
  rw [loop_gram_sum]
  have h3 : (3:ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 + (1 + 1) := by
    rw [show (3:ℂ) = 1 + (1 + 1) by norm_num, add_smul, add_smul, one_smul]
  fin_cases i <;> fin_cases j <;>
    norm_num [loopEdge, loopU, Fin.sum_univ_succ, h3,
      loopFlip_star, loopSign_star, loopFlip_square, loopSign_square]

theorem loop_self (i : Fin 4) :
    (loopV i)ᴴ * loopV i = (3:ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  simp [loop_gram]

end QuantumCommon
