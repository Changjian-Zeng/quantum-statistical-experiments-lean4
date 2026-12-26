import SpectralReturn.BitBasis

noncomputable section
namespace SpectralReturn
open Real Matrix LatticeReturn Filter Topology Bit
open scoped ComplexOrder

namespace Bit

theorem turn_norm (i j : Fin 2) : ‖turn i j‖^2 = 1/2 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [turn, angle, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg, Real.sq_sqrt]

theorem wt_bit (z : ℝ) (i j : Fin 2) :
    wt (bit z 0) (bit z 1) i j = weight z (i,j) := by
  simp [wt, bit, turn_norm, weight]

theorem posn_bit (z : ℝ) (i j : Fin 2) :
    posn (bit z 0) (bit z 1) i j = z * ((level i - level j : ℤ) : ℝ) := by
  simp only [posn, bit, eigen, log_div (exp_pos _).ne' (show exp z + 1 ≠ 0 by positivity),
    log_exp, Int.cast_sub]
  ring

theorem total_zero : total 0 = 1 := by
  simp only [total, Fintype.sum_prod_type, Fin.sum_univ_two, weight, eigen, zero_mul, exp_zero]
  rw [Real.mul_self_sqrt (by norm_num)]
  norm_num

end Bit

theorem bit_chart (z : ℝ) : Chart (bit z 0) (bit z 1) (lawBit z) z (bitCost z) := by
  intro f
  rw [eval, bitCost, neg_neg, exp_log (total_pos z)]
  change _ = total z * ∑ x : Fin 2 × Fin 2, weight z x / total z *
    f (z * ((level x.1 - level x.2 : ℤ) : ℝ))
  rw [Fintype.sum_prod_type]
  simp only [wt_bit, posn_bit, Finset.mul_sum, ← mul_assoc, mul_div_cancel₀ _ (total_pos z).ne']

theorem bit_limit : Tendsto bitCost (𝓝 0) (𝓝 0) := by
  have h : Continuous total := by
    unfold total weight eigen
    fun_prop (disch := intro x; positivity)
  have hc : Continuous bitCost := (h.log fun z => (total_pos z).ne').neg
  simpa [bitCost, total_zero] using hc.continuousAt (x := 0) |>.tendsto

theorem bit_var (z : ℝ) : (lawBit z).variance 0 ≤ 1 := by
  let E := lawBit z
  change E.variance 0 ≤ 1
  rw [Step.variance, E.mu_zero, ← E.prob_sum 0]
  refine Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (E.prob_pos 0 x).le ?_
  change ((((level x.1 - level x.2 : ℤ) : ℝ) - 0)^2 ≤ 1)
  rcases x with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> norm_num [level]

theorem bit_state (z : ℝ) (i : Fin 2) : BlockDiagMemory.IsFaithfulState (bit z i).op := by
  let a := bit z i
  have hu : IsUnit a.U := ⟨⟨a.U, a.Uᴴ, a.right, a.left⟩, rfl⟩
  have hd : (diagonal (fun j => (a.val j : ℂ))).PosDef :=
    PosDef.diagonal fun j => Complex.zero_lt_real.mpr (eigen_pos z j)
  refine ⟨hd.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hu), ?_⟩
  change a.op.trace = 1
  rw [Spec.op, Matrix.trace_mul_cycle, a.left, Matrix.one_mul, Matrix.trace_diagonal]
  rw [← Complex.ofReal_sum, Fin.sum_univ_two]
  have ht : a.val 0 + a.val 1 = 1 := by
    change eigen z 0 + eigen z 1 = 1
    rw [eigen, eigen, ← add_div]
    simp only [level, ite_true, Int.cast_one, mul_one, show (1:Fin 2) ≠ 0 by decide,
      ite_false, Int.cast_zero, mul_zero, exp_zero]
    exact div_self (by positivity)
  rw [ht, Complex.ofReal_one]

theorem bit_ne {z : ℝ} (hz : 0 < z) : ¬Commute (bit z 0).op (bit z 1).op := by
  have he : eigen z 1 < eigen z 0 := by
    unfold eigen
    apply div_lt_div_of_pos_right _ (by positivity)
    apply exp_lt_exp.mpr
    simpa [level] using hz
  have hp : (eigen z 0 : ℂ) ≠ (eigen z 1 : ℂ) := by exact_mod_cast he.ne'
  have hh : (bit z 1).op 0 1 = ((eigen z 0 : ℂ) - (eigen z 1 : ℂ))/2 := by
    change (turn * diagonal (fun i => (eigen z i : ℂ)) * turnᴴ) 0 1 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_diagonal, Matrix.mul_diagonal]
    simp [turn]
    linear_combination ((eigen z 0 : ℂ) - (eigen z 1 : ℂ)) * angle_mul
  intro h
  have h0 : (bit z 0).op = diagonal (fun j => (eigen z j : ℂ)) := by simp [Spec.op, bit]
  have e := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X 0 1) h.eq
  simp only [h0, diagonal_mul, mul_diagonal, hh] at e
  exact hp (mul_right_cancel₀ (div_ne_zero (sub_ne_zero.mpr hp) (by norm_num : (2:ℂ) ≠ 0))
    (e.trans (mul_comm _ _)))

end SpectralReturn
