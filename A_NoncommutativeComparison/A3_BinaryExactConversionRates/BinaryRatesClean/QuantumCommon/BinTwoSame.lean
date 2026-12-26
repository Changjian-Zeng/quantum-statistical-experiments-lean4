import QuantumCommon.BinTwoTest

/-! The same normalized witnesses for both positive tests and the strict obstruction. -/
namespace QuantumCommon
open Matrix
set_option maxHeartbeats 6000000

theorem binTwoSame :
    ∃ (x : Fin 3 → ℝ) (y : Fin 2 → ℝ) (u : Fin 3 → ℂ) (v : Fin 2 → ℂ)
      (a : Fin 3 → ℕ) (b : Fin 2 → ℕ) (r : ℝ),
      (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧ (∑ i, x i) = 1 ∧ (∑ i, y i) = 1 ∧
      star u ⬝ᵥ u = 1 ∧ star v ⬝ᵥ v = 1 ∧ 0 < r ∧
      (∀ i, a i ≤ 9) ∧ (∀ i, b i ≤ 9) ∧
      (∀ i, 2^a i * r ≤ (x i)⁻¹) ∧ (∀ i, (y i)⁻¹ ≤ 2^b i * r) ∧
      (∀ z : ℝ, 1/2 ≤ z → z ≤ 2 →
        (∑ i, binSum z (b i+1) * (star (v i)*v i).re) ≤
          ∑ i, binSum z (a i) * (star (u i)*u i).re) ∧
      (∃ t : ℝ, 0 < t ∧
        (∑ i, (x i+t)⁻¹ * (star (u i)*u i).re) <
          ∑ i, (y i+t)⁻¹ * (star (v i)*v i).re) ∧
      ∀ t : ℝ, 0 < t →
        (∑ i, ((y i * (4/5)+t)⁻¹ + (y i * (1/5)+t)⁻¹) * (star (v i)*v i).re / 2) ≤
          ∑ i, ((x i * (4/5)+t)⁻¹ + (x i * (1/5)+t)⁻¹) * (star (u i)*u i).re / 2 := by
  let c := (Real.sqrt (2/3) : ℂ)
  let d := (Real.sqrt (1/3) : ℂ)
  have hc : star c * c = ((2/3 : ℝ) : ℂ) := binThree_weight (by norm_num)
  have hd : star d * d = ((1/3 : ℝ) : ℂ) := binThree_weight (by norm_num)
  refine ⟨![7/8,8/65,1/520],![64/65,1/65],![0,c,d],![d,c],![0,3,9],![0,6],65/64,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  rotate_left 11
  · intro z hz _
    have hp : 0 ≤ z := by linarith only [hz]
    rw [← sub_nonneg]
    have h : 0 ≤ z * (z-1)^2 * (z+1)^3 * (z^2+1)^1 / 3 := by positivity
    convert h using 1
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
      Matrix.cons_val_zero, Matrix.cons_val_succ,hc,hd]
    norm_num [binSum,Finset.sum_range_succ]
    ring
  · refine ⟨8/195,by norm_num,?_⟩
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
      Matrix.cons_val_zero, Matrix.cons_val_succ,hc,hd]
    norm_num
  · intro t ht
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
      Matrix.cons_val_zero, Matrix.cons_val_succ,hc,hd]
    norm_num
    rw [← sub_nonneg]
    let w := 2600 * t
    have hw : 0 < w := by unfold w; positivity
    have hp := binTwoTest_poly w hw
    have hd : 0 < (w+256)*(w+64)*(w+4)*(w+1)*(w+2048)*(w+512)*(w+32)*(w+8) := by
      positivity
    convert (div_pos (mul_pos (by norm_num : (0:ℝ) < 2600/6) hp) hd).le using 1
    unfold w
    field_simp
    ring
  all_goals
    first
    | intro i; fin_cases i <;> norm_num
    | solve | norm_num [Fin.sum_univ_succ]
    | simp only [dotProduct, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
        Matrix.cons_val_zero, Matrix.cons_val_succ, Pi.star_apply,hc,hd]
      norm_num

end QuantumCommon
