import QuantumCommon.BinBase

/-! Explicit three-to-two data with a strict one-threshold obstruction. -/
namespace QuantumCommon
open Matrix
set_option maxHeartbeats 2400000

lemma binThree_weight {p : ℝ} (hp : 0 ≤ p) :
    star (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p:ℂ) := by
  rw [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,Real.mul_self_sqrt hp]

theorem binThree :
    ∃ (x : Fin 3 → ℝ) (y : Fin 2 → ℝ) (u : Fin 3 → ℂ) (v : Fin 2 → ℂ)
      (a : Fin 3 → ℕ) (b : Fin 2 → ℕ) (r : ℝ),
      (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧ (∑ i, x i) = 1 ∧ (∑ i, y i) = 1 ∧
      star u ⬝ᵥ u = 1 ∧ star v ⬝ᵥ v = 1 ∧ 0 < r ∧
      (∀ i, a i ≤ 9) ∧ (∀ i, b i ≤ 9) ∧
      (∀ i, 2^a i * r ≤ (x i)⁻¹) ∧ (∀ i, (y i)⁻¹ ≤ 2^b i * r) ∧
      (∀ z : ℝ, 1/2 ≤ z → z ≤ 2 →
        (∑ i, binSum z (b i+1) * (star (v i)*v i).re) ≤
          ∑ i, binSum z (a i) * (star (u i)*u i).re) ∧
      ∃ t : ℝ, 0 < t ∧
        (∑ i, (x i+t)⁻¹ * (star (u i)*u i).re) <
          ∑ i, (y i+t)⁻¹ * (star (v i)*v i).re := by
  let c := (Real.sqrt (2/3) : ℂ)
  let d := (Real.sqrt (1/3) : ℂ)
  have hc : star c * c = ((2/3 : ℝ) : ℂ) := binThree_weight (by norm_num)
  have hd : star d * d = ((1/3 : ℝ) : ℂ) := binThree_weight (by norm_num)
  refine ⟨![7/8,8/65,1/520],![64/65,1/65],![0,c,d],![d,c],![0,3,9],![0,6],65/64,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_succ]
  · norm_num [Fin.sum_univ_succ]
  · simp only [dotProduct, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Pi.star_apply,hc,hd]
    norm_num
  · simp only [dotProduct, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Pi.star_apply,hc,hd]
    norm_num
  · norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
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

theorem binThree_thirteen :
    ∃ (x : Fin 3 → ℝ) (y : Fin 2 → ℝ) (u : Fin 3 → ℂ) (v : Fin 2 → ℂ)
      (a : Fin 3 → ℕ) (b : Fin 2 → ℕ) (r : ℝ),
      (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧ (∑ i, x i) = 1 ∧ (∑ i, y i) = 1 ∧
      star u ⬝ᵥ u = 1 ∧ star v ⬝ᵥ v = 1 ∧ 0 < r ∧
      (∀ i, a i ≤ 13) ∧ (∀ i, b i ≤ 13) ∧
      (∀ i, 2^a i * r ≤ (x i)⁻¹) ∧ (∀ i, (y i)⁻¹ ≤ 2^b i * r) ∧
      (∀ z : ℝ, 1/2 ≤ z → z ≤ 2 →
        (∑ i, binSum z (b i+1) * (star (v i)*v i).re) ≤
          ∑ i, binSum z (a i) * (star (u i)*u i).re) ∧
      ∃ t : ℝ, 0 < t ∧
        (∑ i, (x i+t)⁻¹ * (star (u i)*u i).re) <
          ∑ i, (y i+t)⁻¹ * (star (v i)*v i).re := by
  let c := (Real.sqrt (3/4) : ℂ)
  let d := (Real.sqrt (1/4) : ℂ)
  have hc : star c * c = ((3/4 : ℝ) : ℂ) := binThree_weight (by norm_num)
  have hd : star d * d = ((1/4 : ℝ) : ℂ) := binThree_weight (by norm_num)
  refine ⟨![31/32,8/257,1/8224],![256/257,1/257],![0,c,d],![d,c],![0,5,13],![0,8],257/256,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_succ]
  · norm_num [Fin.sum_univ_succ]
  · simp only [dotProduct, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Pi.star_apply,hc,hd]
    norm_num
  · simp only [dotProduct, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Pi.star_apply,hc,hd]
    norm_num
  · norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro z hz _
    have hp : 0 ≤ z := by linarith only [hz]
    rw [← sub_nonneg]
    have h : 0 ≤ z * (z-1)^2 * (z+1)^3 * (z^2+1)^3 / 4 := by positivity
    convert h using 1
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
      Matrix.cons_val_zero, Matrix.cons_val_succ,hc,hd]
    norm_num [binSum,Finset.sum_range_succ]
    ring
  · refine ⟨4/257,by norm_num,?_⟩
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
      Matrix.cons_val_zero, Matrix.cons_val_succ,hc,hd]
    norm_num

end QuantumCommon
