import KernelTests

noncomputable section

namespace SphereCalculus

open Matrix SphereMoments QuantumCommon

variable {D : Type} [Fintype D] {x y z : D → ℂ}

theorem orthogonal_sum (h : FramePair x y) (u : star z ⬝ᵥ z = 1) :
    axisCoord x z + axisCoord y z ≤ 1 := by
  obtain ⟨a, o, b⟩ := h
  have rev : star y ⬝ᵥ x = 0 := by rw [star_dotProduct y x, o, star_zero]
  let v := z - (star x ⬝ᵥ z) • x - (star y ⬝ᵥ z) • y
  have left : star x ⬝ᵥ v = 0 := by
    simp only [v, dotProduct_sub, dotProduct_smul, a, o, smul_eq_mul, mul_one,
      mul_zero, sub_self]
  have right : star y ⬝ᵥ v = 0 := by
    simp only [v, dotProduct_sub, dotProduct_smul, rev, b, smul_eq_mul, mul_one,
      mul_zero, sub_zero, sub_self]
  have nonneg : 0 ≤ (star v ⬝ᵥ v).re := by rw [jdGram_size_sq]; exact sq_nonneg _
  have project : star v ⬝ᵥ v = star z ⬝ᵥ v := by
    change star (z - (star x ⬝ᵥ z) • x - (star y ⬝ᵥ z) • y) ⬝ᵥ v = _
    rw [star_sub, star_sub, star_smul, star_smul, sub_dotProduct, sub_dotProduct,
      smul_dotProduct, smul_dotProduct, left, right, smul_zero, smul_zero, sub_zero, sub_zero]
  have e (w : D → ℂ) : (star w ⬝ᵥ z) • (star z ⬝ᵥ w) = (axisCoord w z : ℂ) := by
    rw [smul_eq_mul, star_dotProduct z w, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, axisCoord]
  rw [project] at nonneg
  simp only [v, dotProduct_sub, dotProduct_smul, u, e, Complex.sub_re, Complex.one_re,
    Complex.ofReal_re] at nonneg
  linarith

theorem defect_bound [Nonempty D] (h : FramePair x y) (u : star z ⬝ᵥ z = 1) (n : ℕ)
    {r ε R : ℝ} (k : axisCoord x z ^ n * |r| ≤ axisCoord x z ^ n * ε + R) (q : 0 ≤ R) :
    |defect x y z n * r| ≤ (Fintype.card D : ℝ) *
      (ε * (axisCoord x z ^ n * (1 - axisCoord x z)) + R) := by
  have d : 1 ≤ (Fintype.card D : ℝ) := by exact_mod_cast Fintype.card_pos (α := D)
  have a := (axis_mem h.1 u).1
  have b := (axis_mem h.2.2 u).1
  have c : axisCoord y z ≤ 1 - axisCoord x z := by linarith [orthogonal_sum h u]
  have e : |(1 - axisCoord x z) - ((Fintype.card D : ℝ) - 1) * axisCoord y z| ≤
      (Fintype.card D : ℝ) * (1 - axisCoord x z) := by
    have t := mul_le_mul_of_nonneg_left c (sub_nonneg.mpr d)
    have v := mul_nonneg (sub_nonneg.mpr d) b
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [defect, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg a n), mul_right_comm]
  refine (mul_le_mul k e (abs_nonneg _) ((mul_nonneg (pow_nonneg a n) (abs_nonneg r)).trans k)).trans ?_
  nlinarith only [mul_nonneg (mul_nonneg (zero_le_one.trans d) q) a]

end SphereCalculus

#print axioms SphereCalculus.orthogonal_sum
#print axioms SphereCalculus.defect_bound
