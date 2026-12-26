import QuantumCommon.TrianglePair

/-! Cancellation of the prescribed entries of a residual matrix. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {F : Type} [Fintype F] {d : ℕ}
    (x y a b : Fin d → F → ℂ) (W : Fin d → Fin d → Prop) [DecidableRel W]
    (δ : Fin d → Fin d → ℝ) (D : Matrix (Fin d) (Fin d) ℂ)

private theorem triangle_zeros
    (hd : ∀ i j p q, i ≤ p → j ≤ q → W p q → W i j)
    (hx : ∀ p i, p < i → star (x p) ⬝ᵥ a i = 0)
    (hy : ∀ q j, q < j → star (y q) ⬝ᵥ b j = 0)
    (ha : ∀ i j, W i j → star (a i) ⬝ᵥ y j = 0)
    (hb : ∀ i j, W i j → star (x i) ⬝ᵥ b j = 0)
    {p q : Fin d} (hpq : W p q) (i j : Fin d) :
    star (x p) ⬝ᵥ
      ((if W i j then pairEffect (a i) (b j) (δ i j) (D i j) else 0) *ᵥ y q) =
      D i j * (star (x p) ⬝ᵥ a i) * (star (b j) ⬝ᵥ y q) := by
  have hy' (h : q < j) : star (b j) ⬝ᵥ y q = 0 := by
    rw [Matrix.star_dotProduct, hy q j h, star_zero]
  by_cases hij : W i j
  · rw [ite_eq_left hij, triangle_pair]
    have h1 : (star (x p) ⬝ᵥ a i) * (star (a i) ⬝ᵥ y q) = 0 := by
      rcases lt_or_ge p i with h|h
      · rw [hx p i h, zero_mul]
      · rw [ha i q (hd i q p q h le_rfl hpq), mul_zero]
    have h2 : (star (x p) ⬝ᵥ b j) * (star (b j) ⬝ᵥ y q) = 0 := by
      rcases lt_or_ge q j with h|h
      · rw [hy' h, mul_zero]
      · rw [hb p j (hd p j p q le_rfl h hpq), zero_mul]
    have h3 : (star (x p) ⬝ᵥ b j) * (star (a i) ⬝ᵥ y q) = 0 := by
      rcases le_or_gt j q with h|h
      · rw [hb p j (hd p j p q le_rfl h hpq), zero_mul]
      · rw [ha i q (hd i q i j le_rfl h.le hij), mul_zero]
    simp only [mul_assoc, h1, h2, h3, mul_zero, zero_add, add_zero]
  · rw [ite_eq_right hij, zero_mulVec, dotProduct_zero]
    rcases lt_or_ge p i with h|h
    · rw [hx p i h, mul_zero, zero_mul]
    · have hh : q < j := lt_of_not_ge fun hj => hij (hd i j p q h hj hpq)
      rw [hy' hh, mul_zero]

theorem triangle_weak
    (hd : ∀ i j p q, i ≤ p → j ≤ q → W p q → W i j)
    (hx : ∀ p i, p < i → star (x p) ⬝ᵥ a i = 0)
    (hy : ∀ q j, q < j → star (y q) ⬝ᵥ b j = 0)
    (ha : ∀ i j, W i j → star (a i) ⬝ᵥ y j = 0)
    (hb : ∀ i j, W i j → star (x i) ⬝ᵥ b j = 0)
    {p q : Fin d} (hpq : W p q) :
    star (x p) ⬝ᵥ ((∑ i, ∑ j, if W i j then pairEffect (a i) (b j) (δ i j) (D i j)
      else 0) *ᵥ y q) =
      star (x p) ⬝ᵥ (((Matrix.of a)ᵀ * D * ((Matrix.of b)ᵀ)ᴴ) *ᵥ y q) := by
  rw [triangle_cross]
  simp only [Matrix.sum_mulVec, dotProduct_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    triangle_zeros x y a b W δ D hd hx hy ha hb hpq i j

theorem triangle_cancel [DecidableEq F]
    (hd : ∀ i j p q, i ≤ p → j ≤ q → W p q → W i j)
    (hx : ∀ p i, p < i → star (x p) ⬝ᵥ a i = 0)
    (hy : ∀ q j, q < j → star (y q) ⬝ᵥ b j = 0)
    (ha : ∀ i j, W i j → star (a i) ⬝ᵥ y j = 0)
    (hb : ∀ i j, W i j → star (x i) ⬝ᵥ b j = 0)
    (hD : (Matrix.of a)ᵀ * D * ((Matrix.of b)ᵀ)ᴴ = 1)
    {p q : Fin d} (hpq : W p q) :
    star (x p) ⬝ᵥ ((1 - ∑ i, ∑ j, if W i j then pairEffect (a i) (b j) (δ i j) (D i j)
      else 0) *ᵥ y q) = 0 := by
  rw [Matrix.sub_mulVec, dotProduct_sub, triangle_weak x y a b W δ D hd hx hy ha hb hpq,
    hD, sub_self]

end QuantumCommon
