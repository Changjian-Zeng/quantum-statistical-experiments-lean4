import TangentSquare
import ResidualData

noncomputable section
namespace SphereMoments
open Matrix MeasureTheory QCert QuantumCommon CircleLimits
open scoped Matrix.Norms.L2Operator

variable {D : Type} [Fintype D]

theorem tangent_curvature {t : ℝ} {v w r : D → ℂ} {A : Sq D}
    (m : ℕ) (h : t ∈ Set.Icc (0:ℝ) 1) (k : -(star v ⬝ᵥ v).re ≤ quad A v)
    (c : w - r = ((m : ℂ) + (Fintype.card D : ℂ)) • v +
      ((m : ℂ) * (t : ℂ)) • (A *ᵥ v)) :
    (Fintype.card D : ℝ) * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ w).re - (star v ⬝ᵥ r).re := by
  have a : 0 ≤ (star v ⬝ᵥ v).re := by rw [jdGram_size_sq]; exact sq_nonneg _
  have b := add_nonneg (mul_nonneg (sub_nonneg.mpr h.2) a)
    (mul_nonneg h.1 (neg_le_iff_add_nonneg.mp k))
  have g := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) b
  unfold quad at g
  rw [← Complex.sub_re, ← dotProduct_sub, c, dotProduct_add,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
    Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_add, zero_mul, mul_zero, sub_zero]
  linarith only [g]

theorem mixed_integral_nonneg {B : (D → ℂ) → ℝ}
    (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z) (m : ℕ) (v : C(D → ℂ, D → ℂ))
    (M : (D → ℂ) → Sq D) (h : ∀ z, star z ⬝ᵥ z = 1 →
      (∀ i j, M z i j - M z j i = z i * v z j - z j * v z i) ∧
      (∀ i, star z ⬝ᵥ M z i = -v z i)) :
    0 ≤ ∫ z, mixedSquare (M z) / B z ^ m ∂directions D := by
  apply integral_nonneg_of_ae
  filter_upwards [directions_unit D] with z hz
  obtain ⟨a, b⟩ := h z hz
  exact div_nonneg (mixed_nonneg hz a b) (pow_nonneg (p z hz).le m)

end SphereMoments

#print axioms SphereMoments.tangent_curvature
#print axioms SphereMoments.mixed_integral_nonneg
