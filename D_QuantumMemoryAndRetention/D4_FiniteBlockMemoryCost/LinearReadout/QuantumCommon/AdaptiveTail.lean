import QuantumCommon.AdaptiveDual
import QuantumCommon.AdaptivePrefix

/-! Summing two complementary contributions at a strict threshold. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {F I : Type} [Fintype F] [DecidableEq F] [Fintype I] {d : ℕ}
    {P Q : Matrix F F ℂ}

theorem adaptive_tail (x y : Fin d → F → ℂ) (p q : Fin d → ℝ)
    (hx : ∑ i, vecProj (x i) ≤ (((32/31 : ℝ)^2 : ℝ) : ℂ) • (1 : Matrix F F ℂ))
    (hy : ∑ j, vecProj (y j) ≤ (((32/31 : ℝ)^2 : ℝ) : ℂ) • (1 : Matrix F F ℂ))
    (hP : spectralState x p ≤ (((32/31 : ℝ)^2 : ℝ) : ℂ) • P)
    (hQ : spectralState y q ≤ (((32/31 : ℝ)^2 : ℝ) : ℂ) • Q)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (M : I → Matrix F F ℂ) (hm : ∀ i, (M i).PosSemidef) (hs : ∑ i, M i = 1)
    (u : ℝ) (hu : 0 ≤ u) :
    let Z := strictEffect M P Q u
    ∑ i, ∑ j, (u * q j * ‖star (x i) ⬝ᵥ (Z *ᵥ y j)‖ ^ 2 +
      p i * ‖star (x i) ⬝ᵥ ((1-Z) *ᵥ y j)‖ ^ 2) ≤
      2 * readoutRisk (testRow M P) (testRow M Q) u := by
  dsimp only
  obtain ⟨hz,hle,hr⟩ := strict_effect M hm hs P Q u
  have hd := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hle)
  have h₁ := adaptive_dual_left x y p hy hP hp hd (sub_le_self _ hz.nonneg)
  have h₂ := adaptive_dual_right x y q hx hQ hq hz hle
  rw [hr]
  simp only [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  simp only [← Finset.mul_sum] at h₁
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ hu]

end QuantumCommon
