import QuantumCommon.SpinEdge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Angular coordinates for the continuous boundary. -/
namespace QuantumCommon
open Real

theorem spin_angle {h m j : ℕ} {θ φ ψ : ℝ} (hh : 0 < h)
    (hφ : 0 ≤ φ) (hψ : 0 ≤ ψ) (ht : φ + ψ ≤ θ) (hq : θ ≤ π/2)
    (hm : (m : ℝ)/h = sin φ ^ 2) (hj : (j : ℝ)/h = sin ψ ^ 2) :
    cos θ * √(m : ℝ) ≤ sin θ * √((h : ℝ) - m) ∧
    (j : ℝ) ≤ (sin θ * √((h : ℝ) - m) - cos θ * √(m : ℝ))^2 := by
  have hh' : 0 < (h : ℝ) := by exact_mod_cast hh
  have hx : 0 ≤ sin φ := sin_nonneg_of_nonneg_of_le_pi hφ (by linarith)
  have hy : 0 ≤ cos φ := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hz : 0 ≤ sin ψ := sin_nonneg_of_nonneg_of_le_pi hψ (by linarith)
  have hm' := (div_eq_iff hh'.ne').mp hm
  have hj' := (div_eq_iff hh'.ne').mp hj
  have hx' : √(m : ℝ) = √(h : ℝ) * sin φ := by
    rw [hm', Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hx, mul_comm]
  have hy' : √((h : ℝ) - m) = √(h : ℝ) * cos φ := by
    have hd : (h : ℝ) - m = cos φ ^ 2 * h := by
      rw [hm', show cos φ ^ 2 = 1 - sin φ ^ 2 by linarith [Real.sin_sq_add_cos_sq φ]]
      ring
    rw [hd, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hy, mul_comm]
  have hsin : sin ψ ≤ sin (θ - φ) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have he : sin θ * √((h : ℝ) - m) - cos θ * √(m : ℝ) = √(h : ℝ) * sin (θ - φ) := by
    rw [hx', hy', sin_sub]
    ring
  refine ⟨sub_nonneg.mp (he.symm ▸ mul_nonneg (sqrt_nonneg _) (hz.trans hsin)), ?_⟩
  rw [he, mul_pow, Real.sq_sqrt hh'.le, hj', mul_comm (sin ψ ^ 2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hsin 2) hh'.le

end QuantumCommon
