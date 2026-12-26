import PolarVolume
import Mathlib.MeasureTheory.Integral.Gamma

noncomputable section
namespace SphereMoments
open MeasureTheory Set Real

theorem radial_density (n : ℕ) (f : ℝ → ℝ) :
    (∫ r : Ioi (0 : ℝ), f r.val ∂Measure.volumeIoiPow n) =
      ∫ t in Ioi (0 : ℝ), t^n * f t := by
  rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (by simp)]
  refine Eq.trans ?_ (integral_subtype_comap measurableSet_Ioi (fun t : ℝ => t^n * f t))
  apply integral_congr_ae
  refine .of_forall fun r => ?_
  change (ENNReal.ofReal (r.val ^ n)).toReal • f r.val = r.val ^ n * f r.val
  rw [ENNReal.toReal_ofReal (pow_nonneg (mem_Ioi.mp r.property).le n), smul_eq_mul]

theorem gaussian_radial_value {d : ℕ} (p : 0 < d) {q : ℝ} (h : 0 < q) :
    (∫ r : Ioi (0 : ℝ), exp (-(q * r.val^2)) ∂Measure.volumeIoiPow (2*d - 1)) =
      ((d-1).factorial : ℝ) / 2 / q^d := by
  rw [radial_density _ (fun t => exp (-(q * t^2)))]
  have e : (↑(2*d - 1 : ℕ) + (1 : ℝ)) / 2 = d := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*d), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  have g : Gamma (d : ℝ) = ((d-1).factorial : ℝ) := by
    simpa only [Nat.cast_sub p, Nat.cast_one, sub_add_cancel] using Gamma_nat_eq_factorial (d-1)
  have l : -1 < (↑(2*d - 1 : ℕ) : ℝ) := neg_one_lt_zero.trans_le (Nat.cast_nonneg _)
  have a := integral_rpow_mul_exp_neg_mul_rpow two_pos l h
  rw [neg_div, e, Real.rpow_neg h.le, Real.rpow_natCast, g] at a
  simp only [Real.rpow_two, Real.rpow_natCast, neg_mul] at a
  rw [a]
  ring

theorem radial_gaussian {d : ℕ} (p : 0 < d) {q : ℝ} (h : 0 < q) :
    Integrable (fun r : Ioi (0 : ℝ) => exp (-(q * r.val^2))) (Measure.volumeIoiPow (2*d - 1)) ∧
      (∫ r : Ioi (0 : ℝ), exp (-(q * r.val^2)) ∂Measure.volumeIoiPow (2*d - 1)) =
        ((d-1).factorial : ℝ) / 2 / q^d := by
  refine ⟨?_, gaussian_radial_value p h⟩
  by_contra n
  have e := gaussian_radial_value p h
  rw [integral_undef n] at e
  exact (ne_of_gt (div_pos (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) two_pos)
    (pow_pos h d))) e.symm

end SphereMoments

#print axioms SphereMoments.radial_density
#print axioms SphereMoments.gaussian_radial_value
#print axioms SphereMoments.radial_gaussian
