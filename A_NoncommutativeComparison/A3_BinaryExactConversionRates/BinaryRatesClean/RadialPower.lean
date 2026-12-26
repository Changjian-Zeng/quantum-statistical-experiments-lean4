import RadialGaussian

noncomputable section
namespace SphereMoments
open MeasureTheory Set Real

theorem radial_power {d : ℕ} (p : 0 < d) (m : ℕ) :
    (∫ r : Ioi (0 : ℝ), exp (-(r.val^2)) * r.val^(2*m) ∂Measure.volumeIoiPow (2*d - 1)) =
      ((d+m-1).factorial : ℝ) / 2 := by
  have h := gaussian_radial_value (show 0 < d + m by omega) one_pos
  simp only [one_mul, one_pow, div_one] at h
  rw [radial_density _ (fun t => exp (-(t^2)))] at h
  rw [radial_density _ (fun t => exp (-(t^2)) * t^(2*m)), ← h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp only
  rw [show 2*(d+m)-1 = (2*d-1) + 2*m by omega, pow_add]
  ring

theorem radial_pull {d : ℕ} (p : 0 < d) {q : ℝ} (h : 0 < q) (v : ℝ) :
    (∫ r : Ioi (0 : ℝ), exp (-(q * r.val^2)) * v ∂Measure.volumeIoiPow (2*d - 1)) =
      (((d-1).factorial : ℝ) / 2) * (v / q^d) := by
  rw [integral_mul_const, gaussian_radial_value p h]
  ring

end SphereMoments

#print axioms SphereMoments.radial_power
#print axioms SphereMoments.radial_pull
