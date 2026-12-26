import GramData

noncomputable section

namespace SphereMoments

theorem rate_one {f : ℝ → ℝ} {y t : ℝ} (p : 0 < f t) (h : HasDerivAt f y t) :
    HasDerivAt (fun s => (f s)⁻¹) (rateOne (f t) y) t :=
  h.inv p.ne'

theorem rate_two {f g : ℝ → ℝ} {z t : ℝ} (p : 0 < f t)
    (h : HasDerivAt f (g t) t) (e : HasDerivAt g z t) :
    HasDerivAt (fun s => rateOne (f s) (g s)) (rateTwo (f t) (g t) z) t := by
  convert e.neg.div (h.pow 2) (pow_ne_zero 2 p.ne') using 1
  · rfl
  rw [rateTwo, Pi.neg_apply, Pi.pow_apply]
  field_simp
  ring

theorem rate_sign {x y z : ℝ} (p : 0 < x) (h : y ^ 2 ≤ x * z) :
    x⁻¹ * rateTwo x y z ≤ (rateOne x y) ^ 2 := by
  rw [rateOne, rateTwo]
  field_simp
  nlinarith

end SphereMoments

#print axioms SphereMoments.rate_one
#print axioms SphereMoments.rate_two
#print axioms SphereMoments.rate_sign
