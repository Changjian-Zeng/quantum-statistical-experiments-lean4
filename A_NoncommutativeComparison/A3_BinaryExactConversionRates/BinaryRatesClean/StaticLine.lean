import StaticDistance

noncomputable section

namespace SphereMoments

open Matrix CircleLimits MeasureTheory

variable {D : Type} [Fintype D] [Nonempty D] {x : D → ℂ}

theorem axis_line (d : Fintype.card D = 1) (u : star x ⬝ᵥ x = 1)
    {z : D → ℂ} (v : star z ⬝ᵥ z = 1) : axisCoord x z = 1 := by
  let _ : Subsingleton D := Fintype.card_le_one_iff_subsingleton.mp d.le
  let _ : Unique D := ⟨⟨Classical.arbitrary D⟩, fun _ => Subsingleton.elim _ _⟩
  have e (w : D → ℂ) (h : star w ⬝ᵥ w = 1) : ‖w default‖ ^ 2 = 1 := by
    simpa only [dotProduct, Fintype.sum_unique, Pi.star_apply, norm_mul, norm_star,
      norm_one, sq] using congrArg norm h
  rw [axisCoord, dotProduct, Fintype.sum_unique, Pi.star_apply, norm_mul, norm_star,
    mul_pow, e x u, e z v, one_mul]

theorem static_line [DecidableEq D] (d : Fintype.card D = 1) (u : star x ⬝ᵥ x = 1)
    (B : (D → ℂ) → ℝ) (m : ℕ) : StaticBound B x m := by
  intro j _
  refine ⟨0, ⟨0, by rw [mulVec_zero]⟩, integral_nonpos_of_ae ?_⟩
  filter_upwards [directions_unit D] with z v
  simp [residual, axis_line d u v, drift, bend, amplitude]

end SphereMoments

#print axioms SphereMoments.axis_line
#print axioms SphereMoments.static_line
