import SphereBase

noncomputable section

namespace SphereMoments

def height (p t : ℝ) : ℝ := p + Real.exp t * (1 - p)

def tilt (d : ℕ) (p t : ℝ) : ℝ := (height p t ^ d)⁻¹

def drift (d : ℕ) (p t : ℝ) : ℝ := d * Real.exp t * (1 - p) / height p t

def bend (d : ℕ) (p t : ℝ) : ℝ :=
  d * Real.exp t * (1 - p) * p / height p t ^ 2

variable {p : ℝ}

theorem height_pos (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) : 0 < height p t := by
  rcases hp.1.eq_or_lt with e | h
  · rw [height, ← e, sub_zero, mul_one, zero_add]
    exact Real.exp_pos t
  exact add_pos_of_pos_of_nonneg h (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hp.2))

theorem height_deriv (p t : ℝ) :
    HasDerivAt (height p) (Real.exp t * (1 - p)) t :=
  ((Real.hasDerivAt_exp t).mul_const (1 - p)).const_add p

theorem tilt_deriv (d : ℕ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    HasDerivAt (tilt d p) (-drift d p t * tilt d p t) t := by
  have pos := height_pos hp t
  convert ((height_deriv p t).pow d).inv (pow_ne_zero d pos.ne') using 1
  · rfl
  cases d with
  | zero => simp [drift]
  | succ d =>
    simp only [drift, tilt, Pi.pow_apply, Nat.succ_sub_one, pow_succ]
    field_simp

theorem drift_deriv (d : ℕ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    HasDerivAt (drift d p) (bend d p t) t := by
  have pos := height_pos hp t
  convert (((Real.hasDerivAt_exp t).const_mul (d : ℝ)).mul_const (1 - p)).div
    (height_deriv p t) pos.ne' using 1
  · rfl
  unfold bend
  congr 1
  unfold height
  ring

theorem tilt_second (d : ℕ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    HasDerivAt (fun s => -drift d p s * tilt d p s)
      ((drift d p t ^ 2 - bend d p t) * tilt d p t) t := by
  convert (drift_deriv d hp t).neg.mul (tilt_deriv d hp t) using 1
  rw [Pi.neg_apply]
  ring

end SphereMoments

#print axioms SphereMoments.height
#print axioms SphereMoments.tilt
#print axioms SphereMoments.drift
#print axioms SphereMoments.bend
#print axioms SphereMoments.height_pos
#print axioms SphereMoments.height_deriv
#print axioms SphereMoments.tilt_deriv
#print axioms SphereMoments.drift_deriv
#print axioms SphereMoments.tilt_second
