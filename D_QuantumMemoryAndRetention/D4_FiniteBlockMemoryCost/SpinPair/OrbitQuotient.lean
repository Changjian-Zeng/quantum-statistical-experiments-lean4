import CubicExponent

noncomputable section
namespace AngleCubic
open AngleContact AngleCircle AngleLocal Real

def center (c s R : ℝ) (N j : ℕ) := (c+s*R)^(N-j) * (s-c*R)^j

theorem center_pos {c s R : ℝ} (e : Interior c s R) (N j : ℕ) :
    0 < center c s R N j :=
  mul_pos (pow_pos e.plus _) (pow_pos e.minus _)

theorem orbit_zero (c s R : ℝ) (N i j : ℕ) :
    orbit c s R N i j 0 = (center c s R N j : ℂ) := by
  simp [orbit,position,wave,center]

theorem density_ratio {c s R x y t : ℝ} {N i j : ℕ}
    (e : Interior c s R) (hj : j ≤ N)
    (ix : (i:ℝ)=(N:ℝ)*x) (jy : (j:ℝ)=(N:ℝ)*y)
    (ht : |t| < π/2) :
    Complex.exp (delta c s R N x y t) = orbit c s R N i j t / (center c s R N j : ℂ) := by
  rw [delta,← ix,← jy,Complex.exp_sub]
  change density c s R N i j t / density c s R N i j 0 = _
  have z : |(0:ℝ)| < π/2 := by rw [abs_zero]; exact Real.pi_div_two_pos
  rw [integer_density e.left e.right e.radius e.inside ht i hj,
    integer_density e.left e.right e.radius e.inside z i hj,orbit_zero]
  have u : (R:ℂ) ≠ 0 := by exact_mod_cast e.radius.ne'
  exact mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero _ u))

theorem real_ratio {c s R x y t : ℝ} {N i j : ℕ}
    (e : Interior c s R) (hj : j ≤ N)
    (ix : (i:ℝ)=(N:ℝ)*x) (jy : (j:ℝ)=(N:ℝ)*y)
    (ht : |t| < π/2) :
    (Complex.exp (delta c s R N x y t)).re =
      (orbit c s R N i j t).re / center c s R N j := by
  rw [density_ratio e hj ix jy ht,div_eq_mul_inv,← Complex.ofReal_inv,div_eq_mul_inv]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

theorem target_real (Λ v : ℝ) :
    (Complex.exp (target Λ v)).re = Real.exp (-(v^2)) * Real.cos ((Λ-1)*v + v^3/3) := by
  rw [Complex.exp_re]
  simp only [target,Complex.add_re,Complex.add_im,Complex.mul_I_re,Complex.mul_I_im,
    Complex.ofReal_re,Complex.ofReal_im,neg_zero,zero_add,add_zero]

end AngleCubic