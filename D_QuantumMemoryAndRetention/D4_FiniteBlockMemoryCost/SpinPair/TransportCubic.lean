import AngleTaylor

noncomputable section
namespace AngleQuartic
open AngleTaylor Set

def transportThird (f g k z : ℝ → ℂ) (t u : ℝ) :=
  transport f g k t u + ((t:ℂ)-u)^3/6*z u

theorem third_deriv {f g k z : ℝ → ℂ} {u : ℝ} {v : ℂ}
    (df : HasDerivAt f (g u) u) (dg : HasDerivAt g (k u) u)
    (dk : HasDerivAt k (z u) u) (dz : HasDerivAt z v u) (t : ℝ) :
    HasDerivAt (transportThird f g k z t) (((t:ℂ)-u)^3/6*v) u := by
  have a : HasDerivAt (fun w : ℝ => (t:ℂ)-w) (-1) u := by
    simpa using! (hasDerivAt_id' u).ofReal_comp.const_sub (t:ℂ)
  have b := ((a.pow 3).div_const (6:ℂ)).fun_mul dz
  convert! (transport_deriv df dg dk t).add b using 1
  simp only [Pi.pow_apply]
  ring

theorem third_bound {f g k z w : ℝ → ℂ} {t M : ℝ}
    (df : ∀ u, |u| ≤ |t| → HasDerivAt f (g u) u)
    (dg : ∀ u, |u| ≤ |t| → HasDerivAt g (k u) u)
    (dk : ∀ u, |u| ≤ |t| → HasDerivAt k (z u) u)
    (dz : ∀ u, |u| ≤ |t| → HasDerivAt z (w u) u)
    (bound : ∀ u, |u| ≤ |t| → ‖w u‖ ≤ M) :
    ‖f t - (f 0 + t*g 0 + (t:ℂ)^2/2*k 0 + (t:ℂ)^3/6*z 0)‖ ≤ M/6*|t|^4 := by
  let v := fun u : ℝ => ((t:ℂ)-u)^3/6*w u
  have d (u : ℝ) (hu : u ∈ uIcc 0 t) :
      HasDerivWithinAt (transportThird f g k z t) (v u) (uIcc 0 t) u := by
    have a := (radial_bounds hu).1
    exact (third_deriv (df u a) (dg u a) (dk u a) (dz u a) t).hasDerivWithinAt
  have b (u : ℝ) (hu : u ∈ uIcc 0 t) : ‖v u‖ ≤ |t|^3/6*M := by
    obtain ⟨a,l⟩ := radial_bounds hu
    unfold v
    rw [norm_mul,norm_div,norm_pow,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_ofNat]
    exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) l 3)
      (by norm_num)) (bound _ a) (norm_nonneg _) (by positivity)
  have e := (convex_uIcc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le d b
    left_mem_uIcc right_mem_uIcc
  simp only [transportThird,transport,Complex.ofReal_zero,sub_self,sub_zero,zero_mul,
    show (0:ℂ)^2 = 0 by norm_num,show (0:ℂ)^3 = 0 by norm_num,zero_div,add_zero,
    Real.norm_eq_abs] at e
  exact e.trans_eq (by ring)

end AngleQuartic