import AngleJets

noncomputable section
namespace AngleTaylor
open Set

def transport (f g k : ℝ → ℂ) (t u : ℝ) :=
  f u + ((t:ℂ)-u)*g u + ((t:ℂ)-u)^2/2*k u

theorem transport_deriv {f g k : ℝ → ℂ} {u : ℝ} {v : ℂ}
    (df : HasDerivAt f (g u) u) (dg : HasDerivAt g (k u) u)
    (dk : HasDerivAt k v u) (t : ℝ) :
    HasDerivAt (transport f g k t) (((t:ℂ)-u)^2/2*v) u := by
  have a : HasDerivAt (fun z : ℝ => (t:ℂ)-z) (-1) u := by
    simpa using! (hasDerivAt_id' u).ofReal_comp.const_sub (t:ℂ)
  have b := ((a.pow 2).div_const (2:ℂ)).fun_mul dk
  convert! (df.add (a.fun_mul dg)).add b using 1
  simp only [Pi.pow_apply]
  ring

theorem radial_bounds {t u : ℝ} (h : u ∈ uIcc 0 t) :
    |u| ≤ |t| ∧ |t-u| ≤ |t| := by
  rcases mem_uIcc.mp h with ⟨a,b⟩|⟨a,b⟩
  · rw [abs_of_nonneg a,abs_of_nonneg (a.trans b),abs_of_nonneg (sub_nonneg.mpr b)]
    exact ⟨b,sub_le_self t a⟩
  · rw [abs_of_nonpos b,abs_of_nonpos (a.trans b),abs_of_nonpos (sub_nonpos.mpr a)]
    exact ⟨neg_le_neg a,by linarith⟩

theorem transport_bound {f g k z : ℝ → ℂ} {t M : ℝ}
    (df : ∀ u, |u| ≤ |t| → HasDerivAt f (g u) u)
    (dg : ∀ u, |u| ≤ |t| → HasDerivAt g (k u) u)
    (dk : ∀ u, |u| ≤ |t| → HasDerivAt k (z u) u)
    (bound : ∀ u, |u| ≤ |t| → ‖z u‖ ≤ M) :
    ‖f t - (f 0 + t*g 0 + (t:ℂ)^2/2*k 0)‖ ≤ M/2*|t|^3 := by
  let v := fun u : ℝ => ((t:ℂ)-u)^2/2*z u
  have d (u : ℝ) (hu : u ∈ uIcc 0 t) :
      HasDerivWithinAt (transport f g k t) (v u) (uIcc 0 t) u := by
    have a := (radial_bounds hu).1
    exact (transport_deriv (df u a) (dg u a) (dk u a) t).hasDerivWithinAt
  have b (u : ℝ) (hu : u ∈ uIcc 0 t) : ‖v u‖ ≤ |t|^2/2*M := by
    obtain ⟨a,l⟩ := radial_bounds hu
    unfold v
    rw [norm_mul,norm_div,norm_pow,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_ofNat]
    exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) l 2)
      (by norm_num)) (bound _ a) (norm_nonneg _) (by positivity)
  have e := (convex_uIcc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le d b
    left_mem_uIcc right_mem_uIcc
  simp only [transport,Complex.ofReal_zero,sub_self,sub_zero,zero_mul,
    show (0:ℂ)^2 = 0 by norm_num,zero_div,add_zero,Real.norm_eq_abs] at e
  exact e.trans_eq (by ring)

end AngleTaylor