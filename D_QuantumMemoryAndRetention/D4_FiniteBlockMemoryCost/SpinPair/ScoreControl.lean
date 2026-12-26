import ScorePath

noncomputable section
namespace AngleScore
open Real Filter Topology Set

variable {a b t u v : ℝ}

theorem speed_norm (h : 0 < min a (a+b)) (ht : 0 ≤ t) (hv : |t*v| < π/2) :
    ‖speed a b v t‖ ≤ |b| / min a (a+b) * (1+|v|) := by
  have m := (edge_lower ht hv a b).trans (Complex.re_le_norm _)
  have z := mul_le_of_le_one_left (norm_nonneg (Z v))
    (show ‖E v t‖ ≤ 1 by rw [E_norm]; exact exp_le_one_iff.mpr (by linarith))
  rw [speed,norm_div,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,div_mul_eq_mul_div]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (z.trans (Z_bound v))
    (abs_nonneg b)) h m

theorem in_arc (ht : t ∈ Icc 0 u) (hv : |u*v| < π/2) : |t*v| < π/2 := by
  have hn := ht.1.trans ht.2
  rw [abs_mul,abs_of_nonneg hn] at hv
  rw [abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg v)).trans_lt hv

theorem quotient_control (h : 0 < min a (a+b)) (hu : 0 < u) (hv : |u*v| < π/2)
    (z : ℂ) {K : ℝ} (bound : ∀ t ∈ Icc 0 u, ‖speed a b v t-z‖ ≤ K) :
    ‖quotient a b u v-z‖ ≤ K := by
  let f := fun t : ℝ => path a b v t - (t:ℂ)*z
  have d (t : ℝ) (ht : t ∈ Icc 0 u) :
      HasDerivWithinAt f (speed a b v t-z) (Icc 0 u) t := by
    have g : HasDerivAt (fun x : ℝ => (x:ℂ)*z) z t := by
      simpa using ((hasDerivAt_id' t).ofReal_comp.mul_const z)
    exact ((path_deriv h ht.1 (in_arc ht hv)).sub g).hasDerivWithinAt
  have e := norm_image_sub_le_of_norm_deriv_le_segment' d
    (fun t ht => bound t (Ico_subset_Icc_self ht)) u (right_mem_Icc.mpr hu.le)
  have p : quotient a b u v-z = (f u-f 0)/(u:ℂ) := by
    have g : (u:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    unfold quotient f
    push_cast
    field_simp
    ring
  rw [p,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu,div_le_iff₀ hu]
  simpa only [sub_zero] using e

theorem quotient_bound (h : 0 < min a (a+b)) (hu : 0 < u) (hv : |u*v| < π/2) :
    ‖quotient a b u v‖ ≤ |b| / min a (a+b) * (1+|v|) := by
  rw [← sub_zero (quotient _ _ _ _)]
  apply quotient_control h hu hv
  intro t ht
  rw [sub_zero]
  exact speed_norm h ht.1 (in_arc ht hv)

end AngleScore