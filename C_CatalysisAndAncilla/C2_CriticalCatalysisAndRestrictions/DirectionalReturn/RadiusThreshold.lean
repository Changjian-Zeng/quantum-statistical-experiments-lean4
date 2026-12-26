import RadiusValue

noncomputable section
namespace AuxiliaryRadius
open Real Set
set_option maxHeartbeats 1300000

variable {u v A B J : ℝ}

theorem least_radius (hu : 0 < u) (hv : u < v) (ha : 0 ≤ A)
    (size : A^2 ≤ u*v/(u+v)) (level : exponent u v A = B) :
    IsLeast {r : ℝ | 0 ≤ r ∧ Admits u v r (exp B)} A := by
  refine ⟨⟨ha,(radius_iff hu hv ha size).mpr (by rw [level])⟩,?_⟩
  intro r hr
  have l := exp_le_exp.mp (center_lower hu hv hr.2)
  rw [← level,exponent,exponent] at l
  have pos := sub_pos.mpr (one_div_lt_one_div_of_lt hu hv)
  have t : A^2 ≤ r^2 := (mul_le_mul_iff_right₀ pos).mp (by linarith only [l])
  nlinarith [hr.1]

def radius (u v J : ℝ) := sqrt (J/(1/u-1/v))

theorem one_gain (hu : 0 < u) (hv : u < v) (hj : 0 < J) (hs : J ≤ 1/10)
    (k : ℕ) (hk : 2 ≤ k) (level : log (sqrt (v/u)) = J*((k:ℝ)-1/2)) :
    (radius u v J)^2 < u*v/(u+v) ∧
    IsLeast {r : ℝ | 0 ≤ r ∧ Admits u v r (exp (((k:ℝ)-1)*J))} (radius u v J) := by
  have h := hu.trans hv
  have d := sub_pos.mpr (one_div_lt_one_div_of_lt hu hv)
  have eq : (radius u v J)^2 = J/(1/u-1/v) := sq_sqrt (div_pos hj d).le
  have x : 3*J ≤ log (v/u) := by
    rw [log_sqrt (by positivity)] at level
    have t : (2:ℝ) ≤ k := by exact_mod_cast hk
    linarith only [level,mul_le_mul_of_nonneg_right t hj.le]
  have r := x.trans (log_le_sub_one_of_pos (div_pos h hu))
  have v₁ : (3*J+1)*u ≤ v :=
    (le_div_iff₀ hu).mp (by linarith only [r])
  have v₂ : J*(u+v) < v-u := by
    have q := mul_le_mul_of_nonneg_left v₁ (by linarith : 0 ≤ 1-J)
    have p := mul_pos (mul_pos hu hj) (by linarith : 0 < 1-3*J)
    linarith only [q,p]
  have sm : (radius u v J)^2 < u*v/(u+v) := by
    rw [eq,div_lt_iff₀ d,show u*v/(u+v)*(1/u-1/v) = (v-u)/(u+v) by
      field_simp]
    exact (lt_div_iff₀ (by positivity)).mpr v₂
  refine ⟨sm,least_radius hu hv (sqrt_nonneg _) sm.le ?_⟩
  rw [log_sqrt (by positivity),log_div h.ne' hu.ne'] at level
  rw [exponent,eq,mul_div_cancel₀ _ d.ne']
  linarith

theorem strict_pair (hu : 0 < u) (hv : u < v) (ha : 0 ≤ A)
    (size : A^2 < u*v/(u+v)) (h : exponent u v A = B) :
    ∀ b > A/2, ∃ r : ℝ, A < r ∧ r/2 < b ∧ r^2 ≤ u*v/(u+v) ∧
      exp (exponent u v r) < exp B ∧
      ∀ x, curve u (x-r)+curve u (x-(-r)) < exp B * (curve v (x-r)+curve v (x-(-r))) := by
  intro b hb
  have y : A < sqrt (u*v/(u+v)) := by
    have p := sq_sqrt ((sq_nonneg A).trans size.le)
    nlinarith [sqrt_nonneg (u*v/(u+v))]
  obtain ⟨r,hr,ht⟩ := exists_between (lt_min (by linarith : A < 2*b) y)
  have z := ha.trans_lt hr
  have u₁ := (lt_min_iff.mp ht).2
  have sm := pow_le_pow_left₀ z.le u₁.le 2
  rw [sq_sqrt ((sq_nonneg A).trans size.le)] at sm
  have g : exp (exponent u v r) < exp B := by
    rw [← h,exp_lt_exp,exponent,exponent]
    linarith only [mul_lt_mul_of_pos_left (show A^2 < r^2 by nlinarith)
      (sub_pos.mpr (one_div_lt_one_div_of_lt hu hv))]
  exact ⟨r,hr,by linarith [(lt_min_iff.mp ht).1],sm,g,fun x =>
    (twin_upper hu hv z.le sm x).trans_lt (mul_lt_mul_of_pos_right g
      (add_pos (exp_pos _) (exp_pos _)))⟩

end AuxiliaryRadius
