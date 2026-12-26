import AngleTrial

noncomputable section
namespace AngleExtension
open Matrix FlagSlopes FlagCompletion FlagAngles FlagMixture FlagPowers Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1750000

theorem scored {a b s : ℝ} (p : 0 < s) (q : s < 1) (ha : 0 < a) (hb : 0 < b) :
    ∃ h : ℝ, exp (s*h)*a + exp ((s-1)*h)*b = score s a b := by
  have u := sub_pos.mpr q
  let t := (1-s)*b/(s*a)
  let h := log t
  have e : exp h = t := exp_log (by unfold t; positivity)
  have eq : exp (s*h) * (a/(1-s)) = exp ((s-1)*h)*(b/s) := by
    rw [show s*h = (s-1)*h + h by ring,exp_add,e]
    unfold t
    field_simp
  refine ⟨h,?_⟩
  let x := exp (s*h)*(a/(1-s))
  let y := exp ((s-1)*h)*(b/s)
  have w : x ^ (1-s) * y ^ s = score s a b := by
    unfold x y
    rw [score,ite_eq_right p.ne',Real.mul_rpow (exp_pos _).le (div_nonneg ha.le u.le),
      Real.mul_rpow (exp_pos _).le (div_nonneg hb.le p.le),← Real.exp_mul,← Real.exp_mul,
      Real.div_rpow ha.le u.le,Real.div_rpow hb.le p.le,mul_mul_mul_comm,← exp_add,
      show s*h*(1-s)+(s-1)*h*s = 0 by ring,exp_zero,one_mul]
    ring
  have r : exp (s*h)*a = (1-s)*x := by
    unfold x; rw [mul_left_comm,mul_div_cancel₀ _ u.ne']
  have l : exp ((s-1)*h)*b = s*y := by
    unfold y; rw [mul_left_comm,mul_div_cancel₀ _ p.ne']
  rw [← w,r,l,show y = x from eq.symm,← Real.rpow_add (by unfold x; positivity),
    sub_add_cancel,Real.rpow_one,← add_mul,sub_add_cancel,one_mul]

theorem arbitrary_small {a s ε : ℝ} (p : s ≠ 0) (u : 0 ≤ a) (e : 0 < ε) :
    ∃ h : ℝ, exp (s*h)*a ≤ ε := by
  rcases u.eq_or_lt with z|t
  · exact ⟨0,by rw [← z,mul_zero]; exact e.le⟩
  exact ⟨log (ε/a)/s,by rw [mul_div_cancel₀ _ p,exp_log (div_pos e t),div_mul_cancel₀ _ t.ne']⟩

theorem approach {a b s ε : ℝ} (p : 0 ≤ s) (q : s < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (e : 0 < ε) :
    ∃ h : ℝ, exp (s*h)*a + exp ((s-1)*h)*b ≤ score s a b + ε := by
  rcases p.eq_or_lt with z|p
  · obtain ⟨h,t⟩ := arbitrary_small (sub_ne_zero.mpr q.ne) hb e
    subst s
    exact ⟨h,by simp [score]; simpa using t⟩
  rcases ha.eq_or_lt with z|ha
  · obtain ⟨h,t⟩ := arbitrary_small (sub_ne_zero.mpr q.ne) hb e
    subst a
    exact ⟨h,by simpa [score,p.ne',Real.zero_rpow (sub_pos.mpr q).ne'] using t⟩
  rcases hb.eq_or_lt with z|hb
  · obtain ⟨h,t⟩ := arbitrary_small p.ne' ha.le e
    subst b
    exact ⟨h,by simpa [score,p.ne',Real.zero_rpow p.ne'] using t⟩
  obtain ⟨h,t⟩ := scored p q ha hb
  exact ⟨h,t.le.trans (le_add_of_nonneg_right e.le)⟩

theorem optimize {R : Type} [Fintype R] {a b w : R → ℝ} {s P : ℝ}
    (p : 0 ≤ s) (q : s < 1) (ha : ∀ r, 0 ≤ a r) (hb : ∀ r, 0 ≤ b r)
    (hw : ∀ r, 0 ≤ w r)
    (l : ∀ h : R → ℝ, P ≤ ∑ r, w r * (exp (s*h r)*a r + exp ((s-1)*h r)*b r)) :
    P ≤ ∑ r, w r * score s (a r) (b r) := by
  by_contra! g
  let x := ∑ r, w r * score s (a r) (b r)
  let y := ∑ r, w r
  have t : 0 < y + 1 := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => hw i) one_pos
  let ε := (P-x)/(y+1)
  have e : 0 < ε := div_pos (sub_pos.mpr g) t
  choose h v using fun r => approach p q (ha r) (hb r) e
  have k : P ≤ x+y*ε := by
    refine (l h).trans ?_
    unfold x y
    rw [Finset.sum_mul,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (v i) (hw i)
  have c : ε*(y+1) = P-x := div_mul_cancel₀ _ t.ne'
  linarith only [e,c,k]

end AngleExtension
