import NxAlphaSmall

namespace NoncommutingTargetRates
open Real Finset Filter ChebyshevSelector NonorthogonalBalancing
variable {d h m K l g b s n t B : ℕ} {μ α C ρ r δ τ η : ℝ}

theorem alpha_scale (hp : 0 < ρ) :
    ∃ α : ℝ, 0 < α ∧ α < 1/2 ∧ α < ρ/32 ∧
      1400 * √α * log (2*exp 1 / α) < ρ/8 := by
  have hx := continuous_mul_log.comp continuous_sqrt
  let f := fun x : ℝ => 1400 * (√x * log (2*exp 1) - 2 * (√x * log √x))
  have hf : ContinuousAt f 0 :=
    (continuous_const.mul ((continuous_sqrt.mul continuous_const).sub
      (continuous_const.mul hx))).continuousAt
  obtain ⟨t,ht,h⟩ := Metric.continuousAt_iff.mp hf (ρ/8) (by positivity)
  let a := min (min t (ρ/32)) (1/2)
  have ha : 0 < a := by unfold a; positivity
  have hs := half_lt_self ha
  have hm : a ≤ min t (ρ/32) := min_le_left _ _
  refine ⟨a/2,half_pos ha,hs.trans_le (min_le_right _ _),hs.trans_le
    (hm.trans (min_le_right _ _)),?_⟩
  have hz : a/2 < t := hs.trans_le (hm.trans (min_le_left _ _))
  have hc := h (x := a/2) (by rwa [Real.dist_eq,sub_zero,abs_of_pos (half_pos ha)])
  rw [Real.dist_eq,show f 0 = 0 by simp [f],sub_zero] at hc
  have hv := (le_abs_self _).trans_lt hc
  unfold f at hv
  rw [log_sqrt (half_pos ha).le] at hv
  rw [log_div (by positivity) (half_pos ha).ne']
  linarith only [hv]

theorem alpha_cap (ha : 0 < α) (ha' : 1400 * √α * log (2*exp 1 / α) ≤ ρ/8)
    (hK : 0 < K) (hm : K ≤ m) (hl : α*m/2 ≤ (K:ℝ)) (hk : (K:ℝ) ≤ α*m) :
    1400 * √((m:ℝ)*K) * ScaleLog m K ≤ ρ*m/8 := by
  have hs : √((m:ℝ)*K) ≤ √α * m := by
    calc
      _ ≤ √(α*((m:ℝ)*m)) := sqrt_le_sqrt (by
        linarith only [mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α:=ℝ) m)])
      _ = _ := by rw [sqrt_mul ha.le,sqrt_mul_self (Nat.cast_nonneg _)]
  have hv : ScaleLog m K ≤ log (2*exp 1 / α) := by
    have hmp := hK.trans_le hm
    apply log_le_log (by positivity)
    rw [div_le_div_iff₀ (by positivity) ha]
    linarith only [mul_le_mul_of_nonneg_left hl (exp_pos 1).le]
  have hn := zero_le_one.trans (scale_log hK hm)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 1400))
    hv hn (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg (α:=ℝ) m)]

end NoncommutingTargetRates
