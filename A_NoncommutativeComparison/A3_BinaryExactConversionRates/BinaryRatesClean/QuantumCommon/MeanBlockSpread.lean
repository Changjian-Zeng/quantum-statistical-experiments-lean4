import QuantumCommon.MeanBasic

/-! A single interior equality propagates to the entire closed interval
under reflection across every known midpoint. No regularity of the
predicate is required. -/
namespace QuantumCommon
open Filter

theorem mean_iterate_mid {P : ℝ → Prop} {u t : ℝ}
    (hu : u ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hf : ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, P ((u+t)/2) → P t)
    (n : ℕ) : P (u+(1/2:ℝ)^n*(t-u)) → P t := by
  induction n with
  | zero => rw [pow_zero,one_mul,show u+(t-u)=t by ring]; exact id
  | succ n ih =>
    have h₀ : (0:ℝ) ≤ (1/2:ℝ)^n := by positivity
    have h₁ : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hi : u+(1/2:ℝ)^n*(t-u) ∈ Set.Icc (0:ℝ) 1 := by
      constructor
      · nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) hu.1,mul_nonneg h₀ ht.1]
      · nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hu.2),
          mul_nonneg h₀ (sub_nonneg.mpr ht.2)]
    rw [show u+(1/2:ℝ)^(n+1)*(t-u) = (u+(u+(1/2:ℝ)^n*(t-u)))/2 by rw [pow_succ]; ring]
    exact fun h => ih (hf u hu _ hi h)

theorem mean_full_interval {P : ℝ → Prop} {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) (h : P s)
    (hf : ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, P ((u+t)/2) → P t) :
    ∀ t ∈ Set.Icc (0:ℝ) 1, P t := by
  intro t ht
  have he := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)
  obtain ⟨n,hn⟩ := (he.eventually (gt_mem_nhds (lt_min hs.1 (sub_pos.mpr hs.2)))).exists
  let a := (1/2:ℝ)^n
  have ha : a < min s (1-s) := hn
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ha
  have ha₀ : 0 ≤ a := by unfold a; positivity
  have hd : 0 < 1-a := sub_pos.mpr (h₁.trans hs.2)
  let u := (s - a*t)/(1-a)
  have hu : u ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr
        ((mul_le_of_le_one_right ha₀ ht.2).trans h₁.le)) hd.le
    · exact (div_le_one hd).mpr (by linarith only [h₂,mul_nonneg ha₀ ht.1])
  apply mean_iterate_mid hu ht hf n
  have eq : u*(1-a)=s-a*t := div_mul_cancel₀ _ hd.ne'
  change P (u+a*(t-u))
  rwa [show u+a*(t-u) = s by linarith only [eq]]

end QuantumCommon
