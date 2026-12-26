import QuantumSpectral.StrongSparse
import QuantumSpectral.StrongEquatorGrid

namespace QuantumSpectral
open Set Filter Topology
variable {F : ℕ → Set (Space 2)} {r : ℝ}

/-- A necessary sample density for matching the full exponent at one fixed threshold. -/
theorem equator_density (hs : ∀ n, F n ⊆ equator) (hf : ∀ n, (F n).Finite)
    (h : Tendsto (fun n : ℕ => -Real.log (bestSuccess {phaseState 0} (F n) n r) / n)
      atTop (𝓝 (strongRate {phaseState 0} equator r)))
    {t : ℝ} (ht : t < min 1 ((r-Real.log 2)/Real.log 2)) :
    ∀ᶠ n : ℕ in atTop, t < ((F n).ncard:ℝ) / n := by
  have lg : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₁ := (lt_min_iff.mp ht).1
  have h₂ := (lt_div_iff₀ lg).mp (lt_min_iff.mp ht).2
  rw [equator_rate] at h
  filter_upwards [eventually_gt_atTop (0:ℕ),
    h.eventually (lt_mem_nhds (h₂.trans_le (le_max_right _ _)))] with n hn hb
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  apply (lt_div_iff₀ np).mpr
  by_cases le : (F n).ncard ≤ n
  · have hp := (equator_sparse (hs n) (hf n) le r).le_best phase_center_family
    have b := Real.log_le_log (Real.exp_pos _) hp
    rw [Real.log_exp] at b
    have g := (lt_div_iff₀ np).mp hb
    exact lt_of_mul_lt_mul_right (by linarith only [b,g] :
      (t*(n:ℝ))*Real.log 2 < ((F n).ncard:ℝ)*Real.log 2) lg.le
  · have q : (n:ℝ) < (F n).ncard := by exact_mod_cast lt_of_not_ge le
    exact (mul_lt_of_lt_one_left np h₁).trans q

theorem equator_density_one (hs : ∀ n, F n ⊆ equator) (hf : ∀ n, (F n).Finite)
    (hc : ∀ n, (F n).ncard ≤ n+1) (hr : 2*Real.log 2 ≤ r)
    (h : Tendsto (fun n : ℕ => -Real.log (bestSuccess {phaseState 0} (F n) n r) / n)
      atTop (𝓝 (strongRate {phaseState 0} equator r))) :
    Tendsto (fun n : ℕ => ((F n).ncard:ℝ)/n) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro t ht
    exact equator_density hs hf h (lt_min ht (ht.trans_le
      ((le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr (by linarith))))
  · intro t ht
    have lim := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [eventually_gt_atTop (0:ℕ),
      lim.eventually (gt_mem_nhds (sub_pos.mpr ht))] with n hn he
    have np : 0 < (n:ℝ) := by exact_mod_cast hn
    apply lt_of_le_of_lt (div_le_div_of_nonneg_right
      (show ((F n).ncard:ℝ) ≤ (n:ℝ)+1 by exact_mod_cast hc n) np.le)
    rw [add_div,div_self np.ne']
    change 1/(n:ℝ) < t-1 at he
    linarith

theorem equator_density_attained :
    ∃ F : ℕ → Set (Space 2),
      (∀ n, F n ⊆ equator ∧ (F n).Finite ∧ (F n).Nonempty ∧ (F n).ncard = n+1) ∧
      ∀ r : ℝ, Tendsto (fun n : ℕ => -Real.log (bestSuccess {phaseState 0} (F n) n r) / n)
        atTop (𝓝 (strongRate {phaseState 0} equator r)) := by
  choose F sub fin ne count eq using equator_exact_grid
  refine ⟨F,fun n => ⟨sub n,fin n,ne n,count n⟩,fun r => ?_⟩
  exact (rate_tendsto phase_center_family equator_family r).congr
    (fun n => by rw [eq n n le_rfl r])

end QuantumSpectral
