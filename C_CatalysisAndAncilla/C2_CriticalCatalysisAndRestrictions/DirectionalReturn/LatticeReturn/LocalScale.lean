import LatticeReturn.LocalDecay

noncomputable section
namespace LatticeReturn.Step
open Real Filter Set Topology MeasureTheory
variable (E : Step)

def scaledKernel (t : ℝ) (n : ℕ) (a : ℤ) :=
  (Ioc (-π*√(n:ℝ)) (π*√(n:ℝ))).indicator
    (fun y => E.kernel t n a (y/√(n:ℝ)))

theorem scaled_measurable (t : ℝ) (n : ℕ) (a : ℤ) :
    AEStronglyMeasurable (E.scaledKernel t n a) volume :=
  ((E.kernel_cont t n a).comp (continuous_id.div_const _)).aestronglyMeasurable.indicator
    measurableSet_Ioc

theorem scaled_integral (t : ℝ) {n : ℕ} (hn : 0 < n) (a : ℤ) :
    (∫ y, E.scaledKernel t n a y) = ((2*π*(√(n:ℝ) * E.mass t n a):ℝ):ℂ) := by
  have h : 0 < √(n:ℝ) := by positivity
  have hle : -π*√(n:ℝ) ≤ π*√(n:ℝ) :=
    mul_le_mul_of_nonneg_right (neg_le_self pi_pos.le) h.le
  rw [scaledKernel,integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le hle,intervalIntegral.integral_comp_div _ h.ne',
    mul_div_cancel_right₀ _ h.ne',mul_div_cancel_right₀ _ h.ne',
    E.kernel_integral,Complex.real_smul]
  push_cast
  ring

theorem scaled_bound (t : ℝ) {n : ℕ} (hn : 0 < n) (a : ℤ) (y : ℝ)
    {c : ℝ} (hc : c ≤ E.damping t) :
    ‖E.scaledKernel t n a y‖ ≤ exp (-c*y^2) := by
  by_cases hy : y ∈ Ioc (-π*√(n:ℝ)) (π*√(n:ℝ))
  · rw [scaledKernel,indicator_of_mem hy]
    have h : 0 < √(n:ℝ) := by positivity
    have hb : |y/√(n:ℝ)| ≤ π :=
      abs_le.mpr ⟨(le_div_iff₀ h).mpr hy.1.le,(div_le_iff₀ h).mpr hy.2⟩
    exact (E.kernel_decay t hn a y hb).trans
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc) (sq_nonneg _)))
  rw [scaledKernel,indicator_of_notMem hy,norm_zero]
  exact (exp_pos _).le

theorem local_compact_bound {K : Set ℝ} (hk : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ K, ∀ (n : ℕ) (a : ℤ), √(n:ℝ) * E.mass t n a ≤ C := by
  rcases K.eq_empty_or_nonempty with h|h
  · subst K
    exact ⟨1,zero_lt_one,by simp⟩
  obtain ⟨u,_,hu⟩ := hk.exists_isMinOn h E.damping_cont.continuousOn
  have hp := E.damping_pos u
  have hc : 0 < √(π/E.damping u) / (2*π) := by positivity
  refine ⟨_,hc,fun t ht n a => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simpa using hc.le
  have he := norm_integral_le_of_norm_le (f := E.scaledKernel t n a)
    (integrable_exp_neg_mul_sq hp) (ae_of_all _ fun y => E.scaled_bound t hn a y (hu ht))
  rw [E.scaled_integral t hn,Complex.norm_real,Real.norm_eq_abs,integral_gaussian] at he
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact (le_abs_self _).trans he

theorem local_bound : E.LocalBound := by
  intro N t s _ ht
  obtain ⟨C,hC,h⟩ := E.local_compact_bound (K := Icc (s-1) (s+1)) isCompact_Icc
  refine ⟨C,hC,?_⟩
  filter_upwards [ht.eventually (Icc_mem_nhds (by linarith : s-1 < s)
    (by linarith : s < s+1))] with n hn
  exact h _ hn (N n)

end LatticeReturn.Step
