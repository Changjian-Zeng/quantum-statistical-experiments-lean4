import AcoTScan
import AcoTPaths

namespace ArithmeticCriticalObstruction
open Set Filter Topology

def WithinSteps (f : ℕ → ℚ) (t : ℝ) : Prop :=
  ∀ m : ℕ, |t - (f m:ℝ)| ≤ (1/2:ℝ)^m

theorem within_limit {f : ℕ → ℚ} {t : ℝ} (h : WithinSteps f t) :
    Tendsto (fun m => (f m:ℝ)) atTop (𝓝 t) := by
  have he := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)<1)
  apply Metric.tendsto_nhds.mpr
  intro r hr
  filter_upwards [he.eventually (gt_mem_nhds hr)] with m hm
  rw [dist_comm,Real.dist_eq]
  exact (h m).trans_lt hm

theorem precision_reduction (run : ℕ → Bool) :
    ∃ t ∈ Icc (1/3:ℝ) (2/3), WithinSteps (precisionData run) t ∧
      Tendsto (fun m => (precisionData run m:ℝ)) atTop (𝓝 t) ∧
      ((∃ r : ℚ, (r:ℝ) = t) ↔ ∀ k, run k = false) ∧
      (Irrational t ↔ ∃ k, run k = true) := by
  by_cases he : ∃ k, run k = true
  · let s := Nat.find he
    have h : FirstHit run s := by
      refine ⟨Nat.find_spec he,?_⟩
      intro k hk
      exact Bool.eq_false_iff.mpr (Nat.find_min he hk)
    have hn : ¬ (∀ k, run k = false) := fun hh => by
      have ht := h.1
      rw [hh] at ht
      contradiction
    have hi := signal_irrat s
    have hh : WithinSteps (precisionData run) (signalReal s) := precision_first h
    exact ⟨_,signal_mem s,hh,within_limit hh,iff_of_false hi hn,iff_of_true hi he⟩
  have h : ∀ k, run k = false := fun k =>
    Bool.eq_false_iff.mpr (fun hk => he ⟨k,hk⟩)
  have hh : WithinSteps (precisionData run) (1/2) := by
    intro m
    rw [precision_still h]
    push_cast
    rw [sub_self,abs_zero]
    positivity
  have ht : ∃ r : ℚ, (r:ℝ) = 1/2 := ⟨1/2,by norm_num⟩
  exact ⟨1/2,by norm_num,hh,within_limit hh,iff_of_true ht h,
    iff_of_false (fun h' => h' ht) he⟩

theorem precision_curve (run : ℕ → Bool) :
    ∃ t ∈ Icc (1/3:ℝ) (2/3), WithinSteps (precisionData run) t ∧
      (curveZ t ∈ CurveYes ↔ ∀ k, run k = false) ∧
      (curveZ t ∈ CurveNo ↔ ∃ k, run k = true) := by
  obtain ⟨t,ht,h,_,ha,hb⟩ := precision_reduction run
  exact ⟨t,ht,h,(curve_positive_iff ht).trans ha,(curve_negative_iff ht).trans hb⟩

theorem no_finite_precision_rule (dec : (ℕ → ℚ) → Prop)
    (h : ∀ run : ℕ → Bool, dec (precisionData run) ↔ ∀ k, run k = false)
    (hf : ∀ run : ℕ → Bool, ∃ m : ℕ, ∀ run' : ℕ → Bool,
      (∀ k ≤ m, precisionData run k = precisionData run' k) →
      (dec (precisionData run) ↔ dec (precisionData run'))) : False := by
  let f := fun _ : ℕ => false
  obtain ⟨m,hm⟩ := hf f
  let g := fun k : ℕ => decide (k = m)
  have h' : ∀ k ≤ m, precisionData f k = precisionData g k := by
    intro k hk
    apply precision_prefix
    intro i hi
    simp [f,g,show i ≠ m by omega]
  have he := (h g).mp ((hm g h').mp ((h f).mpr fun _ => rfl)) m
  simp [g] at he

end ArithmeticCriticalObstruction

