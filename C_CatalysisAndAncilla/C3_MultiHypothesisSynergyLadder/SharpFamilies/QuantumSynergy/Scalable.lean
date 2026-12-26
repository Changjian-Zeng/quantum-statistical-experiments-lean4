import QuantumSynergy.SingleTest

namespace QuantumSynergy
open CatalystCenterPetz

variable {h d : ℕ}

/-- Unlike a fixed numerical separation, the small ordinary rate can be
specified before choosing the catalyst or even its dimension. -/
theorem scalable_cap (q : ℕ) (hh : 3 ≤ h) :
    unassistedAsymptoticRate (sourceAt q h) (targetAt q h) ≤
      ENNReal.ofReal (1 / ((q : ℝ) + 3)) := by
  obtain ⟨hs,hl,ip,op⟩ := task_parameters q hh
  apply sSup_le
  rintro _ ⟨r, hr, rfl⟩
  apply ENNReal.ofReal_le_ofReal
  by_contra! lt
  obtain ⟨s, h1, h2⟩ := exists_between lt
  obtain ⟨N, hN⟩ := hr.2 s h2
  obtain ⟨m,hm,act⟩ := hN (N+1) (Nat.le_succ _)
  have hp : (0:ℝ) < ((N+1 : ℕ) : ℝ) := by positivity
  have hq : (0:ℝ) < q + 3 := by positivity
  have hi : ((q:ℝ)+3)*m ≤ ((N+1 : ℕ) : ℝ) := by
    exact_mod_cast task_bound q hh hs hl ip op (Nat.succ_pos _) act
  have hn := mul_lt_mul_of_pos_right ((div_lt_iff₀ hq).mp h1) hp
  have hm' := mul_le_mul_of_nonneg_left hm hq.le
  linarith only [hi,hn,hm']

theorem scalable_test (q : ℕ) (hh : 3 ≤ h) (K : Experiment h d)
    (hk : IsPairwiseNonOrthogonal K) :
    (¬ CommonEquality K ↔ CatalyticConvertibleWith (sourceAt q h) (targetAt q h) K) ∧
    (CatalyticConvertibleWith (sourceAt q h) (targetAt q h) K ↔
      1 ≤ catalyticAsymptoticRate (sourceAt q h) (targetAt q h) K) := by
  obtain ⟨hx,inj,hy⟩ := task_states q hh
  have gain (bad : ¬ CommonEquality K) :=
    missing_gain (by omega : 0 < h) _ hx inj _ hy.isValid (task_proper q hh) K hk
      (fun w => bad ((semantic_iff (by omega) K hk).mpr w))
  have hit := single_rate (by omega : 0 < h) _ hx inj _ hy.isValid K hk
  have lost (ge : 1 ≤ catalyticAsymptoticRate (sourceAt q h) (targetAt q h) K) :
      ¬ CommonEquality K := by
    intro same
    rw [same (by omega) _ hx.isValid (faithful_ranges hx) inj _ hy.isValid] at ge
    have low : ENNReal.ofReal (1 / ((q : ℝ) + 3)) < 1 := by
      rw [← ENNReal.ofReal_one]
      apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
      rw [div_lt_iff₀ (by positivity : (0:ℝ) < q + 3)]
      linarith [Nat.cast_nonneg (α := ℝ) q]
    exact (not_lt_of_ge (ge.trans (scalable_cap q hh))) low
  exact ⟨⟨fun bad => (gain bad).1, fun hc => lost (hit hc)⟩,
    ⟨hit,fun ge => (gain (lost ge)).1⟩⟩

theorem uniform_gap (h : ℕ) (hh : 3 ≤ h) (ε : ℝ) (he : 0 < ε) :
    ∃ (X : Experiment h (h+1)) (Y : Experiment h h),
      IsFaithfulExperiment X ∧ Function.Injective X ∧ IsFaithfulExperiment Y ∧
      unassistedAsymptoticRate X Y < ENNReal.ofReal ε ∧
      ∀ {d : ℕ} (K : Experiment h d), IsPairwiseNonOrthogonal K →
        (¬ CommonEquality K ↔ CatalyticConvertibleWith X Y K) ∧
        (CatalyticConvertibleWith X Y K ↔ 1 ≤ catalyticAsymptoticRate X Y K) := by
  obtain ⟨q, hq⟩ := exists_nat_gt (1 / ε)
  obtain ⟨hx,inj,hy⟩ := task_states q hh
  refine ⟨sourceAt q h,targetAt q h,hx,inj,hy,lt_of_le_of_lt (scalable_cap q hh) ?_,
    fun K hk => scalable_test q hh K hk⟩
  apply (ENNReal.ofReal_lt_ofReal_iff he).mpr
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < q + 3)]
  linarith [(div_lt_iff₀ he).mp hq]

end QuantumSynergy
