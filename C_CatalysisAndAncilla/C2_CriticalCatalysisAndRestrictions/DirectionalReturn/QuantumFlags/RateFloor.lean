import QuantumFlags.WideGain
import QuantumFlags.CycleSeparation
import QuantumFlags.FlatExclusion

namespace QuantumFlags
open ZeroInterDuality

theorem long_block (n m : ℕ) (h : m ≤ 52 * (n / 50)) :
    ExactConvertible (expTensorPow flatSource n) (expTensorPow flatTarget m) :=
  flat_exact sourceIndex (Equiv.refl _) sourceLeft sourceRight (target P) (target Q) n m
    (longer_yield source_traces.1 source_traces.2 target_states.2.1 target_states.2.2.2
      wide_gain n m h)

theorem long_gain :
    ExactConvertible (expTensorPow flatSource 50) (expTensorPow flatTarget 52) :=
  long_block 50 52 (by decide)

/-- Strict lower rates, with every sufficiently large length allowed. -/
theorem floor_achievable (r : ℝ) (hr : 0 ≤ r) (hi : r < 26/25) :
    AchievableExactRate flatSource flatTarget r := by
  obtain ⟨N,hN⟩ := exists_nat_gt (52 / (26/25 - r))
  refine ⟨hr, N, fun n hn => long_block _ _ ?_⟩
  have h := (div_lt_iff₀ (sub_pos.mpr hi)).mp
    (hN.trans_le (Nat.cast_le.mpr hn))
  have hdiv : (n : ℝ) ≤ 50 * (↑(n / 50) : ℝ) + 49 := by
    exact_mod_cast (show n ≤ 50 * (n / 50) + 49 by omega)
  have hcut : r * n ≤ (↑(52 * (n / 50)) : ℝ) := by
    push_cast
    linarith
  exact (Nat.cast_le (α := ℝ)).mp
    ((Nat.floor_le (mul_nonneg hr (Nat.cast_nonneg n))).trans hcut)

theorem flat_distinct : flatTarget 0 ≠ flatTarget 1 := by
  intro h
  have e : target P = target Q := h
  exact target_noncommuting (by rw [e])

private theorem attainable_bounded :
    BddAbove {r : ℝ | AchievableExactRate flatSource flatTarget r} := by
  refine ⟨optimalSpectralRate flatSource flatTarget + 1, fun r hr => ?_⟩
  obtain ⟨_, N, hh⟩ := achievableExactRate_imp_catalytic hr
  let n := N + 1
  obtain ⟨d,C,hC,h⟩ := hh n (by unfold n; omega)
  have hn : 1 ≤ n := Nat.succ_pos _
  have le := catalytic_block_rate_le_optimalSpectralRate
    flat_source_valid flat_target_valid flat_distinct hC hn h
  have ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) := zero_lt_one.trans_le ge
  apply le_of_mul_le_mul_right _ hpos
  linarith [(div_le_iff₀ hpos).mp le, Nat.lt_floor_add_one (r * n)]

/-- Supremum bound only. No attainment at this endpoint is used. -/
theorem strict_rate_gain : 26 / 25 ≤ asymptoticExactRate flatSource flatTarget := by
  have hp : 0 ≤ asymptoticExactRate flatSource flatTarget :=
    le_csSup attainable_bounded (show AchievableExactRate flatSource flatTarget 0 from
      floor_achievable 0 le_rfl (by norm_num))
  by_contra! h
  obtain ⟨r,hlo,hhi⟩ := exists_between h
  exact hlo.not_ge (le_csSup attainable_bounded (floor_achievable r (hp.trans hlo.le) hhi))

theorem cyclic_not_pure :
    ¬ HasPureDecomposition (cyclicShiftCatalyst flatSource flatTarget 28) :=
  fun hf => flat_no_pure_catalyst _ hf cycle_separation.2.2.1

end QuantumFlags
