import QuantumSynergy.Positive
import QuantumSynergy.Simultaneous

namespace QuantumSynergy
open CatalystCenterPetz

/-- A single numerical task works across all eligible catalysts at a given
factor. For each successful catalyst even the channel need not change
when the factor changes. The ordinary rate is always strictly positive. -/
theorem amplification (R : ℝ) (hr : 0 < R) :
    ∃ q : ℕ, ∀ h : ℕ, 3 ≤ h →
      IsFaithfulExperiment (sourceAt q h) ∧ Function.Injective (sourceAt q h) ∧
      IsFaithfulExperiment (targetAt q h) ∧
      0 < unassistedAsymptoticRate (sourceAt q h) (targetAt q h) ∧
      ENNReal.ofReal R * unassistedAsymptoticRate (sourceAt q h) (targetAt q h) < 1 ∧
      ∀ {d : ℕ} (K : Experiment h d), IsPairwiseNonOrthogonal K →
        (¬ CommonEquality K ↔ Simultaneous K) ∧
        (Simultaneous K ↔ CatalyticConvertibleWith (sourceAt q h) (targetAt q h) K) ∧
        (Simultaneous K ↔ 1 ≤ catalyticAsymptoticRate (sourceAt q h) (targetAt q h) K) := by
  obtain ⟨q, hq⟩ := exists_nat_gt R
  refine ⟨q,fun h hh => ?_⟩
  obtain ⟨hx,inj,hy⟩ := task_states q hh
  refine ⟨hx,inj,hy,positive_ordinary q hh,?_,?_⟩
  · apply lt_of_le_of_lt (mul_le_mul_right (scalable_cap q hh) (ENNReal.ofReal R))
    rw [← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_one]
    apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ (by positivity : (0:ℝ) < q + 3)]
    linarith
  · intro d K hk
    have e := simultaneous_iff hh K hk
    obtain ⟨s,t⟩ := scalable_test q hh K hk
    exact ⟨e.symm, e.trans s, (e.trans s).trans t⟩

end QuantumSynergy
