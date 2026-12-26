import QuantumSynergy.FullWalk
import QuantumSynergy.WalkFull
import QuantumSynergy.TensorValidity

namespace QuantumSynergy
open CatalystCenterPetz
open scoped ENNReal

variable {h d u v : ℕ}

/-- Quantification over all finite faithful sources with distinct rows.
Only the target dimension is required to be positive. -/
def UniversalEquality (K : Experiment h d) : Prop :=
  ∀ {m n : ℕ}, 0 < n → ∀ X : Experiment h m, IsFaithfulExperiment X →
    Function.Injective X → ∀ Y : Experiment h n, IsValidExperiment Y →
      catalyticAsymptoticRate X Y K = unassistedAsymptoticRate X Y

theorem walk_iff_active (K : Experiment h d) (hk : IsValidExperiment K)
    (D : MinimalCatalystCentralDecomp K) :
    MultiHypCatalysis.HasSpanningWord K ↔ ∃ t, D.activeSet t = Finset.univ :=
  ⟨walk_to_full K hk D, fun ⟨t,ht⟩ => full_to_walk K hk D t ht⟩

theorem walk_universal (K : Experiment h d) (hk : IsPairwiseNonOrthogonal K)
    (hw : MultiHypCatalysis.HasSpanningWord K) : UniversalEquality K := by
  obtain ⟨D⟩ := exists_minimalCatalystCentralDecomp hk.1 K
  intro m n hn X hx inj Y hy
  exact walk_no_gain hn X hx inj Y hy K hk.2.1 D hw

theorem subset_one (S : Finset (Fin h)) (X : Experiment h u) (Y : Experiment h v)
    (hs : SubsetExactConvertible S X Y) : 1 ≤ subsetAsymptoticRate S X Y := by
  obtain ⟨Φ, act⟩ := hs
  rw [← ENNReal.ofReal_one]
  apply ofReal_le_asymptoticRateOf
  refine ⟨zero_le_one, fun r hr => ⟨0, fun n _ => ⟨n, ?_, Φ.tensorPow n, ?_⟩⟩⟩
  · simpa using mul_le_mul_of_nonneg_right hr.le (Nat.cast_nonneg (α := ℝ) n)
  · intro i hi
    unfold expTensorPow
    rw [CPTPMap.tensorPow_apply, act i hi]

/-- Any task solvable on all proper subsets works for every catalyst
without a spanning word. There is no dependence of the task on the catalyst. -/
theorem missing_gain (hv : 0 < v) (X : Experiment h u) (hx : IsFaithfulExperiment X)
    (inj : Function.Injective X) (Y : Experiment h v) (hy : IsValidExperiment Y)
    (proper : ∀ S : Finset (Fin h), S ≠ Finset.univ → SubsetExactConvertible S X Y)
    (K : Experiment h d) (hk : IsPairwiseNonOrthogonal K)
    (hw : ¬ MultiHypCatalysis.HasSpanningWord K) :
    CatalyticConvertibleWith X Y K ∧ 1 ≤ catalyticAsymptoticRate X Y K := by
  obtain ⟨D⟩ := exists_minimalCatalystCentralDecomp hk.1 K
  have each (t) := proper (D.activeSet t) (fun he => hw (full_to_walk K hk.2.1 D t he))
  refine ⟨catalyticConvertibleWith_of_activeSet_convertible hv hk.2.1 D.toCentralDecomp
    (fun t _ => each t), ?_⟩
  rw [catalyst_center_rate_decomposition hv X hx inj Y hy K hk.2.1 D]
  exact le_iInf fun t => subset_one _ X Y (each t)

theorem rate_cap (X : Experiment h u) (Y : Experiment h v)
    (bound : ∀ {n m : ℕ}, 0 < n →
      ExactConvertible (expTensorPow X n) (expTensorPow Y m) → 3*m ≤ n) :
    unassistedAsymptoticRate X Y ≤ ENNReal.ofReal (1/3) := by
  apply sSup_le
  rintro _ ⟨r, hr, rfl⟩
  apply ENNReal.ofReal_le_ofReal
  by_contra! lt
  obtain ⟨s,h1,h2⟩ := exists_between lt
  obtain ⟨N, hN⟩ := hr.2 s h2
  obtain ⟨m,hm,act⟩ := hN (N+1) (Nat.le_succ _)
  have hi : (3:ℝ)*m ≤ ((N+1 : ℕ) : ℝ) := by exact_mod_cast bound (Nat.succ_pos _) act
  have hpos : (0:ℝ) < ((N+1 : ℕ) : ℝ) := by positivity
  linarith [mul_lt_mul_of_pos_right h1 hpos]

end QuantumSynergy
