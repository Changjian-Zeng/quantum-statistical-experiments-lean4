import QuantumSynergy.Amplification

namespace QuantumSynergy
open CatalystCenterPetz

variable {h d : ℕ}

def SomeStrictGain (K : Experiment h d) : Prop :=
  ∃ (m n : ℕ) (X : Experiment h m) (Y : Experiment h n), 0 < n ∧
    IsValidExperiment X ∧
    (∀ i j, LinearMap.range (X i).mulVecLin = LinearMap.range (X j).mulVecLin) ∧
    Function.Injective X ∧ IsValidExperiment Y ∧
    unassistedAsymptoticRate X Y < catalyticAsymptoticRate X Y K

def ArbitraryFactors (K : Experiment h d) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ q : ℕ,
    0 < unassistedAsymptoticRate (sourceAt q h) (targetAt q h) ∧
    ENNReal.ofReal R * unassistedAsymptoticRate (sourceAt q h) (targetAt q h) < 1 ∧
    1 ≤ catalyticAsymptoticRate (sourceAt q h) (targetAt q h) K

theorem some_to_failure (K : Experiment h d) (hit : SomeStrictGain K) :
    ¬ CommonEquality K := by
  obtain ⟨m,n,X,Y,hn,hx,he,inj,hy,lt⟩ := hit
  intro same
  exact lt.ne (same hn X hx he inj Y hy).symm

theorem factors_to_some (hh : 3 ≤ h) (K : Experiment h d) (big : ArbitraryFactors K) :
    SomeStrictGain K := by
  obtain ⟨q,_,small,big⟩ := big 1 one_pos
  rw [ENNReal.ofReal_one, one_mul] at small
  obtain ⟨hx,inj,hy⟩ := task_states q hh
  exact ⟨h+1,h,_,_,by omega,hx.isValid,faithful_ranges hx,inj,hy.isValid,small.trans_le big⟩

/-- There is no intermediate class with a positive but bounded advantage
over this task domain. The factor varies across tasks, not across copies
of the auxiliary system. -/
theorem gain_dichotomy (hh : 3 ≤ h) (K : Experiment h d)
    (hk : IsPairwiseNonOrthogonal K) :
    (SomeStrictGain K ↔ ArbitraryFactors K) ∧
    (SomeStrictGain K ↔ Simultaneous K) ∧
    (SomeStrictGain K ↔ ¬ MultiHypCatalysis.HasSpanningWord K) ∧
    (CommonEquality K ∨ (Simultaneous K ∧ ArbitraryFactors K)) := by
  have large (miss : ¬ CommonEquality K) : ArbitraryFactors K := by
    intro R hr
    obtain ⟨q,all⟩ := amplification R hr
    obtain ⟨_,_,_,pos,cap,act⟩ := all h hh
    obtain ⟨one,_,rate⟩ := act K hk
    exact ⟨q,pos,cap,rate.mp (one.mp miss)⟩
  have e : SomeStrictGain K ↔ ¬ CommonEquality K :=
    ⟨some_to_failure K, fun bad => factors_to_some hh K (large bad)⟩
  refine ⟨⟨fun hit => large (e.mp hit),factors_to_some hh K⟩,
    e.trans (simultaneous_iff hh K hk).symm,
    e.trans (not_congr (semantic_iff (by omega) K hk)),?_⟩
  by_cases good : CommonEquality K
  · exact Or.inl good
  · exact Or.inr ⟨(simultaneous_iff hh K hk).mpr good,large good⟩

end QuantumSynergy
