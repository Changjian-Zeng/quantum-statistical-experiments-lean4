import QuantumCommon.ChoiceRate
import CatalystCenterPetz.CatalystCenterReduction

/-! Restricted rows and the physical center decomposition for a fixed catalyst. -/
namespace QuantumCommon
open CatalystCenterPetz

/-- Pass to the active rows without choosing a separate channel for each row.
This also holds for empty subsets and zero block lengths. -/
theorem center_subset_iff {h a b : ℕ} (T : Finset (Fin h))
    (X : Experiment h a) (Y : Experiment h b) (n m : ℕ) :
    SubsetExactConvertible T (expTensorPow X n) (expTensorPow Y m) ↔
      plainBlocks (fun i : ↥T => X i) (fun i : ↥T => Y i) n m := by
  have ht := common_relabel_iff (wordIndex a n) (wordIndex b m)
    (fun i : ↥T => expTensorPow X n i) (fun i : ↥T => expTensorPow Y m i)
  simp only [expTensorPow, center_power_zero, zero_power_word] at ht
  refine Iff.trans ?_ ht
  constructor
  · rintro ⟨Φ, hΦ⟩
    refine ⟨{ krausLen := Φ.r, kraus := Φ.K, trace_preserving := Φ.trace_preserving }, ?_⟩
    intro i
    have hi := hΦ i i.property
    simp only [expTensorPow, center_power_zero] at hi
    exact hi
  · rintro ⟨Φ, hΦ⟩
    refine ⟨⟨Φ.krausLen, Φ.kraus, Φ.trace_preserving⟩, ?_⟩
    intro i hi
    simp only [expTensorPow, center_power_zero]
    exact hΦ ⟨i, hi⟩

/-- Positive catalyst dimension supplies the required minimal central decomposition. -/
theorem center_entry {h a b d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (X : Experiment h a) (hx : IsFaithfulExperiment X) (hi : Function.Injective X)
    (Y : Experiment h b) (hy : IsValidExperiment Y)
    (K : Experiment h d) (hk : IsValidExperiment K) :
    ∃ D : MinimalCatalystCentralDecomp K,
      catalyticAsymptoticRate X Y K =
        ⨅ j : Fin D.m, subsetAsymptoticRate (D.activeSet j) X Y := by
  obtain ⟨D⟩ := exists_minimalCatalystCentralDecomp hd K
  exact ⟨D, catalyst_center_rate_decomposition hb X hx hi Y hy K hk D⟩

end QuantumCommon
