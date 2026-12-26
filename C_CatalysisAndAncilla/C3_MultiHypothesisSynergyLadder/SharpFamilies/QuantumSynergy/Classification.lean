import QuantumSynergy.Witness
import QuantumSynergy.Extremal

namespace QuantumSynergy
open MultiHypCatalysis
variable {h r : ℕ} {d : Fin r → ℕ}

/-- The no-gain subfamilies, defined solely in terms of testing channels. -/
def PhysicallyRealized (h : ℕ) (U : Family r) : Prop :=
  ∃ (d : Fin r → ℕ) (K : (a : Fin r) → Experiment h (d a)),
    (∀ a, IsPairwiseNonOrthogonal (K a)) ∧
    (∀ D, CommonEquality (subsetTensorExp K D) ↔ D ∈ U)

theorem semantic_subsets (hh : 2 ≤ h) (K : (a : Fin r) → Experiment h (d a))
    (hn : ∀ a, IsPairwiseNonOrthogonal (K a)) (D : Finset (Fin r)) :
    CommonEquality (subsetTensorExp K D) ↔ HasCommonSpanningWord K D :=
  (semantic_iff hh _ (tensor_valid K hn D)).trans
    (hasSpanningWord_subsetTensorExp_iff K D)

theorem physical_iff (hh : 2 ≤ h) (U : Family r) : PhysicallyRealized h U ↔ Realized h U := by
  constructor
  · rintro ⟨d,K,hn,mem⟩
    exact ⟨d,K,hn,fun D => (semantic_subsets hh K hn D).symm.trans (mem D)⟩
  · rintro ⟨d,K,hn,mem⟩
    exact ⟨d,K,hn,fun D => (semantic_subsets hh K hn D).trans (mem D)⟩

theorem physical_classification (U : Family r) :
    (PhysicallyRealized 2 U ↔ U = Finset.univ) ∧
    (PhysicallyRealized 3 U ↔ LowerFamily U ∧ (facets U).card ≤ 3) ∧
    (PhysicallyRealized 4 U ↔ LowerFamily U ∧ (facets U).card ≤ 24) ∧
    (∀ k, 5 ≤ k → (PhysicallyRealized k U ↔ LowerFamily U)) :=
  ⟨(physical_iff (by decide) U).trans (two_family U),
   (physical_iff (by decide) U).trans (three_family U),
   (physical_iff (by decide) U).trans (four_family U),
   fun _ hk => (physical_iff (by omega) U).trans (many_family hk U)⟩

/-- Every proper subfamily has universal rate equality; the full family passes
the same explicit test, including the one-copy conversion and the rate gap. -/
def MinimalGain (K : (a : Fin r) → Experiment h (d a)) : Prop :=
  (∀ D : Finset (Fin r), D ≠ Finset.univ → CommonEquality (subsetTensorExp K D)) ∧
    Detected (subsetTensorExp K Finset.univ)

theorem gain_iff_minimal (hh : 3 ≤ h) (K : (a : Fin r) → Experiment h (d a))
    (hn : ∀ a, IsPairwiseNonOrthogonal (K a)) :
    MinimalGain K ↔ IsMinimalAllWaySynergy K := by
  have e := semantic_subsets (by omega : 2 ≤ h) K hn
  have f := one_test hh _ (tensor_valid K hn Finset.univ)
  exact and_congr (forall_congr' fun D => imp_congr_right fun _ => e D)
    (f.symm.trans (not_congr (e Finset.univ)))

def ExtremeGain (h m dim : ℕ) : Prop :=
  ∃ (d : Fin m → ℕ) (K : (a : Fin m) → Experiment h (d a)),
    (∀ a, IsPairwiseNonOrthogonal (K a)) ∧ MinimalGain K ∧ (∀ a, d a = dim)

theorem extreme_of_sharp {m dim : ℕ} (hh : 3 ≤ h) (sharp : SharpAt h m dim) :
    ExtremeGain h m dim := by
  obtain ⟨d,K,hn,hmin,_,size⟩ := sharp
  exact ⟨d,K,hn,(gain_iff_minimal hh K hn).mpr hmin,size⟩

theorem physical_extremes :
    ExtremeGain 3 3 9 ∧ ExtremeGain 4 24 119 ∧
    (∀ h r : ℕ, 5 ≤ h → 1 ≤ r →
      ∃ (d : Fin r → ℕ) (K : (a : Fin r) → Experiment h (d a)),
        (∀ a, IsPairwiseNonOrthogonal (K a)) ∧ MinimalGain K) := by
  refine ⟨extreme_of_sharp (by decide) three_sharp,
    extreme_of_sharp (by decide) four_sharp, ?_⟩
  intro h r hh hr
  obtain ⟨d,K,hn,hmin,_⟩ := h_ge_five_unbounded_minimal_synergy hh hr
  exact ⟨d,K,hn,(gain_iff_minimal (by omega) K hn).mpr hmin⟩

theorem minimal_caps :
    (∀ {d : Fin r → ℕ} (K : (a : Fin r) → Experiment 3 (d a)),
      (∀ a, IsPairwiseNonOrthogonal (K a)) → MinimalGain K → r ≤ 3) ∧
    (∀ {d : Fin r → ℕ} (K : (a : Fin r) → Experiment 4 (d a)),
      (∀ a, IsPairwiseNonOrthogonal (K a)) → MinimalGain K → r ≤ 24) := by
  constructor
  · intro d K hn active
    exact (le_card_maximalSpanningSubsets_of_minimalSynergy
      ((gain_iff_minimal (by decide) K hn).mp active)).trans
      (h3_maximal_spanning_subsets_card_le_three K (fun i => (hn i).2.1)).1
  · intro d K hn active
    exact (le_card_maximalSpanningSubsets_of_minimalSynergy
      ((gain_iff_minimal (by decide) K hn).mp active)).trans
      (h4_maximal_spanning_subsets_card_le_twentyfour K (fun i => (hn i).2.1)).1

end QuantumSynergy
