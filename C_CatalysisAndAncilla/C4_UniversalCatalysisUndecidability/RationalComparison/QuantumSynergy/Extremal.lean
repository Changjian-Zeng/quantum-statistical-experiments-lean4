import QuantumSynergy.Sharp
import QuantumSynergy.Dimensions

namespace QuantumSynergy
open MultiHypCatalysis

/-- Both the number of maximal subsets and the size of a minimal
obstruction are attained by the same finite family. -/
def SharpAt (h m dim : ℕ) : Prop :=
  ∃ (d : Fin m → ℕ) (K : (a : Fin m) → Experiment h (d a)),
    (∀ a, IsPairwiseNonOrthogonal (K a)) ∧ IsMinimalAllWaySynergy K ∧
    (maximalSpanningSubsets K).card = m ∧ (∀ a, d a = dim)

theorem three_sharp : SharpAt 3 3 9 := by
  obtain ⟨d,K,valid,minimal,dim⟩ := realize_boundary_dimension (by decide : 3 ≤ 3)
    (by decide : 0 < 3) (fun i => pathColorExp (threeColor i))
    (fun i => isValidExperiment_pathColorExp _ (three_onto i))
    (fun i => path_witness _ (three_onto i) (by decide))
    (paths_apart (by decide) threeColor three_onto three_cert)
  exact ⟨d,K,valid,minimal,le_antisymm
    (h3_maximal_spanning_subsets_card_le_three K (fun a => (valid a).2.1)).1
    (le_card_maximalSpanningSubsets_of_minimalSynergy minimal),dim⟩

theorem four_sharp : SharpAt 4 24 119 := by
  obtain ⟨d,K,valid,minimal,dim⟩ := realize_boundary_dimension (by decide : 3 ≤ 4)
    (by decide : 0 < 24) (fun i => pathColorExp (fourColor i))
    (fun i => isValidExperiment_pathColorExp _ (four_onto i))
    (fun i => path_witness _ (four_onto i) (by decide))
    (paths_apart (by decide) fourColor four_onto four_cert)
  exact ⟨d,K,valid,minimal,le_antisymm
    (h4_maximal_spanning_subsets_card_le_twentyfour K (fun a => (valid a).2.1)).1
    (le_card_maximalSpanningSubsets_of_minimalSynergy minimal),dim⟩

end QuantumSynergy
