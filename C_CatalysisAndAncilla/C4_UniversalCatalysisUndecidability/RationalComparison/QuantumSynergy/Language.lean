import QuantumSynergy.FrameData

namespace QuantumSynergy
open MultiHypCatalysis

variable {a b c d : ℕ} {K : Experiment 6 a} {L : Experiment 6 b}
    {J : Experiment 6 c} {T : Experiment 6 d}

theorem same_tensor (e : SameWords K L) (f : SameWords J T) :
    SameWords (expTensor K J) (expTensor L T) := by
  intro w
  rw [matWordProd_expTensor, matWordProd_expTensor, matTensor_ne_zero_iff, matTensor_ne_zero_iff]
  exact and_congr (e w) (f w)

theorem same_sum (e : SameWords K L) (f : SameWords J T) (ha : 0 < a) (hb : 0 < b) :
    SameWords (expDirectSum K J) (expDirectSum L T) := by
  intro w
  by_cases hw : w = []
  · subst w
    rw [matWordProd_nil, matWordProd_nil]
    exact ⟨fun _ => one_matrix_ne_zero (by omega), fun _ => one_matrix_ne_zero (by omega)⟩
  rw [matWordProd_expDirectSum_ne_zero_iff K J hw, matWordProd_expDirectSum_ne_zero_iff L T hw]
  exact or_congr (e w) (f w)

theorem same_span (e : SameWords K L) : HasSpanningWord K ↔ HasSpanningWord L :=
  exists_congr fun w => and_congr_right fun _ => e w

theorem same_subset (e : SameWords K L) (S : Finset (Fin 6)) :
    HasSubsetSpanningWord K S ↔ HasSubsetSpanningWord L S :=
  exists_congr fun w => and_congr_right fun _ => and_congr_right fun _ => e w

end QuantumSynergy
