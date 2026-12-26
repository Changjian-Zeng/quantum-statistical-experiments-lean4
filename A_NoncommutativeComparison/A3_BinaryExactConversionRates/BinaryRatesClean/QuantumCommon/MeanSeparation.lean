import QuantumCommon.MeanCollapse
import QuantumCommon.OrderRates

/-! One fixed classical input and a family of faithful qubit outputs.
Even a single channel transporting every point of the operator path
and preserving both secondary weights does not ensure a positive
uniform lower bound on the reverse rate. -/
namespace QuantumCommon
open QCert Matrix Real BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1500000
variable {u v : ℝ}

theorem mean_rate_separation {ε : ℝ} (hε : 0 < ε) :
    ∃ A B : Sq (Fin 2),
      let X := binaryRows criticalA criticalB
      let Y := binaryRows A B
      IsFaithfulState criticalA ∧ IsFaithfulState criticalB ∧
      IsFaithfulState A ∧ IsFaithfulState B ∧ A * B ≠ B * A ∧
      (∃ T : CPTPMap (Fin 2) (Fin 2), T.apply criticalA = A ∧ T.apply criticalB = B ∧
        ∀ s : ℝ, ∃ M : Sq (Fin 2), HasMean criticalA criticalB s M ∧
          HasMean A B s (T.apply M)) ∧
      (∀ s ∈ Set.Icc (0:ℝ) 1, commonProfile criticalA criticalB s = commonProfile A B s) ∧
      shortBeta criticalA criticalB = shortBeta A B ∧
      shortBeta criticalB criticalA = shortBeta B A ∧
      (∀ n, plainBlocks X Y n n) ∧
      IsGreatest (eventualRates (plainBlocks X Y)) 1 ∧
      IsGreatest (eventualRates (overlapBlocks X Y)) 1 ∧
      ¬ PositiveExact Y X ∧
      (∃ r ∈ eventualRates (plainBlocks Y X), 0 < r) ∧
      (∀ r ∈ blockSlopes (overlapBlocks Y X), r < ε) ∧
      (∀ r ∈ eventualRates (overlapBlocks Y X), r < ε) := by
  obtain ⟨u,v,hv,hu,e,small⟩ := mean_reverse_small (half_pos hε)
  obtain ⟨hx,hy,ha,hb,_,hn,_,ht,hp,hr,_⟩ := mean_path_loss hv hu e
  obtain ⟨h₀,h₁⟩ := mean_frame_beta hv hu e
  obtain ⟨hw,hm⟩ := mean_forward_bound hv hu e
  obtain ⟨r,hpos,hf⟩ := mean_reverse_positive hv hu e
  have hone : EventuallyFloor (plainBlocks (binaryRows criticalA criticalB)
      (binaryRows (meanOutput u v (4/5)) (meanOutput u v (1/5)))) 1 := by
    refine ⟨0, fun n _ => ?_⟩
    simpa using hw n
  refine ⟨_,_,hx,hy,ha,hb,hn,ht,hp,h₀,h₁,hw,?_,?_,hr,⟨r,⟨hpos.le,hf⟩,hpos⟩,?_,?_⟩
  · exact ⟨⟨zero_le_one,hone⟩,fun _ h => eventual_le_block_bound hm
      (overlap_floor_of_plain h.2)⟩
  · exact ⟨⟨zero_le_one,overlap_floor_of_plain hone⟩,fun _ h => eventual_le_block_bound hm h.2⟩
  · exact fun _ h => (small h).trans_lt (half_lt_self hε)
  · exact fun _ h => (eventual_le_block_bound small h.2).trans_lt (half_lt_self hε)

end QuantumCommon
