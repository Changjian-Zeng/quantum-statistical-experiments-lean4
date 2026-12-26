import GridEquiv

noncomputable section
namespace JointGrid
set_option maxHeartbeats 1800000

variable {L : Type} {w : L → ℝ}

theorem reading_exists [Finite L] (hw : OpenPowers w) (wp : ∃ i, 0 < w i) :
    ∃ f : Packet L → ℝ, Reading w f := by
  let hs : SumLaw w := sum_law hw
  let hf : FlagLaw w := flag_law hw
  let _ := packetRing hw hs
  let _ := packetAlg hw hs hf
  have comp := ordered_packets hw wp hs hf
  obtain ⟨R,ring,f,span,diff⟩ := difference_ring (Space w)
  obtain ⟨alg,scale⟩ := real_structure f
  have rep : Realization f := ⟨span,diff,scale⟩
  obtain ⟨g,pos⟩ := cone_state (unit_order comp rep) (positive_mul rep) (positive_stable comp f)
  let F := g.toRingHom.comp f
  have mo (a b : Space w) (h : Below w a b) : F a ≤ F b := by
    change g (f a) ≤ g (f b)
    simpa only [map_sub,sub_nonneg] using pos _ ⟨a,b,h,rfl⟩
  exact ⟨fun X => F (tag w X),map_one F,fun X Y => map_add F (tag w X) (tag w Y),
    fun X Y => map_mul F (tag w X) (tag w Y),fun h => mo _ _ (below_tag.mpr h)⟩

end JointGrid
#print axioms JointGrid.reading_exists
