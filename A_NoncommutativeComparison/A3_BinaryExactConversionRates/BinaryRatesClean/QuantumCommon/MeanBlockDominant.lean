import QuantumCommon.MeanBlockDomainWitness
import QuantumCommon.MeanFrameSupportMetric

/-! A supported test state has score at least one, with equality
only at the reference. The score is computed on the original space.
No support hypothesis is imposed on the output family. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1600000

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J} {n m : ℕ}

theorem mean_dominant_score (i j : τ) (hx : ∀ j, IsQuantumState (X j))
    (hs : ∀ j, supportedIn (X j) (X i)) :
    1 ≤ meanPair (X i) (X j) (X j) ∧ (meanPair (X i) (X j) (X j) = 1 ↔ X j = X i) := by
  obtain ⟨H,f,d,g,V,hv,hf,hp,hc,_,U,hu⟩ := frame_rebase_isometry i hx hs
  rw [← frame_support_pair (hx i).1 (hx j).1.1 hv (hf i) (hf j)]
  refine ⟨mean_pair_state hp (hc i).2 (hc j),?_⟩
  rw [mean_pair_state_eq hp (hc i).2 (hc j)]
  constructor
  · intro e
    exact (hu j).symm.trans ((congrArg U.apply e).trans (hu i))
  · intro e
    exact congrArg (fun M => Vᴴ*M*V) e

theorem mean_dominant_bound (i j : τ)
    (hx : ∀ j, IsQuantumState (X j)) (hy : ∀ j, IsQuantumState (Y j))
    (hs : ∀ j, supportedIn (X j) (X i)) (h : witnessBlocks i X Y n m) :
    meanPair (Y i) (Y j) (Y j)^m ≤ meanPair (X i) (X j) (X j)^n := by
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · rw [pow_zero]
    exact one_le_pow₀ (mean_dominant_score i j hx hs).1
  have ht := mean_domain_witness i hx hy hs hm h
  obtain ⟨H,f,d,g,V,hv,hf,hp,hc,_,hax⟩ := frame_rebase_isometry i hx hs
  obtain ⟨L,f',d',g',W,hw,hb,hq,hd,hyb,_⟩ := frame_rebase_isometry i hy ht
  have g := mean_witness_transport hax h hyb
  have a := mean_witness_anchor i hp hc hd g
  have e := mean_anchor_bound i j hp hq (hc j).1 (hd j).1 a
  rw [frame_support_pair (hx i).1 (hx j).1.1 hv (hf i) (hf j),
      frame_support_pair (hy i).1 (hy j).1.1 hw (hb i) (hb j)] at e
  exact e

end QuantumCommon