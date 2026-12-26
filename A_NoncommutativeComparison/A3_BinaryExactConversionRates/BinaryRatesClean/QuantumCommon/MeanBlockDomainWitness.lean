import QuantumCommon.MeanBlockDomain
import QuantumCommon.MeanWitness

/-! The distinguished input row need only contain the other supports.
Exact return with nonzero overlap against this row automatically
propagates the support condition to the target for positive output length. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 1500000

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J} {n m : ℕ}

theorem mean_domain_anchor (i : τ)
    (hx : ∀ j, IsQuantumState (X j)) (hy : ∀ j, IsQuantumState (Y j))
    (hs : ∀ j, supportedIn (X j) (X i)) (hm : 0 < m) (h : anchorBlocks i X Y n m) :
    ∀ j, supportedIn (Y j) (Y i) := by
  rcases h with h|⟨κ,f,d,K,hk,hl,h⟩
  · exact mean_domain_plain i hx hy hs hm h
  apply mean_domain_discard i hy hm
  apply mean_domain_exact i (exact_trans h (exact_drop (fun j => tensorPowerMat (Y j) m) K
    (fun j => (hl j).2)))
  intro j
  obtain ⟨c,hc,hc'⟩ := mean_psd_scale hk (hl j).1
  exact domain_tensor (tensorPowerMat_posSemidef (hx j).1 n) (hl i).1
    (mean_domain_power (hx j).1 (hx i).1 (hs j) n) (domain_of_scaled hc hc')

theorem mean_domain_witness_anchor (i : τ)
    (hx : ∀ j, IsQuantumState (X j)) (hy : ∀ j, IsQuantumState (Y j))
    (hs : ∀ j, supportedIn (X j) (X i)) (h : witnessBlocks i X Y n m) :
    anchorBlocks i X Y n m := by
  obtain ⟨H,f,d,A,hp,hu,u,w⟩ := frame_rebase_cut i hx hs
  exact mean_anchor_transport u (mean_witness_anchor i hp hu hy
    (mean_witness_transport w h (exact_id Y))) (exact_id Y)

theorem mean_domain_witness_eq (i : τ)
    (hx : ∀ j, IsQuantumState (X j)) (hy : ∀ j, IsQuantumState (Y j))
    (hs : ∀ j, supportedIn (X j) (X i)) : witnessBlocks i X Y = anchorBlocks i X Y := by
  funext n m
  exact propext ⟨mean_domain_witness_anchor i hx hy hs,mean_anchor_witness⟩

theorem mean_domain_witness (i : τ)
    (hx : ∀ j, IsQuantumState (X j)) (hy : ∀ j, IsQuantumState (Y j))
    (hs : ∀ j, supportedIn (X j) (X i)) (hm : 0 < m) (h : witnessBlocks i X Y n m) :
    ∀ j, supportedIn (Y j) (Y i) :=
  mean_domain_anchor i hx hy hs hm (mean_domain_witness_anchor i hx hy hs h)

end QuantumCommon