import QuantumCommon.ArcRootWordCancel

/-! Cancellation after support compression. A reverse bound suffices:
the output support condition and the returned reverse channel follow
from the single forward realization. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Set
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000
variable {I J K τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] {X : τ → Sq I} {Y : τ → Sq J} {D : τ → Sq K}
    {n m : ℕ} {G : ℕ → ℕ → Prop}

theorem arcRootShifted_fixed_support (u : τ) (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hs : ∀ i j, supportedIn (X i) (X j))
    (ht : ∀ i j, supportedIn (Y i) (Y j)) (hd : ∀ i, State (D i))
    (h : fixedBlocks X Y D n m) (g : fixedBlocks Y X D m n) :
    plainBlocks X Y n m ∧ plainBlocks Y X m n := by
  obtain ⟨H,f,d,a,A,ha,_,_,xa,ax,_⟩ := index_support_frame u hx hs
  obtain ⟨L,b,e,c,B,hb,_,_,yb,by',_⟩ := index_support_frame u hy ht
  obtain ⟨v,w⟩ := arcRootShifted_fixed u ha hb hd (mean_fixed_transport ax h yb)
    (mean_fixed_transport by' g xa)
  exact ⟨mean_plain_transport xa v by',mean_plain_transport yb w ax⟩

theorem arcRootShifted_attained (u : τ) (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hs : ∀ i j, supportedIn (X i) (X j))
    (hm : 0 < m) (h : indexCovered X Y n m)
    (hg : ∀ a b, G a b → witnessBlocks u Y X a b)
    (hz : ∀ z ∈ upperBounds (eventualRates G), (n:ℝ)/m ≤ z) :
    plainBlocks X Y n m ∧ plainBlocks Y X m n := by
  have ht (i j : τ) : supportedIn (Y i) (Y j) :=
    mean_domain_witness j hx hy (fun k => hs k j) hm (indexCovered_witness j h) i
  have hz' : ∀ z ∈ upperBounds (eventualRates (witnessBlocks u Y X)), (n:ℝ)/m ≤ z := by
    intro z hZ
    apply hz z
    intro t hT
    apply hZ
    obtain ⟨hn,N,hN⟩ := hT
    exact ⟨hn,N,fun k hk => hg _ _ (hN k hk)⟩
  rcases h with h|⟨K,f,d,D,hd,hc,h⟩
  · exact ⟨h,(mean_attained_plain u hx hy (fun k => hs k u) hm h).mpr hz'⟩
  obtain ⟨H,b,e,a,A,ha,_,hu⟩ := index_common_reduce u hd hc
  have v := hu hx hs hy h
  have w := (mean_attained_fixed u hx hy (indexState_quantum ha) (fun k => hs k u)
    (fun k => indexState_supported ha k u) hm v).mpr hz'
  exact arcRootShifted_fixed_support u hx hy hs ht ha v w

end QuantumCommon
