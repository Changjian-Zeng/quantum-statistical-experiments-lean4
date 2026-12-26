import QuantumCommon.ArcRootWordSupport
import QuantumCommon.ArcSlackShiftLaws

/-! At an attained reciprocal ratio, remove both the auxiliary and every
common tensor multiplicity. Only the forward input needs common support. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Set
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000
variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J} {q p n m k : ℕ} {G : ℕ → ℕ → Prop} {r : ℝ}

theorem arcRootShifted_primitive (u : τ) (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hs : ∀ i j, supportedIn (X i) (X j))
    (hp : 0 < p) (hk : 0 < k)
    (h : plainBlocks X Y (q*k) (p*k)) (g : plainBlocks Y X (p*k) (q*k)) :
    plainBlocks X Y q p ∧ plainBlocks Y X p q := by
  have ht (i j : τ) : supportedIn (Y i) (Y j) :=
    mean_domain_plain j hx hy (fun a => hs a j) (Nat.mul_pos hp hk) h i
  obtain ⟨H,f,d,a,A,ha,_,_,xa,ax,_⟩ := index_support_frame u hx hs
  obtain ⟨L,b,e,c,B,hb,_,_,yb,by',_⟩ := index_support_frame u hy ht
  obtain ⟨v,w⟩ := arcSlackShift_plain u ha hb hk (mean_plain_transport ax h yb)
    (mean_plain_transport by' g xa)
  exact ⟨mean_plain_transport xa v by',mean_plain_transport yb w ax⟩

theorem arcRootShifted_endpoint (u : τ) (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hs : ∀ i j, supportedIn (X i) (X j))
    (hr : 0 < r) (hc : Nat.Coprime p q) (hq : 0 < q) (he : r = (p:ℝ)/q)
    (hn : 0 < n) (ha : r = (m:ℝ)/n) (h : indexCovered X Y n m)
    (hg : ∀ a b, G a b → witnessBlocks u Y X a b)
    (hl : IsLUB (eventualRates G) (1/r)) :
    plainBlocks X Y q p ∧ plainBlocks Y X p q := by
  have hp : 0 < p := Nat.pos_of_ne_zero fun e => by simp [he,e] at hr
  have hm : 0 < m := Nat.pos_of_ne_zero fun e => by simp [ha,e] at hr
  have hz : ∀ z ∈ upperBounds (eventualRates G), (n:ℝ)/m ≤ z := by
    intro z hZ
    simpa only [ha,one_div,inv_div] using hl.2 hZ
  obtain ⟨v,w⟩ := arcRootShifted_attained u hx hy hs hm h hg hz
  obtain ⟨k,hk,en,em⟩ := index_attained_multiple hc hq hn (he.symm.trans ha)
  rw [en,em] at v w
  exact arcRootShifted_primitive u hx hy hs hp hk v w

end QuantumCommon
