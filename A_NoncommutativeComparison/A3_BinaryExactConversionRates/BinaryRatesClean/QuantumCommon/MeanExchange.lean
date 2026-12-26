import QuantumCommon.MeanAttained
import QuantumCommon.MeanDualRate
import QuantumCommon.MeanBlockDominant

/-! From precise exchanges to reciprocal rates. Neither policy needs
to be closed under addition. A different auxiliary is allowed at each
block and the two directions may use different policies. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1800000
variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J} {n m : ℕ} {F G : ℕ → ℕ → Prop}

def BetweenBlocks (i : τ) (X : τ → Sq I) (Y : τ → Sq J) (F : ℕ → ℕ → Prop) : Prop :=
  (∀ n m, plainBlocks X Y n m → F n m) ∧ (∀ n m, F n m → witnessBlocks i X Y n m)

theorem mean_between_lower (i : τ)
    (hx : ∀ j, IsQuantumState (X j)) (hy : ∀ j, IsQuantumState (Y j))
    (hf : BetweenBlocks i X Y F) (hn : 0 < n) (h : plainBlocks X Y n m) :
    ∀ z ∈ upperBounds (eventualRates F), (m:ℝ)/n ≤ z := by
  intro z hz
  have hh : z ∈ upperBounds (eventualRates (plainBlocks X Y)) := by
    rintro _ ⟨hr,N,hN⟩
    exact hz ⟨hr,N,fun k hnk => hf.1 _ _ (hN k hnk)⟩
  rw [← plain_upper_eq X Y hx hy] at hh
  exact hh ⟨n,m,hn,h,rfl⟩

theorem mean_exchange_lubs (i j : τ)
    (hx : ∀ k, IsQuantumState (X k)) (hy : ∀ k, IsQuantumState (Y k))
    (hs : ∀ k, supportedIn (X k) (X i)) (hd : X j ≠ X i)
    (hn : 0 < n) (hm : 0 < m) (h : plainBlocks X Y n m) (g : plainBlocks Y X m n)
    (hf : BetweenBlocks i X Y F) (hg : BetweenBlocks i Y X G) :
    IsLUB (eventualRates F) ((m:ℝ)/n) ∧ IsLUB (eventualRates G) ((n:ℝ)/m) := by
  have ht := mean_domain_plain i hx hy hs hm h
  obtain ⟨ha,he⟩ := mean_dominant_score i j hx hs
  have hb := (mean_dominant_score i j hy ht).1
  have hne := lt_of_le_of_ne ha (Ne.symm (mt he.mp hd))
  have eq := le_antisymm (mean_dominant_bound i j hy hx ht (Or.inl g))
    (mean_dominant_bound i j hx hy hs (Or.inl h))
  exact ⟨mean_power_lub ha hb (Or.inl hne) hn hm eq
    (fun k l w => mean_dominant_bound i j hx hy hs (hf.2 k l w))
    (mean_between_lower i hx hy hf hn h),
    mean_power_lub hb ha (Or.inr hne) hm hn eq.symm
    (fun k l w => mean_dominant_bound i j hy hx ht (hg.2 k l w))
    (mean_between_lower i hy hx hg hm g)⟩

theorem mean_exchange_iff (i j : τ)
    (hx : ∀ k, IsQuantumState (X k)) (hy : ∀ k, IsQuantumState (Y k))
    (hs : ∀ k, supportedIn (X k) (X i)) (hd : X j ≠ X i)
    (hn : 0 < n) (hm : 0 < m) (h : plainBlocks X Y n m)
    (hf : BetweenBlocks i X Y F) (hg : BetweenBlocks i Y X G) :
    plainBlocks Y X m n ↔
      IsLUB (eventualRates F) ((m:ℝ)/n) ∧ IsLUB (eventualRates G) ((n:ℝ)/m) := by
  refine ⟨fun g => mean_exchange_lubs i j hx hy hs hd hn hm h g hf hg,fun hl => ?_⟩
  apply (mean_attained_plain i hx hy hs hm h).mpr
  intro z hz
  apply hl.2.2
  rintro _ ⟨hr,N,hN⟩
  exact hz ⟨hr,N,fun k hnk => hg.2 _ _ (hN k hnk)⟩

theorem mean_reciprocal_scores (i j : τ) {r : ℝ}
    (hx : ∀ k, IsQuantumState (X k)) (hy : ∀ k, IsQuantumState (Y k))
    (hs : ∀ k, supportedIn (X k) (X i)) (ht : ∀ k, supportedIn (Y k) (Y i))
    (hf : ∀ k l, F k l → witnessBlocks i X Y k l)
    (hg : ∀ k l, G k l → witnessBlocks i Y X k l)
    (hr : 0 < r) (hl : IsLUB (eventualRates F) r) (hk : IsLUB (eventualRates G) (1/r)) :
    Real.log (meanPair (X i) (X j) (X j)) = r * Real.log (meanPair (Y i) (Y j) (Y j)) :=
  mean_reciprocal_lub (mean_dominant_score i j hx hs).1 (mean_dominant_score i j hy ht).1 hr
    (fun k l w => mean_dominant_bound i j hx hy hs (hf k l w))
    (fun k l w => mean_dominant_bound i j hy hx ht (hg k l w)) hl hk

end QuantumCommon