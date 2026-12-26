import QuantumCommon.IndexCovered
import QuantumCommon.IndexDegreeProducts
import QuantumCommon.IndexDegreeWord

/-! Exact recognition by iterated means on commuting families. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J}
    {F G : ℕ → ℕ → Prop} {r : ℝ} {i : τ}
    {l : List (τ × Set.Icc (0:ℝ) 1)} {M : Sq I} {N : Sq J}

variable {n m : ℕ}

def IndexAligned (X : τ → Sq I) (Y : τ → Sq J) (n m : ℕ) : Prop :=
  ∀ (i : τ) (l : List (τ × Set.Icc (0:ℝ) 1)) {M : Sq I} {N : Sq J},
    IndexPath X i l M → IndexPath Y i l N → M.trace.re ^ n = N.trace.re ^ m

theorem indexAligned_symm (h : IndexAligned X Y n m) : IndexAligned Y X m n :=
  fun i l _ _ g f => (h i l f g).symm

theorem indexAligned_of_exchange (hx : ∀ k, IsQuantumState (X k))
    (hy : ∀ k, IsQuantumState (Y k)) (h : indexCovered X Y n m)
    (g : indexCovered Y X m n) : IndexAligned X Y n m :=
  fun i _ _ _ a b => le_antisymm (indexPath_covered a b (hx i).1 (hy i).1 h)
    (indexPath_covered b a (hy i).1 (hx i).1 g)

theorem indexAligned_of_rates (hx : ∀ k, IsQuantumState (X k))
    (hy : ∀ k, IsQuantumState (Y k)) (hr : 0 < r)
    (hf : ∀ k l, F k l → indexCovered X Y k l)
    (hg : ∀ k l, G k l → indexCovered Y X k l)
    (hl : IsLUB (eventualRates F) r) (hk : IsLUB (eventualRates G) (1/r))
    (hn : 0 < n) (he : r = (m:ℝ)/n) : IndexAligned X Y n m :=
  fun _ _ _ _ a b => indexPower_align (indexPath_bounds b hy).1 hn he
    (indexPath_law a b hx hy hr hf hg hl hk)

theorem indexAligned_commuting [Fintype τ] (i : τ) (hx : ∀ k, State (X k))
    (hy : ∀ k, State (Y k)) (hc : ∀ j k, Commute (X j) (X k))
    (hd : ∀ j k, Commute (Y j) (Y k)) (h : IndexAligned X Y n m) :
    plainBlocks X Y n m := by
  obtain ⟨x,hx',_,fx,gx,_⟩ := index_joint_diagonal hx hc
  obtain ⟨y,hy',_,fy,gy,_⟩ := index_joint_diagonal hy hd
  obtain ⟨δ,hδ,hw⟩ := indexDegree_word i
  refine mean_plain_transport fx (indexDegree_joint_blocks i hx' hy' hδ ?_) gy
  intro s hs
  obtain ⟨p,hp⟩ := hw s hs
  obtain ⟨P,hP,eP⟩ := hp x hx'
  obtain ⟨Q,hQ,eQ⟩ := hp y hy'
  obtain ⟨A,hA⟩ := indexPath_exists (fun k => (hx k).1.posSemidef) i p
  obtain ⟨B,hB⟩ := indexPath_exists (fun k => (hy k).1.posSemidef) i p
  have ex := le_antisymm (indexPath_exact hP hA gx) (indexPath_exact hA hP fx)
  have ey := le_antisymm (indexPath_exact hQ hB gy) (indexPath_exact hB hQ fy)
  rw [← eP, ← eQ, ex, ey, h i p hA hB]

theorem indexAligned_iff [Fintype τ] (i : τ) (hx : ∀ k, State (X k))
    (hy : ∀ k, State (Y k)) (hc : ∀ j k, Commute (X j) (X k))
    (hd : ∀ j k, Commute (Y j) (Y k)) :
    IndexAligned X Y n m ↔ plainBlocks X Y n m ∧ plainBlocks Y X m n :=
  ⟨fun h => ⟨indexAligned_commuting i hx hy hc hd h,
    indexAligned_commuting i hy hx hd hc (indexAligned_symm h)⟩,
    fun h => indexAligned_of_exchange (indexState_quantum hx) (indexState_quantum hy)
      (Or.inl h.1) (Or.inl h.2)⟩

end QuantumCommon
