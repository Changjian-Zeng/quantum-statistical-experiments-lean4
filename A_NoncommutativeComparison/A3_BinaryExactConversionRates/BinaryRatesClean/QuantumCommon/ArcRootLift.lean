import UseExchange

/-! Transfer of faithful qubit rigidity to experiments on different
ambient spaces with common supports of rank at most two. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J} {F G : ℕ → ℕ → Prop} {r : ℝ}

theorem arcRootLift_policy {H K : Type} [Fintype H] [DecidableEq H]
    [Fintype K] [DecidableEq K] {U : τ → Sq H} {V : τ → Sq K}
    (xu : Exact X U) (ux : Exact U X) (yv : Exact Y V) (vy : Exact V Y)
    (h : IndexPolicy X Y F) : IndexPolicy U V F := by
  exact ⟨fun k l e => h.1 k l (mean_plain_transport xu e vy),
    fun k l e => indexCovered_transport ux (h.2 k l e) yv⟩

/-- Both policies and their rate sets stay fixed during compression.
Neither a critical block nor an agreement of the two ambient dimensions
is required. -/
theorem arcRootLift [Fintype τ] (rig : Consumer.Rigidity) (i j : τ)
    (hx : ∀ k, IsQuantumState (X k)) (hy : ∀ k, IsQuantumState (Y k))
    (hs : ∀ k a, supportedIn (X k) (X a)) (ht : ∀ k a, supportedIn (Y k) (Y a))
    (hI : (X i).rank ≤ 2) (hJ : (Y i).rank ≤ 2) (hne : X i ≠ X j) (hr : 0 < r)
    (hf : IndexPolicy X Y F) (hg : IndexPolicy Y X G) :
    (IsLUB (eventualRates F) r ∧ IsLUB (eventualRates G) (1/r)) ↔
      r = 1 ∧ Exact X Y ∧ Exact Y X := by
  have hF := indexPolicy_between i hf
  have hG := indexPolicy_between i hg
  constructor
  · rintro ⟨hl,hk⟩
    have he := indexRate_identifies i j hx hy (fun k => hs k i) (fun k => ht k i)
      hr hF.2 hG.2 hl hk
    obtain ⟨U,hu,xu,ux,ne⟩ := indexDegree_rank_two i hx hs
      (indexDegree_rank_eq_two i j hx hs hne hI)
    obtain ⟨V,hv,yv,vy,_⟩ := indexDegree_rank_two i hy ht
      (indexDegree_rank_eq_two i j hy ht (mt he.mpr hne) hJ)
    obtain ⟨e,f,g⟩ := rig τ U V i j r F G hu hv ((ne i j).mp hne) hr
      (arcRootLift_policy xu ux yv vy hf) (arcRootLift_policy yv vy xu ux hg) hl hk
    exact ⟨e,exact_trans xu (exact_trans f vy),exact_trans yv (exact_trans g ux)⟩
  · rintro ⟨rfl,f,g⟩
    rw [div_one]
    exact indexExact_lubs i j hx hy (fun k => hs k i) hne hF hG f g

end QuantumCommon
