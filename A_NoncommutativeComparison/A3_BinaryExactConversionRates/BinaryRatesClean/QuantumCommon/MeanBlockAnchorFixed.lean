import QuantumCommon.MeanAnchor

/-! At a reciprocal rate endpoint reached with an auxiliary experiment,
the very same auxiliary suffices for an exact reverse channel. The
auxiliary may vary over the family witnessing the opposite supremum. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1700000

variable {I J κ τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype κ] [DecidableEq κ] {X : τ → Sq I} {Y : τ → Sq J} {K : τ → Sq κ} {n m : ℕ}

theorem mean_anchor_fixed_equal (i : τ)
    (hr : (X i).PosDef) (hs : (Y i).PosDef) (hk : (K i).PosDef)
    (hx : ∀ j, (X j).PosSemidef) (hy : ∀ j, (Y j).PosSemidef) (hl : ∀ j, IsQuantumState (K j))
    (h : fixedBlocks X Y K n m) :
    fixedBlocks Y X K m n ↔
      ∀ j, meanPair (Y i) (Y j) (Y j)^m = meanPair (X i) (X j) (X j)^n := by
  constructor
  · intro g j
    exact le_antisymm (mean_metric_fixed i j hr hs (hx j) (hy j) hk (hl j) h)
      (mean_metric_fixed i j hs hr (hy j) (hx j) hk (hl j) g)
  intro he
  obtain ⟨T,hT⟩ := h
  change ∀ j, T.apply (tensorPowerMat (X j) n ⊗ₖ K j) = tensorPowerMat (Y j) m ⊗ₖ K j at hT
  have H := (tensorPowerMat_posDef hr n).kronecker hk
  have G := (tensorPowerMat_posDef hs m).kronecker hk
  obtain ⟨U,hU⟩ := mean_petz_exists T H G (hT i)
  refine ⟨U,fun j => ?_⟩
  change U.apply (tensorPowerMat (Y j) m ⊗ₖ K j) = tensorPowerMat (X j) n ⊗ₖ K j
  rw [← hT j]
  apply (mean_recovery_iff_psd hU H G
    ((tensorPowerMat_posSemidef (hx j) n).kronecker (hl j).1)).mpr
  rw [hT j,mean_pair_kron (tensorPowerMat_posDef hs m) hk
      (tensorPowerMat_posSemidef (hy j) m) (hl j).1,
    mean_pair_kron (tensorPowerMat_posDef hr n) hk
      (tensorPowerMat_posSemidef (hx j) n) (hl j).1,
    mean_pair_tensorPowerMat hs (hy j),mean_pair_tensorPowerMat hr (hx j),he j]

theorem mean_anchor_fixed_reverse {F : ℕ → ℕ → Prop} (i : τ)
    (hr : (X i).PosDef) (hs : (Y i).PosDef) (hk : (K i).PosDef)
    (hx : ∀ j, IsQuantumState (X j)) (hy : ∀ j, IsQuantumState (Y j))
    (hl : ∀ j, IsQuantumState (K j)) (hm : 0 < m) (h : fixedBlocks X Y K n m)
    (hf : ∀ a b, F a b → anchorBlocks i Y X a b)
    (hz : ∀ z ∈ upperBounds (eventualRates F), (n:ℝ)/m ≤ z) : fixedBlocks Y X K m n := by
  apply (mean_anchor_fixed_equal i hr hs hk (fun j => (hx j).1) (fun j => (hy j).1) hl h).mpr
  intro j
  refine le_antisymm (mean_metric_fixed i j hr hs (hx j).1 (hy j).1 hk (hl j) h) ?_
  exact mean_reverse_limit (mean_pair_state hr (hx i).2 (hx j))
    (mean_pair_state hs (hy i).2 (hy j)) hm
    (fun a b h' => mean_anchor_bound i j hs hr (hy j).1 (hx j).1 (hf a b h')) hz

theorem mean_anchor_fixed_iff (i : τ)
    (hr : (X i).PosDef) (hs : (Y i).PosDef) (hk : (K i).PosDef)
    (hx : ∀ j, IsQuantumState (X j)) (hy : ∀ j, IsQuantumState (Y j))
    (hl : ∀ j, IsQuantumState (K j)) (hm : 0 < m) (h : fixedBlocks X Y K n m) :
    fixedBlocks Y X K m n ↔
      ∀ z ∈ upperBounds (eventualRates (anchorBlocks i Y X)), (n:ℝ)/m ≤ z := by
  constructor
  · intro g z hz
    have hh : z ∈ upperBounds (eventualRates (fixedBlocks Y X K)) := by
      rintro _ ⟨hr',N,hN⟩
      exact hz ⟨hr',N,fun k hnk => Or.inr ⟨κ,_,_,K,hk,hl,hN k hnk⟩⟩
    rw [← block_upper_eq (fixed_stable Y X K (fun j => (hy j).2) (fun j => (hx j).2))] at hh
    exact hh ⟨m,n,hm,g,rfl⟩
  · exact mean_anchor_fixed_reverse i hr hs hk hx hy hl hm h (fun _ _ hh => hh)

end QuantumCommon