import QuantumCommon.MeanBlockMetricData
import QuantumCommon.MeanRateLimit

/-! At one exactly attained block, an opposite supremum at least
reciprocal to that block suffices for an actual reverse channel.
Only the anchor row is required to be faithful on each side. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1500000
variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J} {n m : ℕ}

def anchorBlocks (i : τ) (X : τ → Sq I) (Y : τ → Sq J) (n m : ℕ) : Prop :=
  plainBlocks X Y n m ∨
    ∃ (K : Type) (_inst : Fintype K) (_dec : DecidableEq K) (D : τ → Sq K),
      (D i).PosDef ∧ (∀ j, IsQuantumState (D j)) ∧ fixedBlocks X Y D n m

theorem mean_anchor_bound (i j : τ) (hr : (X i).PosDef) (hs : (Y i).PosDef)
    (hx : (X j).PosSemidef) (hy : (Y j).PosSemidef) (h : anchorBlocks i X Y n m) :
    meanPair (Y i) (Y j) (Y j)^m ≤ meanPair (X i) (X j) (X j)^n := by
  rcases h with h|⟨K,inst,dec,D,hk,hd,h⟩
  · exact mean_metric_plain i j hr hs hx hy h
  · exact mean_metric_fixed i j hr hs hx hy hk (hd j) h

theorem mean_anchor_equal (i : τ)
    (hr : (X i).PosDef) (hs : (Y i).PosDef) (hx : ∀ j, IsQuantumState (X j))
    (hy : ∀ j, IsQuantumState (Y j)) (h : plainBlocks X Y n m)
    (he : ∀ j, meanPair (Y i) (Y j) (Y j)^m = meanPair (X i) (X j) (X j)^n) :
    plainBlocks Y X m n := by
  obtain ⟨T,hT⟩ := h
  change ∀ j, T.apply (tensorPowerMat (X j) n) = tensorPowerMat (Y j) m at hT
  have H := tensorPowerMat_posDef hr n
  have K := tensorPowerMat_posDef hs m
  obtain ⟨U,hU⟩ := mean_petz_exists T H K (hT i)
  refine ⟨U,fun j => ?_⟩
  change U.apply (tensorPowerMat (Y j) m) = tensorPowerMat (X j) n
  rw [← hT j]
  apply (mean_recovery_iff_psd hU H K (tensorPowerMat_posSemidef (hx j).1 n)).mpr
  rw [hT j,mean_pair_tensorPowerMat hs (hy j).1 m,mean_pair_tensorPowerMat hr (hx j).1 n]
  exact he j

theorem mean_anchor_reverse {F : ℕ → ℕ → Prop} (i : τ)
    (hr : (X i).PosDef) (hs : (Y i).PosDef) (hx : ∀ j, IsQuantumState (X j))
    (hy : ∀ j, IsQuantumState (Y j)) (hm : 0 < m)
    (h : plainBlocks X Y n m)
    (hf : ∀ a b, F a b → anchorBlocks i Y X a b)
    (hl : ∀ z ∈ upperBounds (eventualRates F), (n:ℝ)/m ≤ z) :
    plainBlocks Y X m n := by
  have he (j : τ) : meanPair (Y i) (Y j) (Y j)^m = meanPair (X i) (X j) (X j)^n := by
    refine le_antisymm (mean_metric_plain i j hr hs (hx j).1 (hy j).1 h) ?_
    exact mean_reverse_limit (mean_pair_state hr (hx i).2 (hx j))
      (mean_pair_state hs (hy i).2 (hy j)) hm
      (fun a b h' => mean_anchor_bound i j hs hr (hy j).1 (hx j).1 (hf a b h')) hl
  exact mean_anchor_equal i hr hs hx hy h he

theorem mean_anchor_lub (i : τ) (hr : (X i).PosDef) (hs : (Y i).PosDef)
    (hx : ∀ j, IsQuantumState (X j)) (hy : ∀ j, IsQuantumState (Y j))
    (hm : 0 < m) (h : plainBlocks X Y n m)
    (hl : IsLUB (eventualRates (plainBlocks Y X)) ((n:ℝ)/m)) :
    plainBlocks Y X m n :=
  mean_anchor_reverse (F := plainBlocks Y X) i hr hs hx hy hm h
    (fun _ _ h' => Or.inl h') (fun _ ha => hl.2 ha)

end QuantumCommon
