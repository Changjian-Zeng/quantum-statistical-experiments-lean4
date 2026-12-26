import QuantumCommon.MeanBlockMetricCancel
import QuantumCommon.MeanDualMetric

/-! A reference row may be chosen independently of each test label.
Both ordinary and exactly returned auxiliary conversions obey the same
inequality, with no lower bound on auxiliary eigenvalues. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {I J κ τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype κ] [DecidableEq κ] {X : τ → Sq I} {Y : τ → Sq J} {K : τ → Sq κ} {n m : ℕ}

theorem mean_metric_plain (i j : τ) (hr : (X i).PosDef) (hs : (Y i).PosDef)
    (hx : (X j).PosSemidef) (hy : (Y j).PosSemidef) (h : plainBlocks X Y n m) :
    meanPair (Y i) (Y j) (Y j)^m ≤ meanPair (X i) (X j) (X j)^n := by
  obtain ⟨T,hT⟩ := h
  change ∀ z, T.apply (tensorPowerMat (X z) n) = tensorPowerMat (Y z) m at hT
  have hr' : (T.apply (tensorPowerMat (X i) n)).PosDef := by
    rw [hT i]
    exact tensorPowerMat_posDef hs m
  have g := mean_metric_data T (tensorPowerMat_posDef hr n) hr'
    (tensorPowerMat_posSemidef hx n)
  rwa [hT i,hT j,mean_pair_tensorPowerMat hs hy,mean_pair_tensorPowerMat hr hx] at g

theorem mean_metric_fixed (i j : τ) (hr : (X i).PosDef) (hs : (Y i).PosDef)
    (hx : (X j).PosSemidef) (hy : (Y j).PosSemidef) (hk : (K i).PosDef)
    (hl : IsQuantumState (K j)) (h : fixedBlocks X Y K n m) :
    meanPair (Y i) (Y j) (Y j)^m ≤ meanPair (X i) (X j) (X j)^n := by
  obtain ⟨T,hT⟩ := h
  change ∀ z, T.apply (tensorPowerMat (X z) n ⊗ₖ K z) = tensorPowerMat (Y z) m ⊗ₖ K z at hT
  have hn : K j ≠ 0 := by
    intro hz
    have he := hl.2
    rw [hz,trace_zero] at he
    exact zero_ne_one he
  apply mean_metric_cancel hr hs hx hy hk hl.1 hn
  have hr' : (T.apply (tensorPowerMat (X i) n ⊗ₖ K i)).PosDef := by
    rw [hT i]
    exact (tensorPowerMat_posDef hs m).kronecker hk
  have g := mean_metric_data T ((tensorPowerMat_posDef hr n).kronecker hk) hr'
    ((tensorPowerMat_posSemidef hx n).kronecker hl.1)
  rwa [hT i,hT j] at g

end QuantumCommon