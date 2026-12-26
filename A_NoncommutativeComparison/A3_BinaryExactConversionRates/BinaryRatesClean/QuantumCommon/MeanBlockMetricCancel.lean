import QuantumCommon.MeanBlockMetricPower
import QuantumCommon.Reuse

/-! Cancellation of the auxiliary pairing uses only one faithful
reference row and one nonzero test row of the returned experiment. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1400000

variable {I J κ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype κ] [DecidableEq κ] {R X : Sq I} {S Y : Sq J} {K L : Sq κ} {n m : ℕ}

theorem mean_pair_nonzero (hr : R.PosDef) (hx : X.PosSemidef) (hn : X ≠ 0) :
    0 < meanPair R X X :=
  (mean_pair_pos hr hx.1).lt_of_ne fun h => hn (mean_pair_zero hr hx.1 h.symm)

theorem mean_metric_cancel (hr : R.PosDef) (hs : S.PosDef)
    (hx : X.PosSemidef) (hy : Y.PosSemidef) (hk : K.PosDef) (hl : L.PosSemidef)
    (hn : L ≠ 0)
    (h : meanPair (tensorPowerMat S m ⊗ₖ K) (tensorPowerMat Y m ⊗ₖ L) (tensorPowerMat Y m ⊗ₖ L)
      ≤ meanPair (tensorPowerMat R n ⊗ₖ K) (tensorPowerMat X n ⊗ₖ L) (tensorPowerMat X n ⊗ₖ L)) :
    meanPair S Y Y ^ m ≤ meanPair R X X ^ n := by
  rw [mean_pair_kron (tensorPowerMat_posDef hs m) hk (tensorPowerMat_posSemidef hy m) hl,
      mean_pair_kron (tensorPowerMat_posDef hr n) hk (tensorPowerMat_posSemidef hx n) hl,
      mean_pair_tensorPowerMat hr hx,mean_pair_tensorPowerMat hs hy] at h
  exact le_of_mul_le_mul_right h (mean_pair_nonzero hk hl hn)

end QuantumCommon