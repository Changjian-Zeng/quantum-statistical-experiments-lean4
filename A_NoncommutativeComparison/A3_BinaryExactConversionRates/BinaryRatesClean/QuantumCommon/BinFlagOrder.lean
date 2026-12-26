import QuantumCommon.BinFlagCount
import QuantumCommon.BinFlagCounter

/-! The smallest miss probability is monotone under a common channel,
multiplicative on products, and therefore cancels a shared factor when
its own miss probability is positive. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1100000
variable {I G L : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype L] [DecidableEq L]

theorem binFlagProj_tensor (X : Sq I) (Y : Sq G) :
    binFlagProj (X ⊗ₖ Y) = binFlagProj X ⊗ₖ binFlagProj Y := by
  apply binFlagProj_unique ((binFlagProj_effect X).1.kronecker (binFlagProj_effect Y).1).1
  · rw [← mul_kronecker_mul, binFlagProj_fix, binFlagProj_fix]
  · obtain ⟨A,ha⟩ := binFlagProj_factor X
    obtain ⟨B,hb⟩ := binFlagProj_factor Y
    exact ⟨A ⊗ₖ B, by rw [ha,hb,mul_kronecker_mul]⟩

theorem binFlagProj_power (Z : Sq I) (n : ℕ) :
    binFlagProj (tensorPowerMat Z n) = tensorPowerMat (binFlagProj Z) n := by
  apply binFlagProj_unique (tensorPowerMat_posSemidef (binFlagProj_effect Z).1 n).1
  · rw [tensorPowerMat_mul, binFlagProj_fix]
  · obtain ⟨R,hR⟩ := binFlagProj_factor Z
    exact ⟨tensorPowerMat R n, by rw [hR,tensorPowerMat_mul]⟩

theorem binMiss_product {X : Sq I} (hx : IsQuantumState X) (Z : Sq I) (Y W : Sq G) :
    binMiss (X ⊗ₖ Y) (Z ⊗ₖ W) = binMiss X Z * binMiss Y W := by
  unfold binMiss
  rw [binFlagProj_tensor, ← mul_kronecker_mul, trace_kronecker,
    (binFlagProj_effect Z).trace_real hx, Complex.re_ofReal_mul]
  rfl

theorem binMiss_word {X : Sq I} (hx : IsQuantumState X) (Z : Sq I) (n : ℕ) :
    binMiss (tensorPowerMat X n) (tensorPowerMat Z n) = binMiss X Z ^ n := by
  rw [binMiss, binFlagProj_power, binMiss_power n hx, Complex.ofReal_re]

theorem binMiss_mono {X Z : Sq I} {Y W : Sq G} (hx : IsQuantumState X)
    (hz : IsQuantumState Z) (T : CPTPMap I G) (h : T.apply X = Y) (g : T.apply Z = W) :
    binMiss X Z ≤ binMiss Y W := by
  let P := binFlagProj W
  have hd : BinaryEffect (meanDualApply T (1-P)) :=
    binFlag_pull T (binFlagProj_effect W).compl
  have hh : (meanDualApply T (1-P) * Z).trace = 0 := by
    rw [mean_dual_pairing, g, Matrix.sub_mul, Matrix.one_mul, binFlagProj_fix, sub_self,
      trace_zero]
  have he : (1 - meanDualApply T (1-P)) = meanDualApply T P := by
    simp only [meanDualApply, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
      Finset.sum_sub_distrib, T.trace_preserving, sub_sub_cancel]
  have hp : (meanDualApply T P - binFlagProj Z).PosSemidef := by
    let D := meanDualApply T (1-P)
    let Q := binFlagProj Z
    have hD : D * Z = 0 := (positive_trace_product hd.1 hz.1).2.mp hh
    have hq : Q.PosSemidef := (binFlagProj_effect Z).1
    have hh' : D * Q = 0 := by
      obtain ⟨R,hr⟩ := binFlagProj_factor Z
      unfold Q
      rw [hr, ← Matrix.mul_assoc, hD, Matrix.zero_mul]
    have hh'' : Q * D = 0 := by
      have hm : D.IsHermitian := hd.1.1
      simpa only [conjTranspose_mul, hq.1.eq, hm.eq, conjTranspose_zero]
        using congrArg Matrix.conjTranspose hh'
    have hi : Q*Q = Q := arcOrbitProj_idem _
    have hc := hd.2.conjTranspose_mul_mul_same (1-Q)
    change ((1-Q)ᴴ * (1-D) * (1-Q)).PosSemidef at hc
    rw [conjTranspose_sub, conjTranspose_one, hq.1.eq, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub Q, Matrix.mul_one, hh'', sub_zero, Matrix.mul_sub, Matrix.mul_one,
      Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, hh', hi, sub_zero, sub_self, sub_zero] at hc
    rw [← he]
    exact hc
  have ha := (positive_trace_product hp hx.1).1
  rw [Matrix.sub_mul, trace_sub, mean_dual_pairing, h, sub_nonneg] at ha
  exact (Complex.le_def.mp ha).1

theorem binMiss_fixed {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {C : Fin 2 → Sq L}
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hc : ∀ i, IsQuantumState (C i)) (hp : 0 < binMiss (C 0) (C 1))
    {n m : ℕ} (h : fixedBlocks X Y C n m) :
    binMiss (X 0) (X 1) ^ n ≤ binMiss (Y 0) (Y 1) ^ m := by
  obtain ⟨T,hT⟩ := h
  have hstate (i : Fin 2) : IsQuantumState (tensorPowerMat (X i) n ⊗ₖ C i) :=
    ⟨(tensorPowerMat_posSemidef (hx i).1 n).kronecker (hc i).1, by
      rw [trace_kronecker,tensorPowerMat_trace,(hx i).2,one_pow,(hc i).2,one_mul]⟩
  have hle := binMiss_mono (hstate 0) (hstate 1) T (hT 0) (hT 1)
  dsimp only at hle
  rw [binMiss_product (tensorPowerMat_isQuantumState (hx 0) n),
    binMiss_product (tensorPowerMat_isQuantumState (hy 0) m),
    binMiss_word (hx 0),binMiss_word (hy 0)] at hle
  exact le_of_mul_le_mul_right hle hp

end QuantumCommon
