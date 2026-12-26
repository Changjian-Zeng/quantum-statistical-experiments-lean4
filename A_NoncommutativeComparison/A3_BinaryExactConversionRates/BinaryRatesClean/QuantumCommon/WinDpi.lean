import QuantumCommon.WinDpiForm

/-! Data processing by the two Schwarz inequalities for the adjoint channel. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1500000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {S R X : Sq I} {v : ℝ} {Y : Sq G}

theorem winDual_schwarz (T : CPTPMap I G) (Y : Sq G) :
    (meanDualApply T (Yᴴ * Y) - (meanDualApply T Y)ᴴ * meanDualApply T Y).PosSemidef := by
  let Z := meanDualApply T Y
  let W r := Y * T.kraus r - T.kraus r * Z
  have he : ∑ r, (W r)ᴴ * W r = meanDualApply T (Yᴴ * Y) - Zᴴ * Z := by
    calc
      _ = meanDualApply T (Yᴴ * Y) - Zᴴ * meanDualApply T Y -
          (meanDualApply T Yᴴ * Z - Zᴴ * (∑ r, (T.kraus r)ᴴ * T.kraus r) * Z) := by
        simp only [W, conjTranspose_sub, conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub,
          Finset.sum_sub_distrib, meanDualApply, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      _ = _ := by
        rw [arcRoot_dual_star, T.trace_preserving, Matrix.mul_one]
        unfold Z
        rw [sub_self, sub_zero]
  rw [← he]
  exact Matrix.posSemidef_sum _ fun r _ => posSemidef_conjTranspose_mul_self (W r)

theorem winDual_score (T : CPTPMap I G) (S : Sq I) (Y : Sq G) :
    winScore S (meanDualApply T Y) = winScore (T.apply S) Y := by
  rw [winScore, winScore, trace_mul_comm, mean_dual_pairing, trace_mul_comm Y]

theorem winDual_square (T : CPTPMap I G) (hs : S.PosSemidef) (Y : Sq G) :
    winScore S ((meanDualApply T Y)ᴴ * meanDualApply T Y) ≤ winScore (T.apply S) (Yᴴ * Y) := by
  have h := (positive_trace_product hs (winDual_schwarz T Y)).1
  rw [Matrix.mul_sub, trace_sub, sub_nonneg] at h
  rw [← winDual_score]
  exact (Complex.le_def.mp h).1

theorem winDual_form (T : CPTPMap I G) (hs : S.PosSemidef) (hr : R.PosSemidef)
    (hv : 0 ≤ v) (Y : Sq G) :
    winForm S R v (meanDualApply T Y) (meanDualApply T Y) ≤
      winForm (T.apply S) (T.apply R) v Y Y := by
  have h := winDual_square T hr Yᴴ
  rw [arcRoot_dual_star, conjTranspose_conjTranspose, conjTranspose_conjTranspose] at h
  exact add_le_add (winDual_square T hs Y) (mul_le_mul_of_nonneg_left h hv)

theorem winDpi (T : CPTPMap I G) (hs : S.PosSemidef) (hr : R.PosSemidef)
    (hv : 0 < v) (hx : winSolve S R v X) (hy : winSolve (T.apply S) (T.apply R) v Y) :
    winScore (T.apply S) Y ≤ winScore S X := by
  have he := winSolve_optimal hs hr hv.le hx (meanDualApply T Y)
  rw [winDual_score] at he
  have hf := winDual_form T hs hr hv.le Y
  rw [winSolve_pair (T.apply_posSemidef hs).1 hy] at hf
  linarith only [he,hf]

end QuantumCommon
