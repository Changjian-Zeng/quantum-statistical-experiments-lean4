import SpectralReturn.GridLaw

noncomputable section
namespace SpectralReturn
open LatticeReturn LatticeReturn.ReturnGrid Real Matrix
set_option maxHeartbeats 1200000

def diagSpec (C : Step) (i : Fin 2) : Spec C.I where
  U := 1
  left := by simp
  right := by simp
  val := C.prob (level i)
  nn j := (C.prob_pos _ j).le

theorem diag_op (C : Step) (i : Fin 2) : (diagSpec C i).op = C.diagonal i := by
  simp [Spec.op,diagSpec,Step.diagonal,QuantumCommon.diagLaw]

theorem diag_position (C : Step) (i : C.I) :
    posn (diagSpec C 0) (diagSpec C 1) i i = (C.l i:ℝ) := by
  simp only [posn,diagSpec,level,ite_true,one_ne_zero,ite_false,Step.prob]
  rw [log_div (mul_pos (C.pos i) (exp_pos _)).ne' (C.Z_pos _).ne',
    log_div (mul_pos (C.pos i) (exp_pos _)).ne' (C.Z_pos _).ne',
    log_mul (C.pos i).ne' (exp_pos _).ne',log_mul (C.pos i).ne' (exp_pos _).ne',
    log_exp,log_exp]
  have eq := negative_partition C
  unfold Step.G at eq
  linarith

theorem diag_weight {C : Step} {J : ℝ} (h : C.G (1/2) = J) (i : C.I) :
    wt (diagSpec C 0) (diagSpec C 1) i i = exp (-J) * C.p i := by
  have pos : C.Z (1/2) = exp J := by rw [← h, Step.G, exp_log (C.Z_pos _)]
  have neg : C.Z (-(1/2)) = exp J := by
    rw [← h, ← negative_partition, Step.G, exp_log (C.Z_pos _)]
  simp only [wt,diagSpec,level,ite_true,one_ne_zero,ite_false,
    conjTranspose_one,one_apply_eq,norm_one,one_pow,mul_one]
  rw [← Real.sqrt_mul (C.prob_pos _ i).le, ← Real.sqrt_sq (mul_pos (exp_pos (-J)) (C.pos i)).le]
  congr 1
  rw [Step.prob,Step.prob,pos,neg,neg_mul,exp_neg,exp_neg]
  field_simp

theorem diag_chart {C : Step} {J : ℝ} (h : C.G (1/2) = J) :
    Chart (diagSpec C 0) (diagSpec C 1) C 1 J := by
  intro f
  rw [eval,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [diag_position,diag_weight h,one_mul,mul_assoc]
  · intro k _ hk
    simp [wt,diagSpec,one_apply_ne hk.symm]
  simp

end SpectralReturn
