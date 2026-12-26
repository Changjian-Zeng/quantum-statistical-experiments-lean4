import TargetPair

/-! A common positive substate for the two source rows. The large block
uses half the sum of the rows minus half a scalar majorant of their
difference. The scalar 1/362 is just above the norm of that difference. -/
noncomputable section
namespace QuantumCommon
open QCert Matrix
open scoped ComplexOrder
set_option maxHeartbeats 1200000

private def realPair (x y z : ℝ) : Sq Bit :=
  !![(x : ℂ), (y : ℂ); (y : ℂ), (z : ℂ)]

private theorem realPair_psd (x y z : ℝ) (hx : 0 < x) (hz : 0 < z - y/x*y) :
    (realPair x y z).PosSemidef := by
  let U : Sq Bit := !![1,0;((y/x:ℝ):ℂ),1]
  have he : realPair x y z = U * two x (z - y/x*y) * Uᴴ := by
    have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    ext i j : 1
    rw [Matrix.mul_apply,two,realDiag]
    simp only [Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;>
      simp [realPair,U,Fin.sum_univ_two] <;>
      field_simp
    ring
  rw [he]
  exact (two_pos hx hz).posSemidef.mul_mul_conjTranspose_same U

private theorem tilt_half :
    tilt large small (1/2) = realPair (1/2) (1/512) (1/2) := by
  have h : (Real.sqrt (1/2) : ℂ)^2 = 1/2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  ext i j : 1
  rw [tilt,turn_star,two,realDiag,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;>
    norm_num [turn,large,small,noise,Fin.sum_univ_two,Matrix.cons_val,realPair] at h ⊢
  · linear_combination h
  · linear_combination (1/256 : ℂ) * h
  · linear_combination (1/256 : ℂ) * h
  · linear_combination h

private def sharedPair : Sq Bit :=
  realPair (1/2 + 1/1024 - 1/724) (1/1024) (1/2 - 1/1024 - 1/724)

def sharpM := blk (((1-noise:ℝ):ℂ) • sharedPair) (0 : Sq Bit)

theorem sharpM_psd : sharpM.PosSemidef := by
  apply blk_posSemidef _ PosSemidef.zero
  exact target_scale (realPair_psd _ _ _ (by norm_num) (by norm_num))

theorem sharp_leftR_ge : (leftR - sharpM).PosSemidef := by
  rw [leftR,sharpM,blk_sub,sub_zero,← smul_sub,tilt_half]
  apply blk_posSemidef _ target_rf.posSemidef
  apply target_scale
  have he : realPair (1/2) (1/512) (1/2) - sharedPair =
      realPair (1/724-1/1024) (1/1024) (1/724+1/1024) := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> norm_num [sharedPair,realPair,Matrix.cons_val]
  rw [he]
  exact realPair_psd _ _ _ (by norm_num) (by norm_num)

theorem sharp_leftS_ge : (leftS - sharpM).PosSemidef := by
  rw [leftS,sharpM,blk_sub,sub_zero,← smul_sub]
  apply blk_posSemidef _ target_fr.posSemidef
  apply target_scale
  have he : two large small - sharedPair =
      realPair (1/724+1/1024) (-1/1024) (1/724-1/1024) := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      norm_num [two,realDiag,diagonal_apply,sharedPair,realPair,Matrix.cons_val,large,small,noise]
  rw [he]
  exact realPair_psd _ _ _ (by norm_num) (by norm_num)

theorem sharpM_trace : sharpM.trace.re = (255:ℝ)/256*(361/362) := by
  rw [sharpM,blk_trace,trace_smul,trace_fin_two,trace_zero]
  norm_num [sharedPair,realPair,Matrix.cons_val,noise,Complex.div_re,Complex.div_im,
    Complex.mul_re,Complex.mul_im]

end QuantumCommon
