import TargetPair

/-! The midpoint of the two normalised first summands is invariant under
the involution exchanging them. Explicit solutions of the two matrix
equations certify the same inverse quadratic trace on both sides. -/

namespace QuantumCommon
noncomputable section
open QCert Matrix
open scoped ComplexOrder
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

def betterP : ℝ := ((255:ℝ)/256*(65535/65536)) / (1-1/131072)

theorem betterP_pos : 0 < betterP := by norm_num [betterP]

theorem betterP_lt_one : betterP < 1 := by norm_num [betterP]

theorem better_power : (1241:ℝ)/10000 < betterP^532 := by
  rw [show (532:ℕ) = 133*4 by decide, pow_mul]
  norm_num [betterP]

private def midpoint : Sq Bit := !![513/1024, 1/1024; 1/1024, 511/1024]

def betterZ : Sq (Bit ⊕ Bit) := blk midpoint (0 : Sq Bit)

private theorem rotated_source :
    tilt large small (1/2) = !![1/2,1/512;1/512,1/2] := by
  have h : (Real.sqrt (1/2) : ℂ)^2 = 1/2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  ext i j : 1
  rw [tilt,turn_star,two,realDiag,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;>
    norm_num [turn,large,small,noise,Fin.sum_univ_two,Matrix.cons_val] at h ⊢
  · linear_combination h
  · linear_combination (1/256 : ℂ) * h
  · linear_combination (1/256 : ℂ) * h
  · linear_combination h

theorem betterZ_psd : betterZ.PosSemidef := by
  apply blk_posSemidef _ PosSemidef.zero
  have hr : (tilt large small (1/2)).PosDef :=
    rot_pos (h := 1/2) (by norm_num) (by norm_num) target_pos
  have he : midpoint = (1/2:ℂ) • (tilt large small (1/2) + two large small) := by
    rw [rotated_source]
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      norm_num [midpoint, two, realDiag, large, small, noise,
        Matrix.diagonal_apply, Matrix.cons_val]
  rw [he]
  exact (hr.posSemidef.add target_pos.posSemidef).smul
    (by rw [Complex.nonneg_iff]; norm_num [Complex.div_re,Complex.div_im])

theorem betterZ_trace : betterZ.trace = 1 := by
  rw [betterZ, blk_trace, trace_fin_two, trace_zero]
  norm_num [midpoint, Matrix.cons_val]

private def rotatedSolve : Sq Bit :=
  !![65408/65025,-128/65535;-128/65025,21888/21845]

private def diagonalSolve : Sq Bit :=
  !![21888/21845,128/65535;128/65025,65408/65025]

private theorem inverse_midpoint {A : Sq (Bit ⊕ Bit)} (ha : A.PosDef)
    (U : Sq Bit) (he : A * blk U (0 : Sq Bit) = betterZ)
    (ht : (midpoint * U).trace = 16777088/16711425) :
    (betterZ * A⁻¹ * betterZ).trace.re = betterP⁻¹ := by
  have hu : A⁻¹ * betterZ = blk U (0 : Sq Bit) := by
    rw [← he, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A
      (A.isUnit_iff_isUnit_det.mp ha.isUnit), Matrix.one_mul]
  rw [Matrix.mul_assoc, hu, betterZ, blk_mul, Matrix.zero_mul, blk_trace,
    trace_zero, add_zero, ht]
  norm_num [betterP, Complex.div_re, Complex.div_im]

theorem better_leftR :
    (betterZ * leftR⁻¹ * betterZ).trace.re = betterP⁻¹ := by
  apply inverse_midpoint leftR_valid.1 rotatedSolve
  · rw [leftR, blk_mul, Matrix.mul_zero, betterZ, rotated_source]
    congr 1
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      norm_num [midpoint, rotatedSolve, noise, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.cons_val]
  · rw [trace_fin_two]
    norm_num [midpoint, rotatedSolve, Matrix.mul_apply, Fin.sum_univ_two, Matrix.cons_val]

theorem better_leftS :
    (betterZ * leftS⁻¹ * betterZ).trace.re = betterP⁻¹ := by
  apply inverse_midpoint leftS_valid.1 diagonalSolve
  · rw [leftS, blk_mul, Matrix.mul_zero, betterZ]
    congr 1
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      norm_num [midpoint, diagonalSolve, two, realDiag, large, small, noise,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.cons_val]
  · rw [trace_fin_two]
    norm_num [midpoint, diagonalSolve, Matrix.mul_apply, Fin.sum_univ_two, Matrix.cons_val]

end
end QuantumCommon
