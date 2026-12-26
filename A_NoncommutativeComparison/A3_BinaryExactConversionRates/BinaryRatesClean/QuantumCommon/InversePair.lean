import TargetPair

/-! A state supported on the common two-dimensional summand has the
same inverse quadratic trace at either source. Rotation of the first
summand fixes the state, so both computations share a single diagonal
linear system. -/

namespace QuantumCommon
noncomputable section
open QCert Matrix
open scoped ComplexOrder

def anchorZ : Sq (Bit ⊕ Bit) :=
  blk ((1/2:ℂ) • (1 : Sq Bit)) (0 : Sq Bit)

theorem anchorZ_psd : anchorZ.PosSemidef := by
  apply blk_posSemidef _ PosSemidef.zero
  exact (PosSemidef.one : (1 : Sq Bit).PosSemidef).smul (by rw [Complex.nonneg_iff]; norm_num [Complex.div_re,Complex.div_im])

theorem anchorZ_trace : anchorZ.trace = 1 := by
  rw [anchorZ, blk_trace, trace_smul, trace_one, trace_zero]
  norm_num [Bit]

private def diagonalSolution := two (65536/65535) (65536/65025)

private theorem solve_diagonal :
    (((1-noise:ℝ):ℂ) • two large small) * diagonalSolution = (1/2:ℂ) • (1 : Sq Bit) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    norm_num [diagonalSolution, two, realDiag, large, small, noise, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.one_apply, Matrix.diagonal_apply, Matrix.cons_val]

private theorem solve_rotated :
    (((1-noise:ℝ):ℂ) • tilt large small (1/2)) * rot (1/2) diagonalSolution =
      (1/2:ℂ) • (1 : Sq Bit) := by
  change (((1-noise:ℝ):ℂ) • rot (1/2) (two large small)) * _ = _
  have he : rot (1/2) (((1-noise:ℝ):ℂ) • two large small) =
      ((1-noise:ℝ):ℂ) • rot (1/2) (two large small) := by
    rw [rot, rot, Matrix.mul_smul, Matrix.smul_mul]
  rw [← he, rot_mul (by norm_num) (by norm_num), solve_diagonal,
    rot, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    turn_star, turn_sq (by norm_num) (by norm_num)]

private theorem inverse_trace_solution {A : Sq (Bit ⊕ Bit)} (hA : A.PosDef)
    (U : Sq Bit) (he : A * blk U (0 : Sq Bit) = anchorZ)
    (ht : U.trace = diagonalSolution.trace) :
    (anchorZ * A⁻¹ * anchorZ).trace.re = ((255:ℝ)/256*(65535/65536))⁻¹ := by
  have hu : A⁻¹ * anchorZ = blk U (0 : Sq Bit) := by
    rw [← he, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A
      (A.isUnit_iff_isUnit_det.mp hA.isUnit), Matrix.one_mul]
  rw [Matrix.mul_assoc, hu, anchorZ, blk_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.zero_mul, blk_trace, trace_zero, add_zero, trace_smul, ht,
    diagonalSolution, two_trace]
  norm_num [Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im]

theorem anchor_leftR :
    (anchorZ * leftR⁻¹ * anchorZ).trace.re = ((255:ℝ)/256*(65535/65536))⁻¹ := by
  apply inverse_trace_solution leftR_valid.1 (rot (1/2) diagonalSolution)
  · rw [leftR, blk_mul, Matrix.mul_zero, solve_rotated]
    rfl
  · exact rot_trace (by norm_num) (by norm_num) _

theorem anchor_leftS :
    (anchorZ * leftS⁻¹ * anchorZ).trace.re = ((255:ℝ)/256*(65535/65536))⁻¹ := by
  apply inverse_trace_solution leftS_valid.1 diagonalSolution
  · rw [leftS, blk_mul, Matrix.mul_zero, solve_diagonal]
    rfl
  · rfl

end
end QuantumCommon
