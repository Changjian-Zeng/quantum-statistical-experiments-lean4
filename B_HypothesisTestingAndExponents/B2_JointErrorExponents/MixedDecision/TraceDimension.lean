import SpectralMoment

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder
variable {H : Type} [Fintype H] [DecidableEq H]

theorem ov_diagonal_cauchy {Z : Mat H} (hz : Z.IsHermitian) :
    Z.trace.re ^ 2 ≤ (Fintype.card H : ℝ) * (Z^2).trace.re := by
  have each (i : H) : (Z i i).re ^ 2 ≤ ((Z^2) i i).re := by
    rw [sq Z,Matrix.mul_apply,Complex.re_sum]
    have ps (j : H) : (Z i j * Z j i).re = ‖Z i j‖ ^ 2 := by
      rw [← hz.apply j i,RCLike.star_def,Complex.mul_conj,
        Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    simp_rw [ps]
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => ‖Z i j‖^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i))
    exact sq_le_sq.mpr ((Complex.abs_re_le_norm _).trans (le_abs_self _))
  have u := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : H => (1:ℝ))
      (fun i => (Z i i).re)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at u
  simp only [trace,diag_apply,Complex.re_sum]
  exact u.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => each i))
    (Nat.cast_nonneg _))

theorem ov_dimension {R Y : Mat H} (hr : R.IsHermitian) (hy : Y.IsHermitian) :
    (R*R*Y).trace.re ^ 2 ≤ (Fintype.card H : ℝ) * ((R*R*Y)^2).trace.re := by
  let Z := R * Y * R
  have hz : Z.IsHermitian := by
    unfold Matrix.IsHermitian Z
    rw [conjTranspose_mul,conjTranspose_mul,hr.eq,hy.eq,Matrix.mul_assoc]
  have e : Z.trace = (R*R*Y).trace := trace_mul_cycle R Y R
  have f : (Z^2).trace = ((R*R*Y)^2).trace := by
    simp only [Z,sq,← Matrix.mul_assoc]
    rw [trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  rw [← e,← f]
  exact ov_diagonal_cauchy hz

theorem ov_power_dimension {A B : Mat H} (ha : A.PosDef) (hb : B.PosDef) (s : ℝ) :
    let G := spectralPow ha.isHermitian (s/2) * spectralPow hb.isHermitian ((1-s)/2)
    G.trace.re ^ 2 ≤ (Fintype.card H : ℝ) * (G^2).trace.re := by
  have h := ov_dimension (pow_positive_matrix ha (s/4)).isHermitian
    (pow_positive_matrix hb ((1-s)/2)).isHermitian
  rw [pow_mul_matrix ha,show s/4+s/4=s/2 by ring] at h
  exact h

end MultipleDecisions
