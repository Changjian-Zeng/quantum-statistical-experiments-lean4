import QuantumCommon.ArcRootWordModular

/-! In dimension three the skew part of the shifted relative moment
detects the trace of a commutator cube. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder
set_option maxHeartbeats 2700000

private def arcRootWordRaw (d e : Fin 3 → ℂ) (B : Sq (Fin 3)) : ℂ :=
  (B * diagonal d * B * diagonal e * B * (diagonal e * diagonal e)).trace

private theorem arcRootWordRaw_trace (A B C : Sq (Fin 3)) :
    (A * B * C).trace = ∑ i, ∑ k, (∑ j, A i j * B j k) * C k i := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]

private theorem arcRootWordRaw_formula (d e : Fin 3 → ℂ) (B : Sq (Fin 3)) :
    arcRootWordRaw d e B =
      ∑ i, ∑ k, (∑ j, B i j * d j * (B j k * e k)) * (B k i * (e i * e i)) := by
  have h := arcRootWordRaw_trace (B * diagonal d) (B * diagonal e)
    (B * (diagonal e * diagonal e))
  simpa only [arcRootWordRaw,diagonal_mul_diagonal,mul_diagonal,Matrix.mul_assoc] using h

private theorem arcRootWordRaw_skew (d e : Fin 3 → ℂ) (B : Sq (Fin 3)) :
    arcRootWordRaw d e B - arcRootWordRaw d e Bᵀ =
      (B 0 1 * B 1 2 * B 2 0 - B 0 2 * B 2 1 * B 1 0) *
        ((d 1 * e 2 - d 2 * e 1) * e 0 ^ 2 +
         (d 2 * e 0 - d 0 * e 2) * e 1 ^ 2 +
         (d 0 * e 1 - d 1 * e 0) * e 2 ^ 2) := by
  simp only [arcRootWordRaw_formula,Fin.sum_univ_three,transpose_apply]
  ring

private theorem arcRootWordRaw_cube (d : Fin 3 → ℂ) (B : Sq (Fin 3)) :
    ((diagonal d * B - B * diagonal d)^3).trace =
      (B 0 1 * B 1 2 * B 2 0 - B 0 2 * B 2 1 * B 1 0) *
        (3 * (d 0 - d 1) * (d 1 - d 2) * (d 2 - d 0)) := by
  rw [pow_succ _ 2,sq,arcRootWordRaw_trace]
  simp only [Fin.sum_univ_three,Matrix.sub_apply,diagonal_mul,mul_diagonal]
  ring

theorem arcRootWord_diagonal {d : Fin 3 → ℂ} (hr : (diagonal d).PosDef)
    (B : Sq (Fin 3)) (hc : ((diagonal d * B - B * diagonal d)^3).trace ≠ 0) :
    arcRootWordModular (diagonal d) B ≠ arcRootWordModular (diagonal d) Bᵀ := by
  let e := fun i => (d i)⁻¹
  have hp := posDef_diagonal_iff.mp hr
  have hn (i : Fin 3) := (hp i).ne'
  have hi : (diagonal d)⁻¹ = diagonal e := by
    apply hr.isUnit.mul_left_cancel
    rw [Matrix.mul_nonsing_inv _ ((diagonal d).isUnit_iff_isUnit_det.mp hr.isUnit),
      diagonal_mul_diagonal]
    simp only [e,mul_inv_cancel₀ (hn _),diagonal_one]
  have hs : d 0 + d 1 + d 2 ≠ 0 := (add_pos (add_pos (hp 0) (hp 1)) (hp 2)).ne'
  rw [arcRootWordRaw_cube] at hc
  rw [arcRootWord_modular hr,arcRootWord_modular hr,hi]
  change arcRootWordRaw d e B ≠ arcRootWordRaw d e Bᵀ
  rw [← sub_ne_zero,arcRootWordRaw_skew]
  have hcoef :
      ((d 1 * e 2 - d 2 * e 1) * e 0 ^ 2 +
       (d 2 * e 0 - d 0 * e 2) * e 1 ^ 2 +
       (d 0 * e 1 - d 1 * e 0) * e 2 ^ 2) * (3 * (d 0*d 1*d 2)^2) =
      (3 * (d 0 - d 1) * (d 1 - d 2) * (d 2 - d 0)) * (-(d 0 + d 1 + d 2)) := by
    unfold e
    field_simp [hn]
    ring
  intro h
  apply mul_ne_zero hc (neg_ne_zero.mpr hs)
  rw [mul_assoc,← hcoef,← mul_assoc,h,zero_mul]

end QuantumCommon
