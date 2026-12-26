import QuantumCommon.IndexDegreeSpin

/-! Recover the orientation-reversing alternative from one unmatched row. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder
variable {A B C D Z : Sq (Fin 2)} {c d : ℂ}

private theorem indexDegree_trace_scalar (hc : c ≠ 0)
    (hz : (C - D) * (C - D) = c • (1 : Sq (Fin 2)))
    (hp : (C - D) * (A - B) = d • (1 : Sq (Fin 2)))
    (hs : (C * C).trace = (D * D).trace) (ha : (A * C).trace = (B * D).trace) :
    (A * (C - D)).trace = d := by
  have he : c • (A - B) = d • (C - D) := by
    calc
      _ = (C - D) * (C - D) * (A - B) := by rw [hz,Matrix.smul_mul,Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, hp, Matrix.mul_smul, Matrix.mul_one]
  have hd : ((C - D) * D).trace = -c := by
    have h := congrArg Matrix.trace hz
    simp only [Matrix.sub_mul, Matrix.mul_sub, trace_sub, trace_smul, trace_one,
      Fintype.card_fin, smul_eq_mul, hs, trace_mul_comm D C] at h
    rw [Matrix.sub_mul, trace_sub]
    push_cast at h
    linear_combination -h / 2
  have h := congrArg (fun M : Sq (Fin 2) => (M * D).trace) he
  simp only [Matrix.smul_mul, trace_smul, hd, smul_eq_mul] at h
  rw [Matrix.sub_mul, trace_sub] at h
  rw [Matrix.mul_sub, trace_sub,ha]
  apply mul_left_cancel₀ hc
  linear_combination -h

theorem indexDegree_reflect (hc : c ≠ 0) (hz : (C - D).trace = 0)
    (hsq : (C - D) * (C - D) = c • (1 : Sq (Fin 2)))
    (hp : (C - D) * (A - B) = d • (1 : Sq (Fin 2)))
    (hs : (C * C).trace = (D * D).trace) (ha : (A * C).trace = (B * D).trace)
    (ht : A.trace = B.trace) :
    A * ((C - D) * indexDegree_skew) = (C - D) * indexDegree_skew * Bᵀ := by
  have he := indexDegree_anticommute hz A
  rw [indexDegree_trace_scalar hc hsq hp hs ha, ← hp, ht, Matrix.mul_sub (C - D) A B] at he
  rw [← Matrix.mul_assoc, Matrix.mul_assoc (C - D) indexDegree_skew, indexDegree_adjugate,
    ← Matrix.mul_assoc, Matrix.mul_sub (C - D) _ B, Matrix.mul_smul, Matrix.mul_one]
  congr 1
  exact add_right_cancel (he.trans (by abel))

theorem indexDegree_reflect_unitary (hh : Z.IsHermitian) {r : ℝ} (hr : 0 < r)
    (hz : Z * Z = (r : ℂ) • (1 : Sq (Fin 2))) :
    let U := ((Real.sqrt r : ℂ)⁻¹) • (Z * indexDegree_skew)
    U * Uᴴ = 1 := by
  dsimp only
  rw [conjTranspose_smul, conjTranspose_mul, hh.eq, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← Matrix.mul_assoc, Matrix.mul_assoc Z indexDegree_skew,
    indexDegree_skew_unit, Matrix.mul_one, hz, smul_smul]
  have hp : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← sq, inv_pow, ← Complex.ofReal_pow,
    Real.sq_sqrt hr.le, inv_mul_cancel₀ hp, one_smul]

end QuantumCommon
