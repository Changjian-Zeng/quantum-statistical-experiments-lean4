import QuantumSpectral.ShearData

/-! The inverse of the shear state is affine in its phase.
The comparison error factors as a positive multiple of a rank-one matrix. -/
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder

def shearFactor (R : ℝ) : ℝ := 1+(1+Real.sqrt 2)*(1-R)

theorem shearFactor_one {R : ℝ} (hR : R ≤ 1) : 1 ≤ shearFactor R :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr hR))

theorem shearFactor_pos {R : ℝ} (hR : R ≤ 1) : 0 < shearFactor R :=
  zero_lt_one.trans_le (shearFactor_one hR)

private def invPoint (z : ℂ) : Space 2 := !![2,-star z; -z,1]

private theorem inv_identity (z : Circle) : shearFamily z * invPoint z = 1 := by
  have e : shearFamily z = !![1,star (z : ℂ); (z : ℂ),2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [shearFamily,shear,Matrix.mul_apply,Fin.sum_univ_two,
        RCLike.star_def,Complex.mul_conj']
  rw [e]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [invPoint,Matrix.mul_apply,Fin.sum_univ_two,
      RCLike.star_def,Complex.mul_conj',Complex.conj_mul']
  ring

private theorem inv_scaled (z : Circle) {q : ℝ} (hq : 0 < q) :
    (q⁻¹ • shearFamily z)⁻¹ = q • invPoint z := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul,Matrix.mul_smul,inv_identity,inv_smul_smul₀ hq.ne']

private theorem entry_bound (R : ℝ) (x : ℂ) :
    shearFactor R • (-x) - -(R • x) =
      (shearFactor R-1) • (-((Real.sqrt 2 : ℂ)*x)) := by
  have e : shearFactor R - R = (shearFactor R-1) * Real.sqrt 2 := by
    unfold shearFactor
    rw [add_sub_cancel_left,mul_right_comm (1+Real.sqrt 2),add_mul 1 (Real.sqrt 2) (Real.sqrt 2),
      Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  rw [← smul_neg R x,← sub_smul,e,mul_smul,smul_neg (Real.sqrt 2)]
  simp only [Complex.real_smul]

private theorem inv_error (z : Circle) {R : ℝ} (hR : R ≤ 1) :
    invPoint (R • (z:ℂ)) ≤ shearFactor R • invPoint z := by
  let v : Fin 2 → ℂ := ![(Real.sqrt 2 : ℂ),-(z:ℂ)]
  have vv : vecMulVec v (star v) =
      !![2,-((Real.sqrt 2 : ℂ)*star (z:ℂ)); -((Real.sqrt 2 : ℂ)*(z:ℂ)),1] := by
    have sqrt : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [vecMulVec_apply,v,RCLike.star_def,Complex.mul_conj',sqrt,mul_comm]
  have pos := (posSemidef_vecMulVec_self_star v).smul (sub_nonneg.mpr (shearFactor_one hR))
  rw [vv] at pos
  rw [Matrix.le_iff]
  convert pos using 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [invPoint,Matrix.sub_apply,Matrix.smul_apply,star_smul,star_trivial]
  · rw [sub_smul,one_smul]
    rfl
  · exact entry_bound R (star (z:ℂ))
  · exact entry_bound R (z:ℂ)
  · rw [sub_smul,one_smul]
    rfl

theorem shear_inverse {k : ℕ} (p : Fin k → Circle) (w : Fin k → ℝ)
    (hw : Prior w) (z : Circle) {R : ℝ} (hR : R ≤ 1)
    (avg : ∑ i, w i • (p i : ℂ) = R • (z : ℂ)) :
    (∑ i, w i • (shearFamily (p i))⁻¹) ≤ ((shearFactor R)⁻¹ • shearFamily z)⁻¹ := by
  have e : (∑ i, w i • (shearFamily (p i))⁻¹) = invPoint (R • (z:ℂ)) := by
    have st := congrArg star avg
    simp only [star_sum,star_smul,star_trivial] at st
    have hi (i : Fin k) : (shearFamily (p i))⁻¹ = invPoint (p i) :=
      Matrix.inv_eq_right_inv (inv_identity _)
    ext a b
    simp only [hi,Matrix.sum_apply,Matrix.smul_apply]
    fin_cases a <;> fin_cases b
    · change (∑ i, w i • (2:ℂ)) = 2
      rw [← Finset.sum_smul,hw.2,one_smul]
    · change (∑ i, w i • -star (p i:ℂ)) = -star (R • (z:ℂ))
      simp only [star_smul,star_trivial,smul_neg,Finset.sum_neg_distrib,st]
    · change (∑ i, w i • -(p i:ℂ)) = -(R • (z:ℂ))
      simp only [smul_neg,Finset.sum_neg_distrib,avg]
    · change (∑ i, w i • (1:ℂ)) = 1
      rw [← Finset.sum_smul,hw.2,one_smul]
  rw [e,inv_scaled z (shearFactor_pos hR)]
  exact inv_error z hR

end QuantumSpectral
