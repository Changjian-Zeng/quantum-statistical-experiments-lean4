import Diagonal
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
noncomputable section
open Matrix
open scoped ComplexOrder ComplexConjugate
namespace QCert

def rightT : ℝ := 2 + (rightS⁻¹ * rightR).trace.re
def rightC : Sq Bit := (Real.sqrt rightT : ℂ)⁻¹ • (rightR + rightS)
def view_x : ℂ := (Real.sqrt (1-noise) : ℂ)
def view_y : ℂ := (Real.sqrt noise : ℂ)
def view_m : ℂ := 32767/32768 * view_x * view_y

theorem view_x_sq : view_x^2 = 255/256 := by
  rw [view_x, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num [noise])]
  norm_num [noise]

theorem view_y_sq : view_y^2 = 1/256 := by
  rw [view_y, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num [noise])]
  norm_num [noise]

theorem view_m_sq : view_m^2 = 273787453695/70368744177664 := by
  rw [view_m, mul_pow, mul_pow, view_x_sq, view_y_sq]
  norm_num

theorem view_w : turn noise = !![view_x,view_y;view_y,-view_x] := rfl

theorem view_wstar : (turn noise)ᴴ = turn noise := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [turn]

theorem view_s : rightS = !![65535/65536,0;0,1/65536] := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    norm_num [rightS,two,realDiag,diagonal_apply, Matrix.cons_val,freq,rare,noise]

theorem view_r :
    rightR = !![8355713/8388608,view_m;view_m,32895/8388608] := by
  change turn noise * rightS * (turn noise)ᴴ = _
  rw [view_wstar, view_w, view_s]
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_succ,Matrix.cons_val,view_m]
  · linear_combination (65535/65536 : ℂ) * view_x_sq + (1/65536 : ℂ) * view_y_sq
  · ring
  · ring
  · linear_combination (1/65536 : ℂ) * view_x_sq + (65535/65536 : ℂ) * view_y_sq

theorem rightS_valid : rightS.PosDef ∧ rightS.trace = 1 := by
  constructor
  · apply PosDef.diagonal
    intro i
    fin_cases i <;> norm_num [freq,rare,noise,Matrix.cons_val]
  · rw [view_s, trace_fin_two]
    norm_num [Matrix.cons_val]

theorem rightR_valid : rightR.PosDef ∧ rightR.trace = 1 := by
  constructor
  · have hd : (turn noise).det = -1 := by
      rw [view_w, det_fin_two]
      norm_num [Matrix.cons_val]
      linear_combination -view_x_sq - view_y_sq
    have hw : IsUnit (turn noise) := by
      rw [Matrix.isUnit_iff_isUnit_det,hd]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    change (turn noise * rightS * (turn noise)ᴴ).PosDef
    rw [← Matrix.star_eq_conjTranspose]
    exact hw.posDef_star_right_conjugate_iff.mpr rightS_valid.1
  · rw [view_r, trace_fin_two]
    norm_num [Matrix.cons_val]

theorem right_ne : rightR * rightS ≠ rightS * rightR := by
  intro he
  have h := congrArg (fun M : Sq Bit => M 0 1) he
  norm_num [view_r,view_s,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.cons_val] at h
  have hz : view_m = 0 := by linear_combination (-32768/32767 : ℂ) * h
  have := view_m_sq
  norm_num [hz] at this

theorem view_sinv : rightS⁻¹ = !![65536/65535,0;0,65536] := by
  apply Matrix.inv_eq_right_inv
  rw [view_s]
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_succ,Matrix.cons_val,Matrix.one_apply]

theorem view_t : rightT = 1090453249/4194240 := by
  rw [rightT,view_sinv,view_r,trace_fin_two]
  norm_num [Matrix.mul_apply,Fin.sum_univ_succ,Matrix.cons_val,Complex.mul_re,Complex.mul_im,
    Complex.div_re,Complex.div_im]

theorem rightT_lt : 256 < rightT := by rw [view_t]; norm_num

theorem rightC_psd : rightC.PosSemidef := by
  apply (rightR_valid.1.posSemidef.add rightS_valid.1.posSemidef).smul
  rw [← Complex.ofReal_inv]
  exact Complex.real_le_real.mpr (inv_nonneg.mpr (Real.sqrt_nonneg _))

theorem rightC_trace : rightC.trace.re ≤ 1/8 := by
  have hl : 16 ≤ Real.sqrt rightT := by
    rw [Real.le_sqrt (by norm_num) (by linarith [rightT_lt])]
    linarith [rightT_lt]
  rw [rightC,trace_smul,trace_add,rightR_valid.2,rightS_valid.2,smul_eq_mul,
    ← Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul,
    Complex.ofReal_re, inv_mul_eq_div, div_le_iff₀ (by linarith : 0 < Real.sqrt rightT)]
  linarith

theorem view_prod :
    (rightR + rightS) * rightS⁻¹ * (rightR + rightS) = (rightT : ℂ) • rightR := by
  rw [view_sinv,view_r,view_s,view_t]
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_succ,Matrix.cons_val]
  · linear_combination (65536 : ℂ) * view_m_sq
  · ring
  · ring
  · linear_combination (65536/65535 : ℂ) * view_m_sq

theorem rightC_swap : rightC * rightS⁻¹ * rightC = rightR := by
  have ht : 0 < rightT := by linarith [rightT_lt]
  rw [rightC, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, view_prod,
    smul_smul, smul_smul, mul_assoc]
  have h : (Real.sqrt rightT : ℂ)⁻¹ * ((Real.sqrt rightT : ℂ)⁻¹ * (rightT : ℂ)) = 1 := by
    rw [← mul_assoc, ← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt ht.le,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne')]
  rw [h,one_smul]

theorem rightC_mean : rightC * rightR⁻¹ * rightC = rightS := by
  have ha : rightR⁻¹ * rightR = 1 :=
    Matrix.nonsing_inv_mul _ (rightR.isUnit_iff_isUnit_det.mp rightR_valid.1.isUnit)
  have hb : rightS⁻¹ * rightS = 1 :=
    Matrix.nonsing_inv_mul _ (rightS.isUnit_iff_isUnit_det.mp rightS_valid.1.isUnit)
  have he : rightR⁻¹ * rightC * rightS⁻¹ * rightC = 1 := by
    rw [Matrix.mul_assoc _ rightS⁻¹, Matrix.mul_assoc rightR⁻¹, ← Matrix.mul_assoc rightC,
      rightC_swap, ha]
  have hf : rightC * (rightR⁻¹ * rightC * rightS⁻¹) = 1 := mul_eq_one_comm.mp he
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc] at hf
  exact calc
    _ = rightC * rightR⁻¹ * rightC * (rightS⁻¹ * rightS) := by rw [hb,Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,hf,Matrix.one_mul]

end QCert
#print axioms QCert.rightT
#print axioms QCert.rightC
#print axioms QCert.view_x
#print axioms QCert.view_y
#print axioms QCert.view_m
#print axioms QCert.view_x_sq
#print axioms QCert.view_y_sq
#print axioms QCert.view_m_sq
#print axioms QCert.view_w
#print axioms QCert.view_wstar
#print axioms QCert.view_s
#print axioms QCert.view_r
#print axioms QCert.rightS_valid
#print axioms QCert.rightR_valid
#print axioms QCert.right_ne
#print axioms QCert.view_sinv
#print axioms QCert.view_t
#print axioms QCert.rightT_lt
#print axioms QCert.rightC_psd
#print axioms QCert.rightC_trace
#print axioms QCert.view_prod
#print axioms QCert.rightC_swap
#print axioms QCert.rightC_mean
