import Diagonal
import Blocks
import Mix

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
open Matrix
open scoped ComplexOrder ComplexConjugate
namespace QCert

def large : ℝ := (1+noise)/2
def small : ℝ := (1-noise)/2

def leftR := blk (((1-noise:ℝ):ℂ) • tilt large small (1/2)) ((noise:ℂ) • two rare freq)
def leftS := blk (((1-noise:ℝ):ℂ) • two large small) ((noise:ℂ) • two freq rare)
def sharedM := blk (((1-noise:ℝ):ℂ) • ((small:ℂ) • (1 : Sq Bit))) (0 : Sq Bit)

theorem target_pos : (two large small).PosDef :=
  two_pos (by norm_num [large,noise]) (by norm_num [small,noise])

theorem target_rf : ((noise:ℂ) • two rare freq).PosDef :=
  scale_posDef (two_pos (by norm_num [rare,noise]) (by norm_num [freq,rare,noise]))
    (by norm_num [noise])

theorem target_fr : ((noise:ℂ) • two freq rare).PosDef :=
  scale_posDef (two_pos (by norm_num [freq,rare,noise]) (by norm_num [rare,noise]))
    (by norm_num [noise])

theorem leftR_valid : leftR.PosDef ∧ leftR.trace = 1 := by
  constructor
  · apply blk_posDef _ target_rf
    exact scale_posDef (rot_pos (h := 1/2) (by norm_num) (by norm_num) target_pos)
      (by norm_num [noise])
  · have h : (tilt large small (1/2)).trace = (two large small).trace :=
      rot_trace (h := 1/2) (by norm_num) (by norm_num) _
    rw [leftR,blk_trace,trace_smul,trace_smul,h,two_trace,two_trace]
    norm_num [large,small,freq,rare,noise]

theorem leftS_valid : leftS.PosDef ∧ leftS.trace = 1 := by
  constructor
  · exact blk_posDef (scale_posDef target_pos (by norm_num [noise])) target_fr
  · rw [leftS,blk_trace,trace_smul,trace_smul,two_trace,two_trace]
    norm_num [large,small,freq,rare,noise]

theorem target_entry : tilt large small (1/2) 0 1 = 1/512 := by
  have h : (Real.sqrt (1/2) : ℂ)^2 = 1/2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [tilt,turn_star,two,realDiag,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  norm_num [turn,large,small,noise,Fin.sum_univ_two,Matrix.cons_val] at h ⊢
  linear_combination (1/256 : ℂ) * h

theorem left_ne : leftR * leftS ≠ leftS * leftR := by
  intro he
  rw [leftR,leftS,blk_mul,blk_mul] at he
  have hh := congrArg (fun M : Sq (Bit ⊕ Bit) => M (.inl 0) (.inl 1)) he
  simp only [blk,fromBlocks_apply₁₁,Matrix.mul_apply,Fin.sum_univ_two,
    Matrix.smul_apply,smul_eq_mul,target_entry] at hh
  norm_num [two,realDiag,large,small,noise,diagonal_apply,Matrix.cons_val] at hh

theorem target_scale {M : Sq Bit} (h : M.PosSemidef) :
    (((1-noise:ℝ):ℂ) • M).PosSemidef :=
  h.smul (Complex.real_le_real.mpr (by norm_num [noise] : (0:ℝ) ≤ 1-noise))

theorem sharedM_psd : sharedM.PosSemidef := by
  apply blk_posSemidef _ PosSemidef.zero
  apply target_scale
  exact (PosSemidef.one : (1 : Sq Bit).PosSemidef).smul
    (Complex.real_le_real.mpr (by norm_num [small,noise] : (0:ℝ) ≤ small))

theorem target_sub : (two large small - (small:ℂ) • (1 : Sq Bit)).PosSemidef := by
  have he : two large small - (small:ℂ) • (1 : Sq Bit) = two noise 0 := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      norm_num [two,realDiag,diagonal_apply,Matrix.one_apply,Matrix.cons_val,large,small,noise]
  rw [he]
  apply PosSemidef.diagonal
  intro i
  apply Complex.real_le_real.mpr
  fin_cases i <;> norm_num [noise]

theorem leftS_ge : (leftS-sharedM).PosSemidef := by
  rw [leftS,sharedM,blk_sub,sub_zero,← smul_sub]
  exact blk_posSemidef (target_scale target_sub) target_fr.posSemidef

theorem leftR_ge : (leftR-sharedM).PosSemidef := by
  rw [leftR,sharedM,blk_sub,sub_zero,← smul_sub]
  apply blk_posSemidef _ target_rf.posSemidef
  apply target_scale
  have he := target_sub.mul_mul_conjTranspose_same (turn (1/2))
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    turn_star,turn_sq (by norm_num) (by norm_num)] at he
  rw [tilt,turn_star]
  exact he

theorem sharedM_trace : sharedM.trace.re = 65025/65536 := by
  rw [sharedM,blk_trace,trace_smul,trace_smul,trace_one,trace_zero]
  norm_num [Bit,small,noise,Complex.div_re,Complex.div_im,Complex.mul_re,Complex.mul_im]

end QCert
#print axioms QCert.large
#print axioms QCert.small
#print axioms QCert.leftR
#print axioms QCert.leftS
#print axioms QCert.sharedM
#print axioms QCert.target_pos
#print axioms QCert.target_rf
#print axioms QCert.target_fr
#print axioms QCert.leftR_valid
#print axioms QCert.leftS_valid
#print axioms QCert.target_entry
#print axioms QCert.left_ne
#print axioms QCert.target_scale
#print axioms QCert.sharedM_psd
#print axioms QCert.target_sub
#print axioms QCert.leftS_ge
#print axioms QCert.leftR_ge
#print axioms QCert.sharedM_trace
