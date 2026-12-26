import QuantumSpectral.MeetPinDom
import QuantumSpectral.MeetPairTrace

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder

def shortFlip : Space 4 := diagonal ![1,-1,1,-1]

theorem shortFlip_unit : shortFlip * shortFlipᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [shortFlip,diagonal_apply,Matrix.mul_apply,Fin.sum_univ_succ]

theorem shortFlip_left : shortP * shortFlip = shortFlip * shortP := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shortP,shortFlip]

theorem shortFlip_right : shortQ * shortFlip = shortFlip * shortQ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shortQ,shortFlip]

variable {M : Space 4}

theorem shortFlip_pin (pm : M.PosSemidef) (jm : shortJ * M = M) :
    meetPin shortFlip M = shortDiag (M 0 0).re (M 1 1).re := by
  have mj := congrArg Matrix.conjTranspose jm
  rw [Matrix.conjTranspose_mul,pm.isHermitian.eq,shortJ_psd.isHermitian.eq] at mj
  have e : shortJ * M * shortJ = M := by rw [jm,mj]
  have diag (i) : ((M i i).re : ℂ) = M i i := by
    apply Complex.ext
    · rfl
    · exact (Complex.le_def.mp (show 0 ≤ M i i from pm.diag_nonneg)).2
  conv_lhs => rw [← e]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [meetPin,shortFlip,shortJ,shortDiag,Complex.real_smul,diag] <;> ring

theorem meet_pin_left (pm : M.PosSemidef) (jm : shortJ * M = M) (r : ℝ)
    (dom : M ∈ bareRegion (flatStates 4 ∪ {Real.exp r • shortP})) :
    shortDiag (M 0 0).re (M 1 1).re ∈ bareRegion (flatStates 4 ∪ {Real.exp r • shortP}) := by
  rw [← shortFlip_pin pm jm]
  exact meetPin_dom shortFlip_unit (shortP_flat.1.smul (Real.exp_pos _).le)
    (by rw [Matrix.smul_mul,Matrix.mul_smul,shortFlip_left]) dom

theorem meet_pin_right (pm : M.PosSemidef) (jm : shortJ * M = M) (r : ℝ)
    (dom : M ∈ bareRegion (flatStates 4 ∪ {Real.exp r • shortQ})) :
    shortDiag (M 0 0).re (M 1 1).re ∈ bareRegion (flatStates 4 ∪ {Real.exp r • shortQ}) := by
  rw [← shortFlip_pin pm jm]
  exact meetPin_dom shortFlip_unit (shortQ_flat.1.smul (Real.exp_pos _).le)
    (by rw [Matrix.smul_mul,Matrix.mul_smul,shortFlip_right]) dom

end QuantumSpectral

#print axioms QuantumSpectral.shortFlip
#print axioms QuantumSpectral.shortFlip_unit
#print axioms QuantumSpectral.shortFlip_left
#print axioms QuantumSpectral.shortFlip_right
#print axioms QuantumSpectral.shortFlip_pin
#print axioms QuantumSpectral.meet_pin_left
#print axioms QuantumSpectral.meet_pin_right
