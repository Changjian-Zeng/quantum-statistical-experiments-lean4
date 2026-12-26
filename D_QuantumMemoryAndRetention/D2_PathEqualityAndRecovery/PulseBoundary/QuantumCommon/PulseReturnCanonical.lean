import QuantumCommon.PulseRows

noncomputable section
namespace QuantumCommon
open Matrix NormedSpace
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A B D : Matrix ι ι ℂ}

def pulseDirection (A B : Matrix ι ι ℂ) :=
  let U := exp (-((2:ℂ)⁻¹ • CFC.log A))
  CFC.log (U * B * U)

theorem pulse_direction_unique (hd : IsSelfAdjoint D)
    (he : B = pulseRow (CFC.log A) D) : pulseDirection A B = D := by
  let := NormedAlgebra.restrictScalars ℚ ℂ (Matrix ι ι ℂ)
  let T := (2:ℂ)⁻¹ • CFC.log A
  have hm : exp T * exp (-T) = 1 := by
    rw [← exp_add_of_commute (Commute.refl T).neg_right,add_neg_cancel,exp_zero]
  rw [he]
  change CFC.log (exp (-T) * (exp T * exp D * exp T) * exp (-T)) = D
  rw [← mul_assoc,← mul_assoc,mul_eq_one_comm.mp hm,one_mul,mul_assoc,hm,mul_one,
    CFC.log_exp _ hd]

theorem pulse_canonical_at (A : Matrix ι ι ℂ) (hb : B.PosDef) :
    IsSelfAdjoint (pulseDirection A B) ∧ B = pulseRow (CFC.log A) (pulseDirection A B) := by
  let := NormedAlgebra.restrictScalars ℚ ℂ (Matrix ι ι ℂ)
  let T := (2:ℂ)⁻¹ • CFC.log A
  have ht : IsSelfAdjoint T := by
    change star ((2:ℂ)⁻¹ • CFC.log A) = _
    rw [star_smul,IsSelfAdjoint.log]
    simp [T]
  have hm : exp T * exp (-T) = 1 := by
    rw [← exp_add_of_commute (Commute.refl T).neg_right,add_neg_cancel,exp_zero]
  have hp := hb.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit (isUnit_exp (-T)))
  rw [show (exp (-T))ᴴ = exp (-T) from ht.neg.exp] at hp
  refine ⟨IsSelfAdjoint.log,?_⟩
  change B = exp T * exp (CFC.log (exp (-T) * B * exp (-T))) * exp T
  rw [CFC.exp_log _ hp.isStrictlyPositive,← mul_assoc,← mul_assoc,hm,one_mul,
    mul_assoc,mul_eq_one_comm.mp hm,mul_one]

theorem pulse_anchor (ha : A.PosDef) : A = pulseRow (CFC.log A) 0 := by
  let := NormedAlgebra.restrictScalars ℚ ℂ (Matrix ι ι ℂ)
  rw [pulseRow,exp_zero,mul_one,← exp_add_of_commute (Commute.refl _),← add_smul,
    show (2:ℂ)⁻¹ + 2⁻¹ = 1 by norm_num,one_smul,CFC.exp_log _ ha.isStrictlyPositive]

theorem pulse_canonical (ha : A.PosDef) (hb : B.PosDef) :
    IsSelfAdjoint (pulseDirection A B) ∧ B = pulseRow (CFC.log A) (pulseDirection A B) ∧
    (pulseDirection A B = 0 ↔ B = A) := by
  obtain ⟨hs,hr⟩ := pulse_canonical_at A hb
  refine ⟨hs,hr,?_,?_⟩
  · intro h
    rw [h] at hr
    exact hr.trans (pulse_anchor ha).symm
  · intro h
    exact pulse_direction_unique (IsSelfAdjoint.zero _) (h.trans (pulse_anchor ha))

end QuantumCommon
