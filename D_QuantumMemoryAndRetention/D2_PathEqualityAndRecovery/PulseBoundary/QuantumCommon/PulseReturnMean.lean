import QuantumCommon.PulseReturnCanonical
import Power

noncomputable section
namespace QuantumCommon
open Matrix NormedSpace QCert
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}

def pulseMean (A B : Matrix ι ι ℂ) (r : ℝ) :=
  mpow A (1/2) * mpow (mpow A (-1/2) * B * mpow A (-1/2)) r * mpow A (1/2)

theorem pulse_real_power (ha : A.PosDef) (r : ℝ) :
    mpow A r = exp (r • CFC.log A) := by
  have hp := ha.isStrictlyPositive
  have hc : ContinuousOn Real.log (spectrum ℝ A) :=
    Real.continuousOn_log.mono fun x hx => (hp.spectrum_pos hx).ne'
  have he : IsSelfAdjoint (r • CFC.log A) := by
    rw [IsSelfAdjoint,star_smul,star_trivial,IsSelfAdjoint.log]
  rw [← CFC.real_exp_eq_normedSpace_exp he,CFC.log,← cfc_const_mul r Real.log A hc,
    ← cfc_comp Real.exp (fun x => r * Real.log x) A hp.isSelfAdjoint
      Real.continuous_exp.continuousOn (continuousOn_const.mul hc)]
  apply cfc_congr
  intro x hx
  change x ^ r = Real.exp (r * Real.log x)
  rw [Real.rpow_def_of_pos (hp.spectrum_pos hx),mul_comm]

theorem pulse_mean (ha : A.PosDef) (hb : B.PosDef) (r : ℝ) :
    pulseMean A B r = pulseRow (CFC.log A) (r • pulseDirection A B) := by
  have hn := mpow_posDef ha (-1/2)
  have hp := hb.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hn.isUnit)
  rw [hn.1.eq] at hp
  have h₁ : mpow A (1/2) = exp ((2:ℂ)⁻¹ • CFC.log A) := by
    rw [pulse_real_power ha,← Complex.coe_smul]
    norm_num
  have h₂ : mpow A (-1/2) = exp (-((2:ℂ)⁻¹ • CFC.log A)) := by
    rw [pulse_real_power ha,← Complex.coe_smul]
    norm_num
  rw [pulseMean,pulse_real_power hp,h₁,h₂]
  rfl

end QuantumCommon
