import QuantumCommon.PulseRecoverCenter
import QuantumCommon.CarryTrace

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory NormedSpace
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def pulseRate (H : Matrix ι ι ℂ) := -Real.log (trace (exp H)).re

def pulseState (H : Matrix ι ι ℂ) := (trace (exp H))⁻¹ • exp H

theorem pulse_exp_positive {H : Matrix ι ι ℂ} (hh : star H = H) :
    (exp H).PosDef := by
  let : NormedAlgebra ℚ (Matrix ι ι ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ (Matrix ι ι ℂ)
  have hm : 0 ≤ exp H := IsSelfAdjoint.exp_nonneg hh
  exact (Matrix.nonneg_iff_posSemidef.mp hm).posDef_iff_isUnit.mpr (isUnit_exp H)

theorem pulse_normalized [Nonempty ι] {H : Matrix ι ι ℂ} (hh : star H = H) :
    (pulseState H).PosDef ∧ trace (pulseState H) = 1 ∧ trace (exp H) ≠ 0 := by
  have hp := pulse_exp_positive hh
  have h : 0 < trace (exp H) := Complex.pos_iff.mpr
    ⟨carry_trace_positive hp,(posSemidef_trace_im_zero hp.posSemidef).symm⟩
  refine ⟨hp.smul (inv_pos.mpr h),?_,h.ne'⟩
  rw [pulseState,trace_smul,smul_eq_mul,inv_mul_cancel₀ h.ne']

theorem pulse_same_trace [Nonempty ι] [Nonempty κ] {L : PulseSpace ι κ}
    (hh : star L = L) (he : pulseRate L.1 = pulseRate L.2) :
    trace (exp L.1) = trace (exp L.2) := by
  have hp := pulse_exp_positive (H:=L.1) (congrArg Prod.fst hh)
  have hq := pulse_exp_positive (H:=L.2) (congrArg Prod.snd hh)
  apply Complex.ext
  · unfold pulseRate at he
    have ht := congrArg Real.exp (neg_injective he)
    rwa [Real.exp_log (carry_trace_positive hp),Real.exp_log (carry_trace_positive hq)] at ht
  · rw [posSemidef_trace_im_zero hp.posSemidef,posSemidef_trace_im_zero hq.posSemidef]

end QuantumCommon
