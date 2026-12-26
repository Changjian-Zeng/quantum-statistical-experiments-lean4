import QuantumCommon.PulseRecoverFamilyRight
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.LinearAlgebra.UnitaryGroup

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory NormedSpace
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker

variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype τ] [DecidableEq τ]

def pulseAux (D : Matrix τ τ ℂ) (C : ℂ → Matrix τ τ ℂ) (t : ℝ) :=
  pulseNormalize D (C (t*Complex.I)) (t*Complex.I)

variable {D : Matrix τ τ ℂ} {C : ℂ → Matrix τ τ ℂ}

theorem pulse_aux_gauge (h₀ : C 0 = 1) (hc : HasDerivAt C ((2:ℂ)⁻¹ • D) 0)
    (hu : ∀ t : ℝ, star (C (t*Complex.I)) * C (t*Complex.I) = 1) :
    star D = D ∧ pulseAux D C 0 = 1 ∧ HasDerivAt (pulseAux D C) 0 0 ∧
      ∀ t, pulseAux D C t ∈ unitaryGroup τ ℂ := by
  have he : HasDerivAt (fun t : ℝ => (t:ℂ)*Complex.I) Complex.I 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const Complex.I
  have hw : HasDerivAt (fun t : ℝ => C ((t:ℂ)*Complex.I)) ((Complex.I/2) • D) 0 := by
    simpa only [Function.comp_def,smul_smul,div_eq_mul_inv] using
      hc.scomp_of_eq (0:ℝ) he (by simp)
  have hd : star D = D := by
    have h := hw.star.mul hw
    have ho : (fun t : ℝ => star (C (t*Complex.I))) * (fun t : ℝ => C (t*Complex.I)) =
        fun _ => 1 := funext hu
    rw [ho,Complex.ofReal_zero,zero_mul,h₀,star_one,mul_one,one_mul] at h
    have hz := h.unique (hasDerivAt_const (0:ℝ) (1 : Matrix τ τ ℂ))
    have hs := eq_neg_of_add_eq_zero_left hz
    rw [star_smul,show star (Complex.I/2) = -(Complex.I/2) by simp [neg_div],
      neg_smul,neg_inj] at hs
    exact smul_right_injective _ (div_ne_zero Complex.I_ne_zero (by norm_num : (2:ℂ) ≠ 0)) hs
  refine ⟨hd,by simp [pulseAux,pulseNormalize,h₀,exp_zero],?_,?_⟩
  · have hf : HasDerivAt (fun z : ℂ => exp (-(z/2) • D)) (-(2:ℂ)⁻¹ • D) 0 := by
      have hg : (fun z : ℂ => exp (-(z/2) • D)) =
          fun z : ℂ => exp (z • (-(2:ℂ)⁻¹ • D)) := by
        funext z
        rw [smul_smul,mul_neg,div_eq_mul_inv]
      rw [hg]
      simpa only [zero_smul,exp_zero,one_mul] using hasDerivAt_exp_smul_const
        (-(2:ℂ)⁻¹ • D) (0:ℂ)
    have h := hc.mul hf
    rw [h₀,zero_div,neg_zero,zero_smul,exp_zero,mul_one,one_mul,neg_smul,add_neg_cancel] at h
    have hj := h.scomp_of_eq (0:ℝ) he (by simp)
    rw [smul_zero] at hj
    exact hj
  · intro t
    let := NormedAlgebra.restrictScalars ℚ ℂ (Matrix τ τ ℂ)
    have h : star (pulseAux D C t) * pulseAux D C t = 1 := by
      rw [pulseAux,pulseNormalize,star_mul,mul_assoc,← mul_assoc (star (C _)),hu,one_mul,
        star_exp,star_smul,hd,show star (-((t:ℂ)*Complex.I/2)) = (t:ℂ)*Complex.I/2 by simp [neg_div],
        neg_smul,← exp_add_of_commute (Commute.refl _).neg_right,add_neg_cancel,exp_zero]
    exact ⟨h,mul_eq_one_comm.mp h⟩

end QuantumCommon
