import QuantumCommon.PulseReturnNormalize
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Star

noncomputable section
namespace QuantumCommon
open Matrix NormedSpace Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {Ω : Set ℂ} {A : ℂ → PulseSpace ι κ} {H L : PulseSpace ι κ}

theorem pulse_outer_self (h₀ : A 0 = 1)
    (hA : HasDerivAt A ((2:ℂ)⁻¹ • L) 0)
    (hu : ∀ t : ℝ, star (A (t*Complex.I)) * A (t*Complex.I) = 1) :
    star L = L := by
  have he : HasDerivAt (fun t : ℝ => (t:ℂ)*Complex.I) Complex.I 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const Complex.I
  have hw : HasDerivAt (fun t : ℝ => A ((t:ℂ)*Complex.I)) ((Complex.I/2) • L) 0 := by
    simpa only [Function.comp_def,smul_smul,div_eq_mul_inv] using
      hA.scomp_of_eq (0:ℝ) he (by simp)
  have hd := hw.star.mul hw
  have ho : (fun t : ℝ => star (A (t*Complex.I))) * (fun t : ℝ => A (t*Complex.I)) =
      fun _ => 1 := funext hu
  rw [ho,Complex.ofReal_zero,zero_mul,h₀,star_one,mul_one,one_mul] at hd
  have hz := hd.unique (hasDerivAt_const (0:ℝ) (1 : PulseSpace ι κ))
  have hs := eq_neg_of_add_eq_zero_left hz
  rw [star_smul,show star (Complex.I/2) = -(Complex.I/2) by simp [neg_div],
    neg_smul,neg_inj] at hs
  exact smul_right_injective _ (div_ne_zero Complex.I_ne_zero (by norm_num : (2:ℂ) ≠ 0)) hs

theorem pulse_outer_deriv (H : PulseSpace ι κ)
    (h₀ : A 0 = 1) (hA : HasDerivAt A ((2:ℂ)⁻¹ • L) 0) :
    HasDerivAt (pulseBaseline H A) ((2:ℂ)⁻¹ • (L-H)) 0 := by
  have hf : HasDerivAt (fun z : ℂ => exp (-(z/2) • H)) (-(2:ℂ)⁻¹ • H) 0 := by
    have he : (fun z : ℂ => exp (-(z/2) • H)) =
        fun z : ℂ => exp (z • (-(2:ℂ)⁻¹ • H)) := by
      funext z
      rw [smul_smul,mul_neg,div_eq_mul_inv]
    rw [he]
    simpa only [zero_smul,exp_zero,one_mul] using hasDerivAt_exp_smul_const
      (-(2:ℂ)⁻¹ • H) (0:ℂ)
  have he := hf.mul hA
  rw [h₀,mul_one,zero_div,neg_zero,zero_smul,exp_zero,one_mul,neg_smul,
    add_comm,← sub_eq_add_neg,← smul_sub] at he
  exact he

theorem pulse_outer_unitary (hh : star H = H)
    (hu : ∀ t : ℝ, star (A (t*Complex.I)) * A (t*Complex.I) = 1) (t : ℝ) :
    star (pulseBaseline H A (t*Complex.I)) * pulseBaseline H A (t*Complex.I) = 1 := by
  have hd : exp (-((t:ℂ)*Complex.I/2) • H) = star (pulseRotation H t) := by
    rw [pulse_rotation_adjoint hh,pulseRotation,neg_smul,smul_neg]
  rw [pulseBaseline,hd,star_mul,star_star,mul_assoc,← mul_assoc (pulseRotation H t),
    mul_eq_one_comm.mp (pulse_rotation_star hh t),one_mul,hu]

end QuantumCommon
