import QuantumCommon.PulseWordRegularExp

noncomputable section
namespace QuantumCommon
open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} {Λ : Set ℂ}

theorem pulseRegular.half (hH : star H = H) :
    pulseRegular Λ (fun z : ℂ => NormedSpace.exp ((z/2) • H)) := by
  have he : star ((2:ℂ)⁻¹ • H) = (2:ℂ)⁻¹ • H := by simp [star_smul,hH]
  have h := pulseRegular.exp (Λ:=Λ) he
  simpa only [smul_smul,div_eq_mul_inv] using h

theorem pulseRegular.negHalf (hH : star H = H) :
    pulseRegular Λ (fun z : ℂ => NormedSpace.exp ((-z/2) • H)) := by
  have he : star (-H) = -H := by rw [star_neg,hH]
  simpa only [smul_neg,neg_div,neg_smul] using pulseRegular.half (Λ:=Λ) he

end QuantumCommon
