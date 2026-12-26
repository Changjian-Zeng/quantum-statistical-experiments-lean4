import QuantumSpectral.PathSpace

noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {m : ℕ}

/-- The positive square root of the exponentially scaled matrix. -/
def rootAt (d : ℝ) (H : Space m) : Space m :=
  CFC.sqrt ((Real.exp d : ℂ) • H)

theorem root_both {H : Space m} (d : ℝ) (h : H.PosDef) :
    rootAt d H * (rootAt d H)ᴴ = (Real.exp d : ℂ) • H ∧
    (rootAt d H)ᴴ * rootAt d H = (Real.exp d : ℂ) • H ∧
    IsUnit (rootAt d H) := by
  have hp := h.smul (Complex.zero_lt_real.mpr (Real.exp_pos d))
  have hh : (rootAt d H)ᴴ = rootAt d H :=
    (CFC.sqrt_nonneg ((Real.exp d : ℂ) • H)).posSemidef.isHermitian
  rw [hh]
  have he := CFC.sqrt_mul_sqrt_self _ hp.posSemidef.nonneg
  exact ⟨he, he, (CFC.isUnit_sqrt_iff _ hp.posSemidef.nonneg).mpr hp.isUnit⟩

theorem root_compact (d : ℝ) {S : Set (Space m)} (hs : IsCompact S)
    (hp : ∀ H ∈ S, H.PosDef) : IsCompact (rootAt d '' S) := by
  have hc : Continuous (fun H : Space m => (Real.exp d : ℂ) • H) :=
    continuous_id.const_smul (Real.exp d : ℂ)
  refine hs.image_of_continuousOn (CFC.continuousOn_sqrt.comp hc.continuousOn ?_)
  intro H hH
  exact ((hp H hH).smul (Complex.zero_lt_real.mpr (Real.exp_pos d))).posSemidef.nonneg

end QuantumSpectral
