import QuantumCommon.BinSeparateDual
import QuantumCommon.BinRowDual

noncomputable section
open Matrix Finset
open scoped ComplexOrder
namespace QuantumCommon

variable {H G W : Type} [Fintype H] [Fintype G] [Fintype W]
  [DecidableEq H] [DecidableEq G] [DecidableEq W]
  {A : Matrix H H ℂ} {B : Matrix G G ℂ}
  {J : Matrix H W ℂ} {V : Matrix G W ℂ}

/-- Simultaneous interpolation, including singular positive semidefinite inputs.
The prescribed values need not themselves be an isometry. -/
theorem binInterpolation (hA : A.PosSemidef) (hB : B.PosSemidef) (hJ : Jᴴ * J = 1) :
    (∀ t : ℝ, 0 < t → (Jᴴ * (A + t • (1 : Matrix H H ℂ))⁻¹ * J -
      Vᴴ * (B + t • (1 : Matrix G G ℂ))⁻¹ * V).PosSemidef) ↔
    ∃ K : Matrix G H ℂ, K * J = V ∧ (1 - K * Kᴴ).PosSemidef ∧
      (B - K * A * Kᴴ).PosSemidef := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨P,Q,hP,hQ,hlt⟩ := binSeparate hA hB hJ hn
    obtain ⟨K,hK,hcost⟩ := binRow_dual hA hB hJ h hP hQ
    exact (hlt K hK).not_ge hcost
  · rintro ⟨K,hK,hc,hd⟩ t ht
    apply (binRow_iff (PosDef.posSemidef_add hA (PosDef.one.smul ht))
      (PosDef.posSemidef_add hB (PosDef.one.smul ht)) hJ).mpr
    refine ⟨K,hK,?_⟩
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    have r := hd.add (hc.smul ht.le)
    rw [smul_sub] at r
    convert r using 1
    abel

end QuantumCommon
