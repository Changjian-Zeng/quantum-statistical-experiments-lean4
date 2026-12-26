import QuantumCommon.GapRange
import QuantumCommon.GapNormalize
import QuantumCommon.GapSpectrum
import QuantumCommon.GapOne

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

open Real
open scoped Classical

theorem branch_rows_exist {E F : Type} [Fintype E] [Fintype F] [DecidableEq F]
    (K : Matrix E F ℂ) {P Q : Matrix F F ℂ} (hp : P.PosDef) (hq : Q.PosDef) :
    ∃ b : ℕ, ∃ (V : Matrix E (Fin b) ℂ) (p l : Fin b → ℝ),
      branchRows K P Q V p l := by
  obtain ⟨b,T,R,hT,hK,hR⟩ := gap_range K
  obtain ⟨U,a,hu,ha,h0,h1⟩ := gap_spectrum (hR P hp) (hR Q hq)
  have hi := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have ht : U⁻¹ * Tᴴ * (T * U) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Tᴴ,hT, Matrix.one_mul,Matrix.nonsing_inv_mul _ hi]
  obtain ⟨V,L,p,l,hL,hv,hw,hc,hA,hB⟩ := gap_normalize ht ha
  refine ⟨b,V,p,l,⟨L,hL⟩,hv,hw,?_,?_,?_⟩
  · intro x
    obtain ⟨y,hy⟩ := hc (U⁻¹ *ᵥ (R *ᵥ x))
    refine ⟨y, hy.trans ?_⟩
    rw [hK,← mulVec_mulVec, mulVec_mulVec _ U U⁻¹, Matrix.mul_nonsing_inv _ hi,
      Matrix.one_mulVec, Matrix.mulVec_mulVec]
  · rw [← hA,hK,conjTranspose_mul,conjTranspose_mul]
    have h := congrArg (fun X => T * X * Tᴴ) h0
    simpa only [Matrix.mul_assoc] using h
  · rw [← hB,hK,conjTranspose_mul,conjTranspose_mul]
    have h := congrArg (fun X => T * X * Tᴴ) h1
    simpa only [Matrix.mul_assoc] using h

end QuantumCommon
