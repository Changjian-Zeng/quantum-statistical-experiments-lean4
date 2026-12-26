import QuantumCommon.JdGramRay

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1400000

variable {F H τ : Type} {δ : τ → Type}

theorem jdGram_factor [Fintype F] [Fintype τ] [∀ i, Fintype (δ i)]
    [DecidableEq (Σ i, δ i)] (z : τ → F → ℂ) (G : Matrix (Σ i, δ i) (Σ i, δ i) ℂ) :
    (∃ B : Matrix (Σ i, δ i) (Σ i, δ i) ℂ, B.PosSemidef ∧
      ∀ x y, (star (z x.1) ⬝ᵥ z y.1) * B x y = G x y) ↔
    ∃ W : Matrix (Σ i, δ i) (Σ i, δ i) ℂ,
      (∑ b, (jdGramLoss z W b)ᴴ * jdGramLoss z W b) = G := by
  constructor
  · rintro ⟨B,hB,hg⟩
    refine ⟨(CFC.sqrt B)ᴴ, ?_⟩
    ext x y : 1
    rw [jdGram_loss, conjTranspose_conjTranspose, QuantumErasure.prep_factor hB, hg]
  · rintro ⟨W,rfl⟩
    exact ⟨Wᴴ * W, posSemidef_conjTranspose_mul_self W, fun x y => (jdGram_loss z W x y).symm⟩

theorem jdGram_necessary [Fintype F] [Fintype H]
    (z : τ → F → ℂ) (G : Matrix (Σ i, δ i) (Σ i, δ i) ℂ)
    (W : Matrix H (Σ i, δ i) ℂ)
    (hg : (∑ b, (jdGramLoss z W b)ᴴ * jdGramLoss z W b) = G) :
    ∃ B : Matrix (Σ i, δ i) (Σ i, δ i) ℂ, B.PosSemidef ∧
      ∀ x y, (star (z x.1) ⬝ᵥ z y.1) * B x y = G x y := by
  refine ⟨Wᴴ * W, posSemidef_conjTranspose_mul_self W, fun x y => ?_⟩
  rw [← jdGram_loss, hg]

end QuantumCommon
