import QuantumCommon.JdGramNorm

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1400000

open QCert

variable {P I K D H : Type} [Fintype D] [Fintype H] [Fintype P] [Fintype K]
    [DecidableEq D] [DecidableEq H] [DecidableEq P]

theorem jdGram_cut_norm {J : Matrix D P ℂ} (hj : Jᴴ * J = 1) (L : Matrix K D ℂ)
    {ξ : ℝ} (hl : ∀ x, jdGramSize ((L * jdGramCut J) *ᵥ x) ≤ ξ * jdGramSize x)
    (x : D → ℂ) :
    jdGramSize (L *ᵥ (jdGramCut J *ᵥ x)) ≤ ξ * jdGramSize (jdGramCut J *ᵥ x) := by
  have h := hl (jdGramCut J *ᵥ x)
  rwa [mulVec_mulVec, Matrix.mul_assoc, jdGram_cut_sq hj, ← mulVec_mulVec] at h

omit [DecidableEq D] [DecidableEq H] in
theorem jdGram_compress (Q : Sq D) (R : Sq H) (C : Matrix D H ℂ) (x : D → ℂ) (y : H → ℂ) :
    star x ⬝ᵥ ((Qᴴ * C * R) *ᵥ y) = star (Q *ᵥ x) ⬝ᵥ (C *ᵥ (R *ᵥ y)) := by
  rw [Matrix.mul_assoc, jdGram_pull, mulVec_mulVec]

theorem jdGram_cut_cross {J : Matrix D P ℂ} {U : Matrix H P ℂ}
    (hj : Jᴴ * J = 1) (hu : Uᴴ * U = 1) (C : Matrix D H ℂ)
    {ρ : ℝ} (hc : ∀ y, jdGramSize (((jdGramCut J)ᴴ * C * jdGramCut U) *ᵥ y)
      ≤ ρ * jdGramSize y) (x : D → ℂ) (y : H → ℂ) :
    ‖star (jdGramCut J *ᵥ x) ⬝ᵥ (C *ᵥ (jdGramCut U *ᵥ y))‖ ≤
      ρ * jdGramSize (jdGramCut J *ᵥ x) * jdGramSize (jdGramCut U *ᵥ y) := by
  have h := (jdGram_cauchy (jdGramCut J *ᵥ x) _).trans
    (mul_le_mul_of_nonneg_left (hc (jdGramCut U *ᵥ y)) (jdGram_size_nonneg _))
  have ee : jdGramCut U *ᵥ (jdGramCut U *ᵥ y) = jdGramCut U *ᵥ y := by
    rw [mulVec_mulVec, jdGram_cut_sq hu]
  rw [jdGram_compress, mulVec_mulVec, jdGram_cut_sq hj, ee] at h
  rwa [mul_comm ρ, mul_assoc]

end QuantumCommon
