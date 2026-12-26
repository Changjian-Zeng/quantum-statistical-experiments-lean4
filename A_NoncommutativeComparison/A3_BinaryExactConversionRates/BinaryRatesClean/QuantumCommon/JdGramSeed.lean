import QuantumCommon.JdGramWord

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1400000

open QCert

variable {D H P : Type} [Fintype D] [Fintype H] [Fintype P] [DecidableEq D]
  [DecidableEq H] [DecidableEq P]

omit [DecidableEq H] in
theorem jdGram_operator (C : Matrix H D ℂ) {ρ : ℝ}
    (hc : ∀ x, jdGramSize (C *ᵥ x) ≤ ρ * jdGramSize x) :
    (((ρ^2:ℝ):ℂ) • (1 : Sq D) - Cᴴ * C).PosSemidef := by
  have hh := ((PosSemidef.one : (1 : Sq D).PosSemidef).smul
    (show (0 : ℂ) ≤ ((ρ^2:ℝ):ℂ) by exact_mod_cast sq_nonneg ρ)).isHermitian.sub
    (posSemidef_conjTranspose_mul_self C).isHermitian
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hh, fun x =>
    Complex.nonneg_iff.mpr ⟨?_, (hh.im_star_dotProduct_mulVec_self x).symm⟩⟩
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re, dotProduct_smul,
    smul_eq_mul, Complex.re_ofReal_mul, jdGram_pull, jdGram_size_sq, jdGram_size_sq]
  nlinarith [pow_le_pow_left₀ (jdGram_size_nonneg _) (hc x) 2]

omit [DecidableEq H] in
theorem jdGram_seed {ρ : ℝ} (hr : 0 ≤ ρ) (hu : ρ ≤ 1)
    (C : Matrix H D ℂ) (J : Matrix D P ℂ) (hj : Jᴴ * J = 1)
    (he : Cᴴ * C * J = J)
    (hc : ∀ x, jdGramSize ((C * jdGramCut J) *ᵥ x) ≤ ρ * jdGramSize x) :
    (((ρ^2:ℝ):ℂ) • (1 : Sq D) + ((1-ρ^2:ℝ):ℂ) • (J * Jᴴ) - Cᴴ*C).PosSemidef := by
  let R := ((ρ^2:ℝ):ℂ) • (1 : Sq D) - Cᴴ * C
  let T := ((ρ^2:ℝ):ℂ) • (1 : Sq D) + ((1-ρ^2:ℝ):ℂ) • (J * Jᴴ) - Cᴴ*C
  have hi := ((PosSemidef.one : (1 : Sq D).PosSemidef).smul
    (show (0 : ℂ) ≤ ((ρ^2:ℝ):ℂ) by exact_mod_cast sq_nonneg ρ)).isHermitian
  have hp : (J * Jᴴ).PosSemidef := by
    simpa only [conjTranspose_conjTranspose] using posSemidef_conjTranspose_mul_self Jᴴ
  have hu' := (hp.smul (show (0 : ℂ) ≤ ((1-ρ^2:ℝ):ℂ) by
    exact_mod_cast (show 0 ≤ 1-ρ^2 by nlinarith))).isHermitian
  have hR : R.IsHermitian := hi.sub (posSemidef_conjTranspose_mul_self C).isHermitian
  have hT : T.IsHermitian := (hi.add hu').sub (posSemidef_conjTranspose_mul_self C).isHermitian
  have h : R * jdGramCut J = T := by
    unfold R T jdGramCut
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc _ J, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.one_mul, he, Matrix.sub_mul, Matrix.smul_mul,
      Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    abel
  have h' := congrArg Matrix.conjTranspose h
  rw [conjTranspose_mul, hR.eq, hT.eq] at h'
  have hq : ((jdGramCut J)ᴴ * R * jdGramCut J).PosSemidef := by
    have hs := (jdGram_operator (C * jdGramCut J) hc).conjTranspose_mul_mul_same (jdGramCut J)
    have e (B : Matrix H D ℂ) :
        (jdGramCut J)ᴴ * (Bᴴ * B) * jdGramCut J = (B * jdGramCut J)ᴴ * (B * jdGramCut J) := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [Matrix.mul_sub, Matrix.sub_mul, e, Matrix.mul_assoc C, jdGram_cut_sq hj] at hs
    unfold R
    rw [Matrix.mul_sub, Matrix.sub_mul, e]
    exact hs
  rw [h', ← h, Matrix.mul_assoc, jdGram_cut_sq hj, h] at hq
  exact hq

theorem jdGram_remove_left (C : Matrix H D ℂ) (J : Matrix D P ℂ) (U : Matrix H P ℂ)
    (hj : Jᴴ * J = 1) (he : Cᴴ * U = J) :
    (jdGramCut U)ᴴ * C * jdGramCut J = C * jdGramCut J := by
  have e := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul, conjTranspose_conjTranspose] at e
  rw [jdGram_cut_adjoint, jdGramCut, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc U, e,
    Matrix.sub_mul, Matrix.mul_assoc U, jdGramCut, Matrix.mul_sub Jᴴ, Matrix.mul_one,
    ← Matrix.mul_assoc Jᴴ, hj, Matrix.one_mul, sub_self, Matrix.mul_zero, sub_zero]

end QuantumCommon
