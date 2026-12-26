import QuantumCommon.JdGramPower

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1400000

open QCert

variable {D H P : Type} [Fintype D] [Fintype H] [Fintype P] [DecidableEq D]
  [DecidableEq H] [DecidableEq P]

omit [Fintype D] [DecidableEq P] in
theorem jdGram_cut_adjoint (J : Matrix D P ℂ) : (jdGramCut J)ᴴ = jdGramCut J := by
  simp [jdGramCut]

theorem jdGram_cut_size {J : Matrix D P ℂ} (hj : Jᴴ * J = 1) (x : D → ℂ) :
    jdGramSize (jdGramCut J *ᵥ x) ≤ jdGramSize x := by
  have he := jdGram_size_sq (jdGramCut J *ᵥ x)
  rw [← jdGram_pull, jdGram_cut_adjoint, jdGram_cut_sq hj, jdGramCut, sub_mulVec,
    one_mulVec, dotProduct_sub, Complex.sub_re, jdGram_size_sq] at he
  have hp : (J * Jᴴ).PosSemidef := by
    simpa only [conjTranspose_conjTranspose] using posSemidef_conjTranspose_mul_self Jᴴ
  have h := (Complex.nonneg_iff.mp (hp.dotProduct_mulVec_nonneg x)).1
  rw [jdGramCut, sub_mulVec, one_mulVec]
  nlinarith [jdGram_size_nonneg x]

omit [DecidableEq H] in
theorem jdGram_kernel {ρ : ℝ} (hr : 0 ≤ ρ) {M : Sq D} {C : Matrix H D ℂ}
    (h : (((ρ^2:ℝ):ℂ) • (1 : Sq D) + ((1-ρ^2:ℝ):ℂ) • M - Cᴴ*C).PosSemidef)
    (x : D → ℂ) (hx : M *ᵥ x = 0) :
    jdGramSize (C *ᵥ x) ≤ ρ * jdGramSize x := by
  have e := (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg x)).1
  rw [sub_mulVec, add_mulVec, smul_mulVec, smul_mulVec, hx, smul_zero, add_zero,
    one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, jdGram_pull, Complex.sub_re,
    Complex.re_ofReal_mul, jdGram_size_sq, jdGram_size_sq] at e
  nlinarith [mul_nonneg hr (jdGram_size_nonneg x)]

omit [DecidableEq H] in
theorem jdGram_word_bound {R X : Sq D} {ρ : ℝ} (hr : 0 ≤ ρ)
    (hp : R.PosSemidef) (hu : (1-R).PosSemidef)
    (hx : X.PosSemidef) (hv : (1-X).PosSemidef)
    (ha : (((ρ^2:ℝ):ℂ) • (1 : Sq D) + ((1-ρ^2:ℝ):ℂ) • R - X).PosSemidef)
    (n : ℕ) (J : Matrix (Fin n → D) P ℂ) (C : Matrix H (Fin n → D) ℂ)
    (hj : Jᴴ * J = 1) (he : J * Jᴴ = tensorPowerMat R n)
    (hc : Cᴴ*C = tensorPowerMat X n) (x : (Fin n → D) → ℂ) :
    jdGramSize ((C * jdGramCut J) *ᵥ x) ≤ ρ * jdGramSize x := by
  have h := jdGram_power (sq_nonneg ρ) hp hu hx hv ha n
  rw [← he, ← hc] at h
  rw [← mulVec_mulVec]
  refine (jdGram_kernel hr h _ ?_).trans (mul_le_mul_of_nonneg_left (jdGram_cut_size hj x) hr)
  rw [mulVec_mulVec, jdGramCut, Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc, Matrix.mul_assoc J, hj, Matrix.mul_one, sub_self, zero_mulVec]

/-- The same estimate with the second orthogonal cut, as used in the two-row test. -/
theorem jdGram_word_cross {R X : Sq D} {ρ : ℝ} (hr : 0 ≤ ρ)
    (hp : R.PosSemidef) (hu : (1-R).PosSemidef)
    (hx : X.PosSemidef) (hv : (1-X).PosSemidef)
    (ha : (((ρ^2:ℝ):ℂ) • (1 : Sq D) + ((1-ρ^2:ℝ):ℂ) • R - X).PosSemidef)
    (n : ℕ) (J : Matrix (Fin n → D) P ℂ) (C : Matrix H (Fin n → D) ℂ)
    (hj : Jᴴ * J = 1) (he : J * Jᴴ = tensorPowerMat R n)
    (hc : Cᴴ*C = tensorPowerMat X n) (U : Matrix H P ℂ) (hU : Uᴴ * U = 1)
    (x : (Fin n → D) → ℂ) :
    jdGramSize (((jdGramCut U)ᴴ * C * jdGramCut J) *ᵥ x) ≤ ρ * jdGramSize x := by
  rw [jdGram_cut_adjoint, Matrix.mul_assoc, ← mulVec_mulVec]
  exact (jdGram_cut_size hU _).trans (jdGram_word_bound hr hp hu hx hv ha n J C hj he hc x)

end QuantumCommon
