import BridgeAudit

noncomputable section

namespace WordFixed

open Matrix QuantumCommon QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {Z : Sq I} {X : Sq O}

theorem spectrum_support {M : Type} [Fintype M] {v : M → ℝ} {S : M → Sq I}
    (h : AtSpectrum Z v S) : (∑ j, S j) = binFlagProj Z := by
  symm
  apply binFlagProj_unique h.sumH h.support
  refine ⟨∑ j, ((v j : ℂ)⁻¹) • S j, ?_⟩
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_smul, h.eig, inv_smul_smul₀ (show (v j : ℂ) ≠ 0 by
    exact_mod_cast (h.pos j).ne')]

theorem support_pull {V : Matrix I O ℂ} {m : ℝ} (hz : Z.IsHermitian) (hx : X.IsHermitian)
    (hm : 0 < m) (he : Z * V = (m : ℂ) • (V * X)) :
    binFlagProj Z * V = V * binFlagProj X := by
  have hvx : binFlagProj Z * (V * X) = V * X := by
    apply smul_right_injective _ (show (m : ℂ) ≠ 0 by exact_mod_cast hm.ne')
    dsimp only
    rw [← Matrix.mul_smul, ← he, ← Matrix.mul_assoc, binFlagProj_fix]
  have hvz : binFlagProj X * (Vᴴ * Z) = Vᴴ * Z := by
    have adj : Vᴴ * Z = (m : ℂ) • (X * Vᴴ) := by
      simpa [conjTranspose_smul, hz.eq, hx.eq] using congrArg Matrix.conjTranspose he
    rw [adj, Matrix.mul_smul, ← Matrix.mul_assoc, binFlagProj_fix]
  have l : binFlagProj Z * V * binFlagProj X = V * binFlagProj X := by
    obtain ⟨R, hr⟩ := binFlagProj_factor X
    rw [hr, ← Matrix.mul_assoc, ← Matrix.mul_assoc V X, Matrix.mul_assoc (binFlagProj Z) V X, hvx]
  have r : binFlagProj X * Vᴴ * binFlagProj Z = Vᴴ * binFlagProj Z := by
    obtain ⟨R, hr⟩ := binFlagProj_factor Z
    rw [hr, ← Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ Z, Matrix.mul_assoc (binFlagProj X) Vᴴ Z, hvz]
  have r' : binFlagProj Z * V * binFlagProj X = binFlagProj Z * V := by
    simpa [conjTranspose_mul, (binFlagProj_effect Z).1.1.eq, (binFlagProj_effect X).1.1.eq,
      Matrix.mul_assoc] using congrArg Matrix.conjTranspose r
  exact r'.symm.trans l

end WordFixed

#print axioms WordFixed.spectrum_support
#print axioms WordFixed.support_pull
