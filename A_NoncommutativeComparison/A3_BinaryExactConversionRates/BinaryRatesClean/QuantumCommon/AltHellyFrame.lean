import QuantumCommon.AltHellyScalePower

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}

theorem altFrame_support (u : WinFace X) : binFlagProj (X 0) = u.U * u.Uᴴ := by
  apply binFlagProj_unique (by rw [IsHermitian,conjTranspose_mul,conjTranspose_conjTranspose])
    (u.fixed 0)
  have he : u.U * u.weak = X 0 * u.U := by
    rw [WinFace.weak,← Matrix.mul_assoc,← Matrix.mul_assoc,u.fixed]
  refine ⟨u.U * u.weak⁻¹ * u.Uᴴ,?_⟩
  have hu : IsUnit u.weak := u.weakPos.isUnit
  rw [← Matrix.mul_assoc (X 0),← Matrix.mul_assoc (X 0),← he,Matrix.mul_assoc u.U u.weak,
    Matrix.mul_nonsing_inv _ (u.weak.isUnit_iff_isUnit_det.mp hu),Matrix.mul_one]

/-- Extremal eigenvalues in the compressed coordinates control the original
    matrix relative to its support projection. -/
theorem altFrame_bounds (hx : (X 0).IsHermitian) (u : WinFace X) :
    (X 0 - (altMinimum u : ℂ) • binFlagProj (X 0)).PosSemidef ∧
    ((altMaximum u : ℂ) • binFlagProj (X 0) - X 0).PosSemidef := by
  let V : Sq u.H := u.weakPos.1.eigenvectorUnitary
  let J := Vᴴ * u.Uᴴ
  have hv : V * Vᴴ = 1 := Unitary.coe_mul_star_self _
  have he : u.weak = V * realDiag u.weakPos.1.eigenvalues * Vᴴ := spec_eq u.weakPos.1
  have hs : binEval (binEffects J) u.weakPos.1.eigenvalues = X 0 := by
    have hfix := congrArg Matrix.conjTranspose (u.fixed 0)
    rw [conjTranspose_mul,hx.eq,conjTranspose_mul,conjTranspose_conjTranspose] at hfix
    unfold J
    rw [binEffects_eval,conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_conjTranspose]
    calc
      _ = u.U * u.weak * u.Uᴴ := by rw [he]; simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [WinFace.weak,← Matrix.mul_assoc,← Matrix.mul_assoc,u.fixed,Matrix.mul_assoc,hfix]
  have ht (a : ℝ) : binEval (binEffects J) (fun _ => a) = (a : ℂ) • binFlagProj (X 0) := by
    unfold J
    rw [binEval,← Finset.smul_sum,binEffects_sum,conjTranspose_mul,conjTranspose_conjTranspose,
      conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc V,hv,Matrix.one_mul,
      altFrame_support u]
    ext i j : 1
    simp [Complex.real_smul]
  rw [← ht, ← ht, ← hs]
  exact ⟨binEval_mono (binEffects_psd J) (altMinimum_le u),
    binEval_mono (binEffects_psd J) (le_altMaximum u)⟩

end QuantumCommon
