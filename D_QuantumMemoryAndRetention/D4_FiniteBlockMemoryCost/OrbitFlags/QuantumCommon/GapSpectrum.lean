import QuantumCommon.GapMoment

/-! Simultaneous diagonalization by congruence for two positive definite forms. -/
namespace QuantumCommon
open Matrix
open scoped MatrixOrder ComplexOrder

private theorem gap_factor_unit {B : Type} [Fintype B] [DecidableEq B]
    {A C : Matrix B B ℂ} (h : IsUnit (A * C)) : IsUnit A ∧ IsUnit C := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp h
  rw [Matrix.det_mul] at hd
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
    (fun h0 => hd.ne_zero (by rw [h0, zero_mul]))),
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
    (fun h0 => hd.ne_zero (by rw [h0, mul_zero])))⟩

/-- The same invertible synthesis matrix represents both forms. No
normalization or restriction on eigenvalue multiplicity is required. -/
theorem gap_spectrum {B : Type} [Fintype B] [DecidableEq B] {P Q : Matrix B B ℂ}
    (hp : P.PosDef) (hq : Q.PosDef) :
    ∃ (U : Matrix B B ℂ) (a : B → ℝ), IsUnit U ∧ (∀ b, 0 < a b) ∧
      P = U * Uᴴ ∧ Q = U * diagonal (fun b => (a b : ℂ)) * Uᴴ := by
  obtain ⟨A, ha⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.posSemidef.nonneg
  rw [Matrix.star_eq_conjTranspose] at ha
  have hu : IsUnit (Aᴴ * A) := ha ▸ hp.isUnit
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp (gap_factor_unit hu).2
  have h1 := Matrix.mul_nonsing_inv A hd
  have h2 := Matrix.nonsing_inv_mul A hd
  have hi : Function.Injective (A⁻¹).mulVec := by
    intro x y he
    have ht := congrArg (fun v => A *ᵥ v) he
    simpa only [mulVec_mulVec, h1, one_mulVec] using ht
  let R := (A⁻¹)ᴴ * Q * A⁻¹
  have hr : R.PosDef := hq.conjTranspose_mul_mul_same hi
  let V := hr.isHermitian.eigenvectorUnitary.val
  let a := hr.isHermitian.eigenvalues
  have hv : V * Vᴴ = 1 := hr.isHermitian.eigenvectorUnitary.property.2
  have hv' : Vᴴ * V = 1 := hr.isHermitian.eigenvectorUnitary.property.1
  have hvu : IsUnit V := ⟨⟨V, Vᴴ, hv, hv'⟩, rfl⟩
  have hs : R = V * diagonal (fun b => (a b : ℂ)) * Vᴴ := hr.isHermitian.spectral_theorem
  refine ⟨Aᴴ * V, a, (gap_factor_unit hu).1.mul hvu, hr.eigenvalues_pos, ?_, ?_⟩
  · rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc Aᴴ,
      ← Matrix.mul_assoc V, hv, Matrix.one_mul, ha]
  · have he : Aᴴ * R * A = Q := by
      unfold R
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.conjTranspose_mul,
        h2, conjTranspose_one, Matrix.one_mul, Matrix.mul_assoc, h2, Matrix.mul_one]
    calc
      Q = Aᴴ * R * A := he.symm
      _ = _ := by
        rw [hs]
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

end QuantumCommon
