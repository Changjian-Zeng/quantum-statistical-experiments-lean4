import QuantumSpectral.LinearPeakFaceBlocks

/-! The prescribed corner alone fixes the unsquared fidelity. -/
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {ρ σ P : Space m} {f : ℝ}

theorem rootFidelity_of_block (hρ : ρ ∈ flatStates m) (hf : 0 ≤ f)
    (hs : Pᴴ = P) (hp : P*CFC.sqrt ρ = CFC.sqrt ρ)
    (hc : P*σ*P = f^2 • ρ) : rootFidelity ρ σ = f := by
  let R := CFC.sqrt ρ
  have hr : Rᴴ = R := (CFC.sqrt_nonneg ρ).posSemidef.isHermitian
  have rr : R*R = ρ := CFC.sqrt_mul_sqrt_self _ hρ.1.nonneg
  have rp : R*P = R := by
    have t := congrArg conjTranspose hp
    rwa [conjTranspose_mul,hr,hs] at t
  have e : R*σ*R = (f • ρ)^2 := by
    calc
      R*σ*R = R*P*σ*(P*R) := by rw [rp,hp]
      _ = R*(P*σ*P)*R := by simp only [Matrix.mul_assoc]
      _ = R*(f^2 • ρ)*R := by rw [hc]
      _ = (f • ρ)^2 := by
        rw [Matrix.mul_smul,Matrix.smul_mul,pow_two (f • ρ),Matrix.smul_mul,
          Matrix.mul_smul,smul_smul,pow_two,← rr]
        simp only [Matrix.mul_assoc]
  unfold rootFidelity
  rw [e,CFC.sqrt_sq _ (hρ.1.smul hf).nonneg,trace_smul,hρ.2,Complex.smul_re,
    Complex.one_re,smul_eq_mul,mul_one]

end QuantumSpectral

#print axioms QuantumSpectral.rootFidelity_of_block
