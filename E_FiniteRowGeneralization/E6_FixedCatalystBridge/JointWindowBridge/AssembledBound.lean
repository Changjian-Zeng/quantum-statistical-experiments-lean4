import WordAssembly

noncomputable section
namespace LieMemory
open MeasureTheory Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.Frobenius
variable {d n m e k r : ℕ} {A D q δ C c Δ : ℝ}
  {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  {B : ℝ → Coordinates (2*e) → Space d} {x₀ : Coordinates (2*e)}
  {J : SampleRegion n m e B x₀ δ A D q} {N : ReadoutData d k}

theorem assembled_word {Φ : CPTPMap ι (Word d m)} {L : Motion Φ e}
    (P : StripControl J L Δ) (scale : ResolutionScale J N C c)
    {ρ : Space d} {H : Sample e → Space d}
    {Y : Sample e → Matrix (Word d m) (Word d m) ℂ}
    (hρ : IsFaithfulState ρ)
    (orbit : ∀ᵐ z ∂J.ν.prod J.μ, H z * ρ * (H z)ᴴ = B z.1 z.2)
    (fix : ∀ᵐ z ∂J.ν.prod J.μ,
      Y z * tensorPowerMat ρ m * (Y z)ᴴ = tensorPowerMat ρ m)
    (factor : ∀ᵐ z ∂J.ν.prod J.μ, L.U z = tensorPowerMat (H z) m * Y z)
    (entropy : traceEntropy (Φ.apply L.R) (tensorPowerMat ρ m) ≤ C * (((n-m:ℕ):ℝ)+1))
    (hr : ∀ j, (Φ.kraus j).rank ≤ r) :
    (m:ℝ)^e ≤ 4 * (D * (4*A/(c*q))^(2*e)) * (((n-m:ℕ):ℝ)+1)^(3*e) * r := by
  let M := N.single m
  have cal := (J.recover N M L).calibrate_word (J.labels N M L) orbit fix factor
  exact assemble_rank N M P scale (tensorPowerMat_isFaithfulState hρ m) cal entropy hr

theorem assembled_assisted {Φ : CPTPMap ι (Word d m × α)} {L : Motion Φ e}
    (P : StripControl J L Δ) (scale : ResolutionScale J N C c)
    {ρ : Space d} {H : Sample e → Space d} {ω : Matrix α α ℂ}
    {V : Sample e → Matrix α α ℂ}
    {Y : Sample e → Matrix (Word d m × α) (Word d m × α) ℂ}
    (hρ : IsFaithfulState ρ) (hω : IsFaithfulState ω)
    (unit : ∀ᵐ z ∂J.ν.prod J.μ, (V z)ᴴ * V z = 1)
    (orbit : ∀ᵐ z ∂J.ν.prod J.μ, H z * ρ * (H z)ᴴ = B z.1 z.2)
    (fix : ∀ᵐ z ∂J.ν.prod J.μ,
      Y z * (tensorPowerMat ρ m ⊗ₖ ω) * (Y z)ᴴ = tensorPowerMat ρ m ⊗ₖ ω)
    (factor : ∀ᵐ z ∂J.ν.prod J.μ, L.U z = (tensorPowerMat (H z) m ⊗ₖ V z) * Y z)
    (entropy : traceEntropy (Φ.apply L.R) (tensorPowerMat ρ m ⊗ₖ ω) ≤ C * (((n-m:ℕ):ℝ)+1))
    (hr : ∀ j, (Φ.kraus j).rank ≤ r) :
    (m:ℝ)^e ≤ 4 * (D * (4*A/(c*q))^(2*e)) * (((n-m:ℕ):ℝ)+1)^(3*e) * r := by
  let M := N.assisted m α
  have cal := (J.recover N M L).calibrate_assisted (J.labels N M L)
    hω.isQuantumState unit orbit fix factor
  exact assemble_rank N M P scale (tensor_reference hρ hω) cal entropy hr

end LieMemory
