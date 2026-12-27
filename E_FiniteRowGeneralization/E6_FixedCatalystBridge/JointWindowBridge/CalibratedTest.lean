import Calibration
import FiniteProbes
noncomputable section
namespace LieMemory
open Matrix MeasureTheory BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker

variable {d n m e : ℕ} {A D q δ C : ℝ}
  {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  {B : ℝ → Coordinates (2*e) → Space d} {x₀ : Coordinates (2*e)}

omit [DecidableEq α] in
theorem tensor_reference {ρ : Space d} {ω : Matrix α α ℂ}
    (hρ : IsFaithfulState ρ) (hω : IsFaithfulState ω) :
    IsFaithfulState (tensorPowerMat ρ m ⊗ₖ ω) := by
  have h := tensorPowerMat_isFaithfulState hρ m
  exact ⟨h.1.kronecker hω.1,by rw [trace_kronecker,h.2,hω.2,mul_one]⟩

theorem Reconstruction.independent_word {Φ : CPTPMap ι (Word d m)}
    {S : Rotation Φ n m e B x₀ δ A D q} (R : Reconstruction S)
    (read : ∀ w, S.test.measurement (R.code w) = wordEffect R.N w)
    {ρ : Space d} {H : Sample e → Space d}
    {Y : Sample e → Matrix (Word d m) (Word d m) ℂ}
    (hρ : IsFaithfulState ρ)
    (orbit : ∀ᵐ z ∂S.law, H z * ρ * (H z)ᴴ = B z.1 z.2)
    (fix : ∀ᵐ z ∂S.law,
      Y z * tensorPowerMat ρ m * (Y z)ᴴ = tensorPowerMat ρ m)
    (factor : ∀ᵐ z ∂S.law, S.U z = tensorPowerMat (H z) m * Y z)
    (hm : 0 < m) (hC : 0 ≤ C) (meas : StronglyMeasurable S.U)
    (entropy : traceEntropy S.image (tensorPowerMat ρ m) ≤ C * (((n-m:ℕ):ℝ)+1))
    (scale : 2 * (16 * (C + 1) + |Real.log (2 * (R.k:ℝ))|) *
      (((n-m:ℕ):ℝ)+1) * (decodeSize R.F + 1)^2 ≤ m * S.test.radius^2)
    (low : (∫ z, S.loss z ∂S.law) ≤ 1/16) : S.Accurate :=
  R.trace_accurate hm hC meas (tensorPowerMat_isFaithfulState hρ m)
    (R.calibrate_word read orbit fix factor) entropy scale low

theorem Reconstruction.independent_assisted {Φ : CPTPMap ι (Word d m × α)}
    {S : Rotation Φ n m e B x₀ δ A D q} (R : Reconstruction S)
    (read : ∀ w, S.test.measurement (R.code w) = wordEffect R.N w ⊗ₖ (1 : Matrix α α ℂ))
    {ρ : Space d} {H : Sample e → Space d} {ω : Matrix α α ℂ}
    {V : Sample e → Matrix α α ℂ}
    {Y : Sample e → Matrix (Word d m × α) (Word d m × α) ℂ}
    (hρ : IsFaithfulState ρ) (hω : IsFaithfulState ω) (unit : ∀ᵐ z ∂S.law, (V z)ᴴ * V z = 1)
    (orbit : ∀ᵐ z ∂S.law, H z * ρ * (H z)ᴴ = B z.1 z.2)
    (fix : ∀ᵐ z ∂S.law, Y z * (tensorPowerMat ρ m ⊗ₖ ω) * (Y z)ᴴ = tensorPowerMat ρ m ⊗ₖ ω)
    (factor : ∀ᵐ z ∂S.law, S.U z = (tensorPowerMat (H z) m ⊗ₖ V z) * Y z)
    (hm : 0 < m) (hC : 0 ≤ C) (meas : StronglyMeasurable S.U)
    (entropy : traceEntropy S.image (tensorPowerMat ρ m ⊗ₖ ω) ≤ C * (((n-m:ℕ):ℝ)+1))
    (scale : 2 * (16 * (C + 1) + |Real.log (2 * (R.k:ℝ))|) *
      (((n-m:ℕ):ℝ)+1) * (decodeSize R.F + 1)^2 ≤ m * S.test.radius^2)
    (low : (∫ z, S.loss z ∂S.law) ≤ 1/16) : S.Accurate :=
  R.trace_accurate hm hC meas (tensor_reference hρ hω)
    (R.calibrate_assisted read hω.isQuantumState unit orbit fix factor) entropy scale low

end LieMemory
