import WordReadout
noncomputable section
namespace LieMemory
open Matrix MeasureTheory BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker

variable {d n m e : ℕ} {A D q δ : ℝ}
  {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  {B : ℝ → Coordinates (2*e) → Space d} {x₀ : Coordinates (2*e)}

omit [DecidableEq α] in
theorem fixed_conjugation {T Y : Matrix α α ℂ} (X : Matrix α α ℂ)
    (hy : Y * T * Yᴴ = T) :
    X * Y * T * (X * Y)ᴴ = X * T * Xᴴ := by
  rw [conjTranspose_mul,Matrix.mul_assoc X Y T,← Matrix.mul_assoc (X * _),
    Matrix.mul_assoc X (Y * T),hy]

theorem power_conjugation {H ρ : Space d} {Y : Matrix (Word d m) (Word d m) ℂ}
    (hy : Y * tensorPowerMat ρ m * Yᴴ = tensorPowerMat ρ m) :
    tensorPowerMat H m * Y * tensorPowerMat ρ m * (tensorPowerMat H m * Y)ᴴ =
      tensorPowerMat (H * ρ * Hᴴ) m := by
  rw [fixed_conjugation _ hy,tensorPowerMat_conjTranspose,tensorPowerMat_mul,
    tensorPowerMat_mul]

omit [DecidableEq α] in
theorem power_aux_conjugation {H ρ : Space d} {V ω : Matrix α α ℂ}
    {Y : Matrix (Word d m × α) (Word d m × α) ℂ}
    (hy : Y * (tensorPowerMat ρ m ⊗ₖ ω) * Yᴴ = tensorPowerMat ρ m ⊗ₖ ω) :
    ((tensorPowerMat H m ⊗ₖ V) * Y) * (tensorPowerMat ρ m ⊗ₖ ω) *
        ((tensorPowerMat H m ⊗ₖ V) * Y)ᴴ =
      tensorPowerMat (H * ρ * Hᴴ) m ⊗ₖ (V * ω * Vᴴ) := by
  rw [fixed_conjugation _ hy,conjTranspose_kronecker,← mul_kronecker_mul,
    ← mul_kronecker_mul,tensorPowerMat_conjTranspose,tensorPowerMat_mul,
    tensorPowerMat_mul]

theorem Reconstruction.calibrate_word {Φ : CPTPMap ι (Word d m)}
    {S : Rotation Φ n m e B x₀ δ A D q} (R : Reconstruction S)
    (read : ∀ w, S.test.measurement (R.code w) = wordEffect R.N w)
    {ρ : Space d} {H : Sample e → Space d}
    {Y : Sample e → Matrix (Word d m) (Word d m) ℂ}
    (orbit : ∀ᵐ z ∂S.law, H z * ρ * (H z)ᴴ = B z.1 z.2)
    (fix : ∀ᵐ z ∂S.law,
      Y z * tensorPowerMat ρ m * (Y z)ᴴ = tensorPowerMat ρ m)
    (factor : ∀ᵐ z ∂S.law, S.U z = tensorPowerMat (H z) m * Y z) :
    R.Calibrated (tensorPowerMat ρ m) := by
  filter_upwards [R.state,orbit,fix,factor] with z state h f hU
  intro i
  obtain ⟨w,rfl⟩ := R.code.surjective i
  rw [read,hU,power_conjugation f,h,word_probability R.positive state]
  simp [Reconstruction.reference,repeatedLaw]

theorem Reconstruction.calibrate_assisted {Φ : CPTPMap ι (Word d m × α)}
    {S : Rotation Φ n m e B x₀ δ A D q} (R : Reconstruction S)
    (read : ∀ w, S.test.measurement (R.code w) = wordEffect R.N w ⊗ₖ (1 : Matrix α α ℂ))
    {ρ : Space d} {H : Sample e → Space d} {ω : Matrix α α ℂ}
    {V : Sample e → Matrix α α ℂ}
    {Y : Sample e → Matrix (Word d m × α) (Word d m × α) ℂ}
    (state : IsQuantumState ω) (unit : ∀ᵐ z ∂S.law, (V z)ᴴ * V z = 1)
    (orbit : ∀ᵐ z ∂S.law, H z * ρ * (H z)ᴴ = B z.1 z.2)
    (fix : ∀ᵐ z ∂S.law, Y z * (tensorPowerMat ρ m ⊗ₖ ω) * (Y z)ᴴ = tensorPowerMat ρ m ⊗ₖ ω)
    (factor : ∀ᵐ z ∂S.law, S.U z = (tensorPowerMat (H z) m ⊗ₖ V z) * Y z) :
    R.Calibrated (tensorPowerMat ρ m ⊗ₖ ω) := by
  filter_upwards [R.state,unit,orbit,fix,factor] with z hz hu h f hU
  intro i
  obtain ⟨w,rfl⟩ := R.code.surjective i
  have tr : (V z * ω * (V z)ᴴ).trace = 1 := by
    rw [trace_mul_cycle,hu,Matrix.one_mul,state.2]
  rw [read,hU,power_aux_conjugation f,h,word_probability_aux R.positive hz tr]
  simp [Reconstruction.reference,repeatedLaw]

end LieMemory
