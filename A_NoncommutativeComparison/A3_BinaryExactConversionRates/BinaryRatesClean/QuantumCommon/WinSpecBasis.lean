import QuantumCommon.WinSpecGrid

/-! Transport through an isometric realization of a diagonal operator.
Both unsorted spectra and arbitrary rotations in an eigenspace are allowed. -/

noncomputable section
namespace QuantumCommon
open Matrix Finset QCert
open scoped ComplexOrder

variable {H U I : Type} [Fintype H] [DecidableEq H] [Fintype U] [DecidableEq U]
    {d : U → ℝ} {x : H → ℝ} {P : Matrix U H ℂ}

/-- Every represented eigenvalue occurs on the ambient diagonal. -/
theorem winSpec_support (hp : Pᴴ * P = 1) (he : realDiag d * P = P * realDiag x)
    (j : H) : ∃ i, d i = x j := by
  have hn : ∃ i, P i j ≠ 0 := by
    by_contra! h
    have h₀ := congrArg (fun M : Sq H => M j j) hp
    simp [Matrix.mul_apply, h] at h₀
  obtain ⟨i,hi⟩ := hn
  have h := congrArg (fun M : Matrix U H ℂ => M i j) he
  simp only [realDiag, diagonal_mul, mul_diagonal] at h
  rw [mul_comm (P i j)] at h
  exact ⟨i,Complex.ofReal_injective (mul_right_cancel₀ hi h)⟩

/-- Equal weights on equal eigenvalues give exact equality of compressions. -/
theorem winSpec_eval (hp : Pᴴ * P = 1) (he : realDiag d * P = P * realDiag x)
    (J : Matrix H I ℂ) (f : ℝ → ℝ) :
    binEval (binEffects (P * J)) (fun i => f (d i)) =
      binEval (binEffects J) (fun i => f (x i)) := by
  have h := binMatch_diagonal P x d f he
  rw [binEffects_eval,binEffects_eval,conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc _ P J, h, Matrix.mul_assoc P, ← Matrix.mul_assoc Pᴴ P,
    hp, Matrix.one_mul]

variable {A : Sq H}

theorem winSpec_basis (hA : A.PosDef) (hp : Pᴴ * P = 1) (he : realDiag d * P = P * A) :
    let U₀ : Sq H := hA.1.eigenvectorUnitary
    (P * U₀)ᴴ * (P * U₀) = 1 ∧
    realDiag d * (P * U₀) = P * U₀ * realDiag hA.1.eigenvalues := by
  let U₀ : Sq H := hA.1.eigenvectorUnitary
  have hu : U₀ᴴ * U₀ = 1 := Unitary.coe_star_mul_self _
  have h : A * U₀ = U₀ * realDiag hA.1.eigenvalues := by
    calc
      _ = U₀ * realDiag hA.1.eigenvalues * U₀ᴴ * U₀ :=
        congrArg (fun M => M * U₀) (spec_eq hA.1)
      _ = _ := by rw [Matrix.mul_assoc, hu, Matrix.mul_one]
  constructor
  · rw [conjTranspose_mul,Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ, hp, Matrix.one_mul, hu]
  · rw [← Matrix.mul_assoc, he, Matrix.mul_assoc, h, Matrix.mul_assoc]

theorem winSpec_compress (hA : A.PosDef) (hp : Pᴴ * P = 1) (he : realDiag d * P = P * A)
    (J : Matrix H I ℂ) (f : ℝ → ℝ) :
    binEval (binEffects (P * J)) (fun i => f (d i)) =
      binEval (binEffects ((hA.1.eigenvectorUnitary : Sq H)ᴴ * J))
        (fun i => f (hA.1.eigenvalues i)) := by
  let U₀ : Sq H := hA.1.eigenvectorUnitary
  have hu : U₀ * U₀ᴴ = 1 := Unitary.coe_mul_star_self _
  obtain ⟨h₁,h₂⟩ := winSpec_basis hA hp he
  have h := winSpec_eval h₁ h₂ (U₀ᴴ * J) f
  rw [Matrix.mul_assoc P, ← Matrix.mul_assoc U₀ U₀ᴴ, hu, Matrix.one_mul] at h
  exact h

end QuantumCommon
