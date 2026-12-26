import QuantumCommon.SpinDiagonalize

noncomputable section
namespace QuantumCommon
open Matrix

/-- Compatibility of finite functional calculus under a change of spectral frame.
No simple-spectrum hypothesis and no canonical ordering are needed. -/
theorem arc_frame_unique {ι : Type} [Fintype ι] [DecidableEq ι]
    {U V : Matrix ι ι ℂ} {p q : ι → ℝ}
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (he : U * diagonal (fun i => (p i : ℂ)) * Uᴴ =
          V * diagonal (fun i => (q i : ℂ)) * Vᴴ)
    (f : ℝ → ℂ) :
    U * diagonal (fun i => f (p i)) * Uᴴ = V * diagonal (fun i => f (q i)) * Vᴴ := by
  have h : diagonal (fun i => (p i : ℂ)) * (Uᴴ * V) =
      (Uᴴ * V) * diagonal (fun i => (q i : ℂ)) := by
    have h' := congrArg (fun A => Uᴴ * A * V) he
    simp only [← Matrix.mul_assoc,hu,Matrix.one_mul] at h'
    simp only [Matrix.mul_assoc,hv,Matrix.mul_one] at h'
    simpa only [Matrix.mul_assoc] using h'
  have hf : diagonal (fun i => f (p i)) * (Uᴴ * V) =
      (Uᴴ * V) * diagonal (fun i => f (q i)) := by
    ext i j
    have hij := congrFun (congrFun h i) j
    rw [diagonal_mul,mul_diagonal,mul_comm ((Uᴴ * V) i j)] at hij
    rw [diagonal_mul,mul_diagonal,mul_comm ((Uᴴ * V) i j)]
    by_cases hz : (Uᴴ * V) i j = 0
    · simp [hz]
    · rw [Complex.ofReal_injective (mul_right_cancel₀ hz hij)]
  have h' := congrArg (fun A => U * A * Vᴴ) hf
  simp only [← Matrix.mul_assoc,mul_eq_one_comm.mp hu,Matrix.one_mul] at h'
  simp only [Matrix.mul_assoc,mul_eq_one_comm.mp hv,Matrix.mul_one] at h'
  simpa only [Matrix.mul_assoc] using h'

end QuantumCommon
