import QuantumCommon.Core

/-! Discarding a tensor factor and the empty output block are physical channels.
Only the factors actually discarded need unit trace. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped Kronecker

variable {ι ο τ : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]

/-- Partial trace over the second factor, independently of the row. -/
theorem exact_drop (X : τ → Matrix ι ι ℂ) (Y : τ → Matrix ο ο ℂ)
    (hy : ∀ i, (Y i).trace = 1) : Exact (fun i => X i ⊗ₖ Y i) X := by
  refine ⟨CPTPMap.ofIsometry (env := ο) (1 : Matrix (ι × ο) (ι × ο) ℂ) (by simp), ?_⟩
  intro i
  ext a b
  rw [CPTPMap.ofIsometry_apply]
  simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one, kroneckerMap_apply]
  rw [← Finset.mul_sum]
  change X i a b * (Y i).trace = _
  rw [hy, mul_one]

/-- Zero output copies always form a one-dimensional state even for an empty
output alphabet. The discard channel works for all input lengths. -/
theorem exact_empty (X : τ → Matrix ι ι ℂ) (Y : τ → Matrix ο ο ℂ)
    (hx : ∀ i, (X i).trace = 1) (n : ℕ) :
    Exact (fun i => tensorPowerMat (X i) n) (fun i => tensorPowerMat (Y i) 0) := by
  let : Nonempty (Fin 0 → ο) := ⟨Fin.elim0⟩
  refine ⟨CPTPMap.depolarizing _ _, ?_⟩
  intro i
  rw [CPTPMap.depolarizing_apply, tensorPowerMat_trace, hx]
  ext a b
  have hab : a = b := funext fun t => Fin.elim0 t
  simp [tensorPowerMat_apply, hab]

end QuantumCommon
