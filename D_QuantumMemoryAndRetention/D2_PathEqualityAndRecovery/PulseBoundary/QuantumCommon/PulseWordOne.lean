import QuantumCommon.PulseWordTensor

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] in
theorem pulse_one_sum {n : ℕ} (A : Fin n → Matrix ι ι ℂ) :
    (∑ j, A j ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
      (∑ j, A j) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  simp only [Matrix.sum_apply, Matrix.kronecker_apply, Finset.sum_mul]

def pulseOne (K : CPTPMap ι κ) : CPTPMap (ι × Fin 1) (κ × Fin 1) where
  krausLen := K.krausLen
  kraus := fun j => K.kraus j ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)
  trace_preserving := by
    simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← mul_kronecker_mul, Matrix.one_mul, pulse_one_sum, K.trace_preserving,
      one_kronecker_one]

theorem pulse_one_apply (K : CPTPMap ι κ) (A : Matrix ι ι ℂ) :
    (pulseOne K).apply (A ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
      K.apply A ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  unfold CPTPMap.apply CPMap.apply pulseOne
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← mul_kronecker_mul, Matrix.one_mul, pulse_one_sum]

theorem pulse_one_le (K : CPTPMap ι κ) {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (h : K.apply A ≤ B) :
    (pulseOne K).apply (A ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) ≤
      B ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  rw [pulse_one_apply, ← sub_nonneg]
  have hp := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).kronecker
    (Matrix.PosSemidef.one : (1 : Matrix (Fin 1) (Fin 1) ℂ).PosSemidef)
  have he : (B - K.apply A) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ) =
      B ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ) -
      K.apply A ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext ⟨i,j⟩ ⟨k,l⟩ : 1
    simp only [Matrix.sub_apply, Matrix.kronecker_apply, sub_mul]
  rw [← he]
  exact hp.nonneg

end QuantumCommon
