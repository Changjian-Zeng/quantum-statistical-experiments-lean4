import QuantumCommon.EnergyBlock

/-! Selecting spectral positions by a projection on an isometric image. -/
noncomputable section
namespace QuantumCommon
open Matrix

variable {Y : Type} {h : ℕ}

def spinMask (C : Matrix Y (Fin (h+1)) ℂ) (S : Finset ℕ) : Matrix Y Y ℂ :=
  C * diagonal (fun i : Fin (h+1) => if i.val ∈ S then (1 : ℂ) else 0) * Cᴴ

variable [Fintype Y]

theorem spin_mask_columns (C : Matrix Y (Fin (h+1)) ℂ) (S : Finset ℕ) (hu : Cᴴ * C = 1) :
    spinMask C S * C =
      C * diagonal (fun i : Fin (h+1) => if i.val ∈ S then (1 : ℂ) else 0) := by
  rw [spinMask, Matrix.mul_assoc, hu, Matrix.mul_one]

theorem spin_mask (C : Matrix Y (Fin (h+1)) ℂ) (S : Finset ℕ) (hu : Cᴴ * C = 1) :
    (spinMask C S).IsHermitian ∧ spinMask C S * spinMask C S = spinMask C S := by
  let f := fun i : Fin (h+1) => if i.val ∈ S then (1 : ℂ) else 0
  have hd : (diagonal f)ᴴ = diagonal f := by
    ext i j
    by_cases h : i = j
    · subst j
      simp only [conjTranspose_apply, diagonal_apply_eq, f]
      split <;> simp
    · simp [conjTranspose_apply, h, Ne.symm h]
  have hf : (fun i => f i * f i) = f := by
    funext i
    unfold f
    split <;> simp
  constructor
  · change (C * diagonal f * Cᴴ)ᴴ = C * diagonal f * Cᴴ
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hd, Matrix.mul_assoc]
  · change spinMask C S * (C * diagonal f * Cᴴ) = C * diagonal f * Cᴴ
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, spin_mask_columns C S hu]
    change C * diagonal f * diagonal f * Cᴴ = _
    rw [Matrix.mul_assoc C, diagonal_mul_diagonal, hf]

end QuantumCommon
