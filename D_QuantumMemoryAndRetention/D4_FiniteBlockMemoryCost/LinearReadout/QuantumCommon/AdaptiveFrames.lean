import QuantumCommon.TriangleWeighted
import QuantumCommon.PairData

/-! The same triangular bound controls a frame and its spectral weighting. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {d : ℕ}

theorem adaptive_frames (x : Fin d → Fin d → ℂ) (p : Fin d → ℝ)
    (L : Matrix (Fin d) (Fin d) ℂ) (hp : ∀ i, 0 ≤ p i) (hs : Antitone p)
    (hx : ∑ i, vecProj (x i) = 1) (ht : ∀ i j, i < j → L i j = 0)
    (hL : L * Lᴴ ≤ (((32/31:ℝ)^2:ℝ):ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) :
    let v := ((Matrix.of x)ᵀ * Lᴴ)ᵀ
    (∑ i, vecProj (v i)) ≤ (((32/31:ℝ)^2:ℝ):ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ∧
    spectralState v p ≤ (((32/31:ℝ)^2:ℝ):ℂ) • spectralState x p := by
  intro v
  constructor
  · have h := triangle_weighted (Matrix.of x)ᵀ L (fun _ => 1) (by norm_num) hL ht
      (fun _ => zero_le_one) (fun _ _ _ => le_rfl)
    rw [← hx]
    simp only [Complex.ofReal_one, one_smul, Matrix.transpose_transpose] at h
    exact h
  · exact triangle_weighted (Matrix.of x)ᵀ L p (by norm_num) hL ht hp hs

theorem adaptive_entry (x y : Fin d → Fin d → ℂ) (L R : Matrix (Fin d) (Fin d) ℂ)
    (i j : Fin d) :
    (L * (((Matrix.of x)ᵀ)ᴴ * (Matrix.of y)ᵀ) * Rᴴ) i j =
      star (((Matrix.of x)ᵀ * Lᴴ)ᵀ i) ⬝ᵥ (((Matrix.of y)ᵀ * Rᴴ)ᵀ j) := by
  have he : L * (((Matrix.of x)ᵀ)ᴴ * (Matrix.of y)ᵀ) * Rᴴ =
      ((Matrix.of x)ᵀ * Lᴴ)ᴴ * ((Matrix.of y)ᵀ * Rᴴ) := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  exact congrArg (fun A : Matrix (Fin d) (Fin d) ℂ => A i j) he

end QuantumCommon
