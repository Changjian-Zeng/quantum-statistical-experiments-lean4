import QuantumSpectral.Pieces
import Mathlib.Tactic.Linarith

namespace QuantumSpectral
open Matrix
open scoped ComplexOrder MatrixOrder

/-- With equal unit states and equal halves, every test has risk one
and the sum of the two quadratic terms is one half. -/
theorem quadratic_sharp (c : ℝ) (hc : c < 2) :
    ∃ H G X Y : Mat (Fin 1), H.PosSemidef ∧ G.PosSemidef ∧ X + Y = 1 ∧
      ∀ T : Mat (Fin 1), Eff T →
        c * ((Xᴴ * H * X).trace.re + (Y * G * Yᴴ).trace.re) < risk H G T := by
  let M : Mat (Fin 1) := (1/2 : ℂ) • (1 : Mat (Fin 1))
  refine ⟨1, 1, M, M, PosSemidef.one, PosSemidef.one, ?_, ?_⟩
  · unfold M
    rw [← add_smul]
    norm_num
  intro T _
  have eq : risk 1 1 T = 1 := by
    simp [risk, trace_sub]
  have half : (Mᴴ * 1 * M).trace.re + (M * 1 * Mᴴ).trace.re = 1/2 := by
    norm_num [M, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_one]
  rw [eq, half]
  linarith

end QuantumSpectral
