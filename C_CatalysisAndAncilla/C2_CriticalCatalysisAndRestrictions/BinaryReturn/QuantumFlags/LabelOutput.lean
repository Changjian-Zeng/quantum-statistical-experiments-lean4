import QuantumFlags.DiagonalPerturb
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Reading a returned classical label alongside the five-coordinate observation. -/
namespace QuantumFlags
open Matrix
open scoped Kronecker
variable {J D : Type*} [Fintype J] [DecidableEq J] [Fintype D]

def labelObs (z : J × (Fin 5 ⊕ D)) : J × Fin 5 :=
  (z.1, Sum.elim id (fun _ => 0) z.2)

theorem label_output (a : J → ℝ) (U : Matrix (Fin 5 ⊕ D) (Fin 5 ⊕ D) ℂ)
    (z : J × Fin 5) :
    groupedDiagonal labelObs ((Matrix.diagonal fun j => (a j : ℂ)) ⊗ₖ U) z =
      a z.1 * fiveObservation U z.2 := by
  obtain ⟨j, i⟩ := z
  unfold fiveObservation groupedDiagonal
  rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp [labelObs, kroneckerMap_apply, Complex.mul_re, mul_ite]
  · intro k _ hk
    apply Finset.sum_eq_zero
    intro x _
    simp [labelObs, hk]
  · simp

end QuantumFlags
