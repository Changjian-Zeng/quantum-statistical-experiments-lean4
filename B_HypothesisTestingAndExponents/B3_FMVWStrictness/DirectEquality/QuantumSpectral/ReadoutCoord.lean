import QuantumSpectral.ReadoutOps

namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder

variable {m : ℕ}

theorem readout_coord (a : Fin m) : Readout m 1 (fun Z => (Z a a).re) := by
  let j := (tupleEquivPow m 1).symm (fun _ => a)
  let d (i : Fin (m^1)) : ℂ := if i = j then 1 else 0
  refine ⟨diagonal d, ⟨?_,?_⟩, fun Z _ => ?_⟩
  · apply PosSemidef.diagonal
    intro i
    by_cases hi : i = j <;> simp [d, hi]
  · rw [← diagonal_one, diagonal_sub]
    apply PosSemidef.diagonal
    intro i
    by_cases hi : i = j <;> simp [d,hi]
  · simp [expectation, Matrix.trace, mul_diagonal, d, j]
    rw [matTensorPow_apply_tuple Z 1 (fun _ => a) (fun _ => a), Fin.prod_univ_one]

end QuantumSpectral
