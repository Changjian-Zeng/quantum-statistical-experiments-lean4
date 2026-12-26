import QuantumSpectral.Basic

/-! Traces of positive matrix products and finite sums. -/
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder

theorem trace_pair {ι : Type} [Fintype ι] [DecidableEq ι] {A T : Mat ι}
    (ha : A.PosSemidef) (ht : T.PosSemidef) : 0 ≤ (A * T).trace.re := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  rw [Matrix.star_eq_conjTranspose] at hB
  rw [hB, Matrix.mul_assoc, Matrix.trace_mul_comm]
  exact (Complex.le_def.mp (ht.mul_mul_conjTranspose_same B).trace_nonneg).1

theorem sum_psd {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I]
    (A : I → Mat ι) (ha : ∀ i, (A i).PosSemidef) : (∑ i, A i).PosSemidef :=
  Matrix.posSemidef_sum _ fun i _ => ha i

theorem trace_sum_mul {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I]
    (A : I → Mat ι) (T : Mat ι) :
    ((∑ i, A i) * T).trace.re = ∑ i, (A i * T).trace.re := by
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]

end QuantumSpectral
