import QuantumFlags.DiagonalPerturb

/-! Pull the grouped coordinate measurement back through one common family
of Kraus operators. The resulting effects work simultaneously on every
input matrix, including both rows of an experiment. -/
noncomputable section
namespace QuantumFlags
open Matrix
open scoped ComplexOrder MatrixOrder

variable {I O L R : Type*} [Fintype I] [Fintype O] [Fintype L] [Fintype R]
  [DecidableEq I] [DecidableEq O] [DecidableEq L]

def groupProjection (f : O → L) (i : L) : Matrix O O ℂ :=
  diagonal (fun j => if f j = i then 1 else 0)

omit [Fintype O] [Fintype L] in
theorem groupProjection_positive (f : O → L) (i : L) :
    (groupProjection f i).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro j
  by_cases e : f j = i <;> simp [e]

omit [Fintype O] in
theorem groupProjection_sum (f : O → L) : ∑ i, groupProjection f i = 1 := by
  ext j k
  by_cases e : j = k <;>
    simp [Matrix.sum_apply, groupProjection, Matrix.one_apply, e]

omit [Fintype L] in
theorem groupProjection_trace (f : O → L) (M : Matrix O O ℂ) (i : L) :
    (trace (M * groupProjection f i)).re = groupedDiagonal f M i := by
  simp only [trace, diag, groupProjection, Matrix.mul_diagonal, Complex.re_sum, groupedDiagonal]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases e : f j = i <;> simp [e]

theorem kraus_pullback (A : R → Matrix O I ℂ) (tp : ∑ r, (A r)ᴴ * A r = 1)
    (f : O → L) :
    ∃ E : L → Matrix I I ℂ, (∀ i, (E i).PosSemidef) ∧ (∑ i, E i = 1) ∧
      (∀ (X : Matrix I I ℂ) i, (X * E i).trace.re =
        groupedDiagonal f (∑ r, A r * X * (A r)ᴴ) i) := by
  refine ⟨fun i => ∑ r, (A r)ᴴ * groupProjection f i * A r, ?_, ?_, ?_⟩
  · intro i
    have h : 0 ≤ ∑ r, (A r)ᴴ * groupProjection f i * A r :=
      Finset.sum_nonneg fun r _ =>
        ((groupProjection_positive f i).conjTranspose_mul_mul_same (A r)).nonneg
    exact h.posSemidef
  · rw [Finset.sum_comm]
    simp only [← Matrix.sum_mul, ← Matrix.mul_sum, groupProjection_sum, Matrix.mul_one, tp]
  · intro X i
    rw [← groupProjection_trace, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
    apply congrArg Complex.re
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.trace_mul_cycle' X ((A r)ᴴ * groupProjection f i) (A r)]
    simp only [Matrix.mul_assoc]

end QuantumFlags
