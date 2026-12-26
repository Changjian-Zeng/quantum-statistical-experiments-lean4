import QuantumSpectral.Basic

noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

omit [DecidableEq ι] in
theorem join_cost (a : α → ℝ) (b : β → ℝ) (P : α → Mat ι) (Q : β → Mat ι)
    (op : ∀ i j, i ≠ j → P i * P j = 0) (oq : ∀ i j, i ≠ j → Q i * Q j = 0) :
    (∑ i : α ⊕ β, ∑ j : α ⊕ β, if i = j then (0 : ℝ) else
      min (Sum.elim a b i) (Sum.elim a b j) *
        ((Sum.elim P Q i) * (Sum.elim P Q j)).trace.re) = 2 * cost a b P Q := by
  have ll (i j : α) :
      (if i = j then (0 : ℝ) else min (a i) (a j) * (P i * P j).trace.re) = 0 := by
    by_cases h : i = j
    · simp [h]
    · simp [h, op i j h]
  have rr (i j : β) :
      (if i = j then (0 : ℝ) else min (b i) (b j) * (Q i * Q j).trace.re) = 0 := by
    by_cases h : i = j
    · simp [h]
    · simp [h, oq i j h]
  have cross (j : β) (i : α) :
      min (b j) (a i) * (Q j * P i).trace.re = min (a i) (b j) * (P i * Q j).trace.re := by
    rw [min_comm, Matrix.trace_mul_comm]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq,
    reduceCtorEq, ite_false, ll, rr, cross, Finset.sum_const_zero, add_zero, zero_add]
  rw [two_mul, cost]
  congr 1
  exact Finset.sum_comm

end QuantumSpectral
