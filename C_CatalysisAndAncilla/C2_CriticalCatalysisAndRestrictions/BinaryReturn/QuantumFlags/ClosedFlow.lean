import QuantumFlags.Source

/-! A closed set of labels in a stationary positive matrix flow receives
no contribution from its complement. The argument uses only trace balance
and allows zero label weights. -/

namespace QuantumFlags
open Matrix
open scoped ComplexOrder

theorem closed_flow {O J : Type*} [Fintype O] [Fintype J] [DecidableEq J]
    (a : J → ℝ) (U : Matrix O O ℂ) (f : J → J → Matrix O O ℂ) (S : Finset J)
    (tr : U.trace = 1)
    (pos : ∀ j k, (f j k).PosSemidef)
    (rows : ∀ j, ∑ k, (f j k).trace.re = a j)
    (cols : ∀ k, ∑ j, f j k = a k • U)
    (closed : ∀ j ∈ S, ∀ k ∉ S, f j k = 0) :
    ∀ k ∈ S, ∑ j ∈ S, f j k = a k • U := by
  have col (k : J) : ∑ j, (f j k).trace.re = a k := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, cols k, Matrix.trace_smul, tr]
    simp
  have internal : ∑ k ∈ S, ∑ j ∈ S, (f j k).trace.re = ∑ j ∈ S, a j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← rows j]
    exact Finset.sum_subset (Finset.subset_univ S) fun k _ hk => by
      simp [closed j hj k hk]
  have incoming : ∑ k ∈ S, ∑ j ∈ Sᶜ, (f j k).trace.re = 0 := by
    apply add_left_cancel (a := ∑ k ∈ S, ∑ j ∈ S, (f j k).trace.re)
    rw [add_zero, ← Finset.sum_add_distrib, internal]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_add_sum_compl, col]
  have nn (j k : J) : 0 ≤ (f j k).trace.re :=
    (Complex.nonneg_iff.mp (pos j k).trace_nonneg).1
  intro k hk
  rw [← cols k]
  refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
  have h := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => Finset.sum_nonneg fun j _ => nn j k)).mp incoming k hk
  have z := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nn j k)).mp h j
    (Finset.mem_compl.mpr hj)
  exact (pos j k).trace_eq_zero_iff.mp
    (Complex.ext z (Complex.nonneg_iff.mp (pos j k).trace_nonneg).2.symm)

end QuantumFlags

