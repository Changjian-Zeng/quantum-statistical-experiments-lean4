import QuantumCommon.SpinPlace
import QuantumCommon.SpinKraus
import Mathlib.Algebra.BigOperators.Intervals

/-! Total dimension and branch ranks in the spin representation. -/
namespace QuantumCommon
open Matrix

theorem spin_space_card (n : ℕ) :
    Fintype.card (spinSpace n) = (n/2+1) * (n+1-n/2) := by
  unfold spinSpace
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun b : ℕ => n-2*b+1)]
  have hs : (∑ b ∈ Finset.range (n/2+1), (n-2*b+1)) + (n/2+1)*(n/2) =
      (n/2+1)*(n+1) := by
    have he := Finset.sum_range_id_mul_two (n/2+1)
    rw [Nat.add_sub_cancel] at he
    rw [← he, Finset.sum_mul, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _ ∈ Finset.range (n/2+1), (n+1) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have := Finset.mem_range.mp hi
        omega
      _ = _ := by simp
  rw [Nat.mul_sub]
  omega

variable {G Y I : Type} [Fintype G] [Fintype Y] (d : I → ℕ)
    (U : ∀ i, Matrix G (Fin (d i + 1)) ℂ)
    (C : ∀ i, Matrix Y (Fin (d i + 1)) ℂ)

omit [Fintype Y] in
theorem spin_forward_rank (i : I) {n : ℕ} (h : d i ≤ n) :
    (spinForward d U C i).rank ≤ n+1 := by
  unfold spinForward
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans ?_)
  simpa using h

omit [Fintype G] in
theorem spin_reverse_rank (m : I → ℝ) (i : I) {n : ℕ} (h : d i ≤ n) :
    (spinReverse d U C m i).rank ≤ n+1 := by
  rw [spinReverse, ← Matrix.smul_mul]
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans ?_)
  simpa using h

end QuantumCommon

