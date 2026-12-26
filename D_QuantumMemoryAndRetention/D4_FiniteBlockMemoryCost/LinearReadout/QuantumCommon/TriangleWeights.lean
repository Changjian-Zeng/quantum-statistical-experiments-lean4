import QuantumCommon.Core

/-! Decomposition of decreasing nonnegative weights into initial intervals. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {d : ℕ}

theorem triangle_weights (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : Antitone p) :
    ∃ w : Fin d → ℝ, (∀ j, 0 ≤ w j) ∧ ∀ i, (∑ j, if i ≤ j then w j else 0) = p i := by
  let f := fun n : ℕ => if h : n < d then p ⟨n,h⟩ else 0
  have he (j : Fin d) : f j.val = p j := dite_eq_left j.isLt
  let w := fun j : Fin d => p j - f (j.val+1)
  refine ⟨w,?_,?_⟩
  · intro j
    apply sub_nonneg.mpr
    unfold f
    split
    · exact hs (show j.val ≤ j.val + 1 by omega)
    · exact hp _
  intro i
  let g := fun n => if n < i.val then p i else f n
  have hg (j : Fin d) : (if i ≤ j then w j else 0) = g j.val - g (j.val+1) := by
    by_cases h : i ≤ j
    · rw [ite_eq_left h]
      simp only [g, ite_eq_right (show ¬ j.val < i.val by omega),
        ite_eq_right (show ¬ j.val + 1 < i.val by omega), he, w]
    · rw [ite_eq_right h, show g j.val = p i from ite_eq_left (by omega)]
      rcases lt_or_eq_of_le (show j.val+1 ≤ i.val by omega) with hh|hh
      · rw [show g (j.val+1) = p i from ite_eq_left hh, sub_self]
      · rw [hh, show g i.val = f i.val from ite_eq_right (lt_irrefl _), he, sub_self]
  have h0 : g 0 = p i := by
    by_cases h : 0 < i.val
    · exact ite_eq_left h
    · have hi : i.val = 0 := by omega
      rw [← hi, show g i.val = f i.val from ite_eq_right (lt_irrefl _), he]
  have hd : g d = 0 := by
    rw [show g d = f d from ite_eq_right (by omega)]
    simp [f]
  simp_rw [hg]
  rw [Fin.sum_univ_eq_sum_range (fun n => g n - g (n+1))]
  have ht := Finset.sum_range_sub g d
  rw [Finset.sum_sub_distrib, hd, h0] at ht
  rw [Finset.sum_sub_distrib]
  linarith

end QuantumCommon
