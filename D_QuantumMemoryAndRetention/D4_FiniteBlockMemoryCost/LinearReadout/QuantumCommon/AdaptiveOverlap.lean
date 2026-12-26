import QuantumCommon.AdaptivePrefix
import QuantumCommon.ReadoutTest

/-! Matrix elements on a strict comparison set and on its complement. -/
namespace QuantumCommon
open Matrix

variable {F I : Type} [Fintype F] [DecidableEq F] [Fintype I]

theorem adaptive_overlap (M : I → Matrix F F ℂ) (hs : ∑ i, M i = 1)
    (x y : F → ℂ) : (∑ i, star x ⬝ᵥ (M i *ᵥ y)) = star x ⬝ᵥ y :=
  readout_sum hs x y

theorem adaptive_overlap_cut (M : I → Matrix F F ℂ) (hs : ∑ i, M i = 1)
    (P Q : Matrix F F ℂ) (x y : F → ℂ) (u : ℝ) :
    (∑ i, if u * testRow M Q i < testRow M P i then star x ⬝ᵥ (M i *ᵥ y) else 0) =
      star x ⬝ᵥ (strictEffect M P Q u *ᵥ y) ∧
    (∑ i, if u * testRow M Q i < testRow M P i then 0 else star x ⬝ᵥ (M i *ᵥ y)) =
      star x ⬝ᵥ ((1 - strictEffect M P Q u) *ᵥ y) := by
  rw [strict_effect_compl M hs P Q u, strictEffect]
  simp only [Matrix.sum_mulVec, dotProduct_sum]
  constructor
  · refine Finset.sum_congr rfl fun i _ => ?_
    split
    · rfl
    · rw [Matrix.zero_mulVec, dotProduct_zero]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rcases lt_or_ge (u * testRow M Q i) (testRow M P i) with h|h
    · rw [ite_eq_left h, ite_eq_right h.not_ge, Matrix.zero_mulVec, dotProduct_zero]
    · rw [ite_eq_right h.not_gt, ite_eq_left h]

end QuantumCommon
