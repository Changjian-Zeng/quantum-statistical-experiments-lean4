import QuantumCommon.ReadoutBinary

/-! Binary testing using the strict comparison, with ties in the complement. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {I F : Type} [Fintype I] [Fintype F]

def strictEffect (M : I → Matrix F F ℂ) (P Q : Matrix F F ℂ) (u : ℝ) :=
  ∑ i, if u * testRow M Q i < testRow M P i then M i else 0

theorem strict_effect_compl [DecidableEq F] (M : I → Matrix F F ℂ) (hs : ∑ i, M i = 1)
    (P Q : Matrix F F ℂ) (u : ℝ) :
    1 - strictEffect M P Q u =
      ∑ i, if testRow M P i ≤ u * testRow M Q i then M i else 0 := by
  rw [strictEffect, sub_eq_iff_eq_add, ← Finset.sum_add_distrib, ← hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_or_ge (u * testRow M Q i) (testRow M P i) with h|h
  · rw [ite_eq_left h, ite_eq_right h.not_ge, zero_add]
  · rw [ite_eq_right h.not_gt, ite_eq_left h, add_zero]

theorem strict_effect [DecidableEq F] (M : I → Matrix F F ℂ)
    (hm : ∀ i, (M i).PosSemidef) (hs : ∑ i, M i = 1)
    (P Q : Matrix F F ℂ) (u : ℝ) :
    let Z := strictEffect M P Q u
    Z.PosSemidef ∧ Z ≤ 1 ∧ readoutRisk (testRow M P) (testRow M Q) u =
      ((1 - Z) * P).trace.re + u * (Z * Q).trace.re := by
  dsimp only
  refine ⟨?_, sub_nonneg.mp ?_, ?_⟩
  · apply Matrix.posSemidef_sum
    intro i _
    split
    · exact hm i
    · exact Matrix.PosSemidef.zero
  · rw [strict_effect_compl M hs, Matrix.nonneg_iff_posSemidef]
    apply Matrix.posSemidef_sum
    intro i _
    split
    · exact hm i
    · exact Matrix.PosSemidef.zero
  · rw [strict_effect_compl M hs, strictEffect, Matrix.sum_mul, Matrix.sum_mul,
      trace_sum, trace_sum, Complex.re_sum, Complex.re_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, readoutRisk]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases lt_or_ge (u * testRow M Q i) (testRow M P i) with h|h
    · rw [min_eq_right h.le, ite_eq_left h, ite_eq_right h.not_ge, Matrix.zero_mul, trace_zero,
        Complex.zero_re, zero_add]
      rfl
    · rw [min_eq_left h, ite_eq_right h.not_gt, ite_eq_left h, Matrix.zero_mul, trace_zero,
        Complex.zero_re, mul_zero, add_zero]
      rfl

end QuantumCommon
