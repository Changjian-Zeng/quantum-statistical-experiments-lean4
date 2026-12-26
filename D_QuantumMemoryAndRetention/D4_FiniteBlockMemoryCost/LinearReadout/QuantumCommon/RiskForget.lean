import QuantumCommon.ReadoutBinary
import QuantumCommon.RiskLabels
import QuantumCommon.SignedTest

/-! Positivity and total mass before and after discarding a finite label. -/
noncomputable section
namespace QuantumCommon
open Matrix
open scoped MatrixOrder ComplexOrder

variable {J I F : Type} [Fintype J] [Fintype I] [Fintype F] [DecidableEq F]

theorem risk_forget_sum (X : J → I → ℝ) :
    ∑ i, riskForget X i = ∑ j, ∑ i, X j i := by
  unfold riskForget
  exact Finset.sum_comm

omit [Fintype I] in
theorem risk_forget_nonneg {X : J → I → ℝ} (hx : ∀ j i, 0 ≤ X j i) (i : I) :
    0 ≤ riskForget X i :=
  Finset.sum_nonneg fun j _ => hx j i

theorem risk_test_total (P : Matrix F F ℂ) {M : I → Matrix F F ℂ} (hs : ∑ i, M i = 1) :
    ∑ i, testRow M P i = P.trace.re := by
  unfold testRow
  rw [← Complex.re_sum, ← trace_sum, ← Matrix.sum_mul, hs, Matrix.one_mul]

omit [Fintype I] in
theorem risk_test_nonneg {P : Matrix F F ℂ} {M : I → Matrix F F ℂ}
    (hp : P.PosSemidef) (hm : ∀ i, (M i).PosSemidef) (i : I) : 0 ≤ testRow M P i :=
  (Complex.le_def.mp (positive_trace_product (hm i) hp).1).1

theorem risk_forget_prob {P : J → Matrix F F ℂ} {M : J → I → Matrix F F ℂ}
    (hp : ∀ j, (P j).PosSemidef) (ht : ∑ j, (P j).trace.re = 1)
    (hm : ∀ j i, (M j i).PosSemidef) (hs : ∀ j, ∑ i, M j i = 1) :
    (∀ i, 0 ≤ riskForget (fun j => testRow (M j) (P j)) i) ∧
      ∑ i, riskForget (fun j => testRow (M j) (P j)) i = 1 := by
  refine ⟨risk_forget_nonneg (fun j => risk_test_nonneg (hp j) (hm j)), ?_⟩
  rw [risk_forget_sum]
  exact (Finset.sum_congr rfl fun j _ => risk_test_total (P j) (hs j)).trans ht

end QuantumCommon

