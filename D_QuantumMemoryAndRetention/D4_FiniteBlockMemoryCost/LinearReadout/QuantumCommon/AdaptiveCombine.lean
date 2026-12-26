import QuantumCommon.AdaptivePairCap
import QuantumCommon.AdaptiveColumns
import QuantumCommon.AdaptiveTail
import QuantumCommon.AdaptiveOverlap
import QuantumCommon.AdaptiveTables

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable {I : Type} [Fintype I]

theorem adaptive_combine (W : Fin d → Fin d → Prop) [DecidableRel W]
    (X Y T : Fin d → Fin d → ℝ) (r : ℝ)
    (hx : (∑ i, ∑ j, X i j) ≤ 4*(d:ℝ)*r)
    (hy : (∑ i, ∑ j, Y i j) ≤ 2*r)
    (hz : ∀ i j, W i j → T i j ≤ X i j + 2*(16*d)*Y i j)
    (hn : ∀ i j, 0 ≤ X i j) (hp : ∀ i j, 0 ≤ Y i j) :
    (∑ i, ∑ j, if W i j then T i j else 0) ≤ 68*(d:ℝ)*r := by
  have H : (∑ i, ∑ j, if W i j then T i j else 0) ≤
      ∑ i, ∑ j, (X i j + 2*(16*d)*Y i j) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    split
    · exact hz i j ‹_›
    · exact add_nonneg (hn i j) (mul_nonneg (by positivity) (hp i j))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at H
  linarith only [H,hx,mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α := ℝ) d)]

end QuantumCommon
