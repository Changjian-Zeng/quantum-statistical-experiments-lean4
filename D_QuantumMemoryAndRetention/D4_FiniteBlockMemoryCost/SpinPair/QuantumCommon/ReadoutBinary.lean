import QuantumCommon.RiskData

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable [Fintype F] {I : Type} [Fintype I]

def testRow (M : I → Matrix F F ℂ) (P : Matrix F F ℂ) (i : I) :=
  (M i * P).trace.re

theorem test_binary [DecidableEq F] (M : I → Matrix F F ℂ)
    (hm : ∀ i, (M i).PosSemidef) (ht : ∑ i, M i = 1)
    (P Q : Matrix F F ℂ) (u : ℝ) :
    ∃ E : Matrix F F ℂ, E.PosSemidef ∧ E ≤ 1 ∧
      readoutRisk (testRow M P) (testRow M Q) u =
        (E * P).trace.re + u * ((1 - E) * Q).trace.re := by
  classical
  let A := fun i => testRow M P i ≤ u * testRow M Q i
  let D := fun i => if A i then M i else 0
  let G := fun i => if A i then 0 else M i
  have hD : (∑ i, D i).PosSemidef := by
    apply Matrix.posSemidef_sum
    intro i _
    unfold D
    split
    · exact hm i
    · exact Matrix.PosSemidef.zero
  have hG : (∑ i, G i).PosSemidef := by
    apply Matrix.posSemidef_sum
    intro i _
    unfold G
    split
    · exact Matrix.PosSemidef.zero
    · exact hm i
  have he : 1 - ∑ i, D i = ∑ i, G i := by
    rw [sub_eq_iff_eq_add,← Finset.sum_add_distrib,← ht]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold G D
    split <;> simp
  refine ⟨_,hD,sub_nonneg.mp (he.symm ▸ hG.nonneg),?_⟩
  rw [he,Matrix.sum_mul,Matrix.sum_mul,trace_sum,trace_sum,Complex.re_sum,Complex.re_sum,
    Finset.mul_sum,← Finset.sum_add_distrib]
  unfold readoutRisk
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : A i
  · rw [min_eq_left h]
    simp only [G,D,ite_eq_left h, Matrix.zero_mul,trace_zero,Complex.zero_re,
      mul_zero,add_zero,testRow]
  · rw [min_eq_right ((lt_of_not_ge h).le)]
    simp only [G,D,ite_eq_right h, Matrix.zero_mul,trace_zero,Complex.zero_re,
      zero_add,testRow]

end QuantumCommon
