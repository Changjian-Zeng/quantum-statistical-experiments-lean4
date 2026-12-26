import QuantumCommon.AltQuadHerm
import QuantumCommon.AltSlice

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000


variable {I : Type} [Fintype I] [DecidableEq I]

/-- The affine constant is charged against the prescribed trace. -/
def altSlack (f : Sq I → ℝ) (d ε : ℝ) : Sq I :=
  -(altQuadHerm f + ((f 0 + ε) / d) • (1 : Sq I))

omit [Fintype I] in
theorem altSlack_hermitian (f : Sq I → ℝ) (d ε : ℝ) : (altSlack f d ε).IsHermitian :=
  ((altQuadHerm_hermitian f).add
    ((isHermitian_one : (1 : Sq I).IsHermitian).smul (by simp [IsSelfAdjoint]))).neg

theorem altSlack_trace (f : Sq I → ℝ)
    (hf : ∀ x y (a b : ℝ), a + b = 1 → f (a • x + b • y) = a * f x + b * f y)
    {d : ℝ} (hd : 0 < d) (ε : ℝ) {C : Sq I} (hC : C ∈ altSlice I d) :
    (altSlack f d ε * C).trace.re = -ε - f C := by
  rw [altSlack,Matrix.neg_mul,Matrix.add_mul,Matrix.smul_mul,one_mul,trace_neg,trace_add,
    trace_smul,hC.2,Complex.neg_re,Complex.add_re,Complex.smul_re,Complex.ofReal_re,
    smul_eq_mul,div_mul_cancel₀ _ hd.ne',altQuadHerm_eq f hf C hC.1.isHermitian]
  ring

theorem altSlack_iff (f : Sq I → ℝ)
    (hf : ∀ x y (a b : ℝ), a + b = 1 → f (a • x + b • y) = a * f x + b * f y)
    {d : ℝ} (hd : 0 < d) (ε : ℝ) :
    (altSlack f d ε).PosSemidef ↔ ∀ C ∈ altSlice I d, f C ≤ -ε := by
  constructor
  · intro hp C hC
    have ht := altTrace_nonneg hp hC.1
    rwa [altSlack_trace f hf hd ε hC,sub_nonneg] at ht
  · intro h
    apply altSlice_psd (altSlack_hermitian f d ε) hd
    intro C hC
    rw [altSlack_trace f hf hd ε hC,sub_nonneg]
    exact h C hC

end QuantumCommon
