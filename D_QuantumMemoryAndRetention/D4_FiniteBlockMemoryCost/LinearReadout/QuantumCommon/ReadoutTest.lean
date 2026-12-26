import QuantumCommon.Core

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}
variable {F : Type} [Fintype F] [DecidableEq F]

open Real
open scoped Classical

variable {I : Type} [Fintype I]

def readoutLaw (M : I → Matrix F F ℂ) (v : F → ℂ) (i : I) :=
  (star v ⬝ᵥ (M i *ᵥ v)).re

theorem readout_sum {M : I → Matrix F F ℂ} (hs : ∑ i, M i = 1) (v w : F → ℂ) :
    (∑ i, star v ⬝ᵥ (M i *ᵥ w)) = star v ⬝ᵥ w := by
  rw [← dotProduct_sum, ← Matrix.sum_mulVec, hs, one_mulVec]

theorem readout_prob {M : I → Matrix F F ℂ} (hm : ∀ i, (M i).PosSemidef)
    (hs : ∑ i, M i = 1) {v : F → ℂ} (hv : ∑ t, ‖v t‖^2 = 1) :
    (∀ i, 0 ≤ readoutLaw M v i) ∧ ∑ i, readoutLaw M v i = 1 := by
  refine ⟨fun i => (hm i).re_dotProduct_nonneg v,?_⟩
  unfold readoutLaw
  rw [← Complex.re_sum,readout_sum hs]
  simp only [dotProduct,Pi.star_apply,mul_comm,Complex.star_def,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,← Complex.ofReal_sum,hv,Complex.ofReal_re]

omit [DecidableEq F] in
theorem readout_fidelity_term {M : Matrix F F ℂ} (h : M.PosSemidef) (v w : F → ℂ) :
    ‖star v ⬝ᵥ (M *ᵥ w)‖ ≤ Real.sqrt ((star v ⬝ᵥ (M *ᵥ v)).re *
      (star w ⬝ᵥ (M *ᵥ w)).re) := by
  rw [mul_comm]
  exact Real.le_sqrt_of_sq_le (psd_cauchy_schwarz h w v)

theorem readout_fidelity {M : I → Matrix F F ℂ} (hm : ∀ i, (M i).PosSemidef)
    (hs : ∑ i, M i = 1) (v w : F → ℂ) :
    ‖star v ⬝ᵥ w‖ ≤ ∑ i, Real.sqrt (readoutLaw M v i * readoutLaw M w i) := by
  rw [← readout_sum hs v w]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => readout_fidelity_term (hm i) v w)

end QuantumCommon
