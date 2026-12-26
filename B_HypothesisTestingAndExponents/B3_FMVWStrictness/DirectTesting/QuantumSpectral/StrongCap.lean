import QuantumSpectral.StrongPost
import QuantumSpectral.StrongBase

namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder

/-- A positive test bounded by one on tensor powers of subnormalized states
has a physical realization after a uniform rescaling. -/
theorem trial_cap {m n : ℕ} {f : Space m → ℝ} (hf : Trial m n f)
    (h : ∀ Z : Space m, sq Z ≤ 1 → f (Z*Zᴴ) ≤ 1) :
    ∃ g, Readout m n g ∧ ∀ X : Space m, X.PosSemidef → overhead m n * g X = f X := by
  obtain ⟨A,ha,e⟩ := hf
  obtain ⟨B,hb,sb,_,pair⟩ := sym_positive (m := m) (n := n) ha
  have eq (X : Space m) (hx : X.PosSemidef) :
      expectation (matTensorPow X n) B = f X := by
    rw [e X hx]
    unfold expectation
    rw [Matrix.trace_mul_comm, pair _ (matTensorPow_mem_symSubalg X n), Matrix.trace_mul_comm]
  have upper (Z : Space m) (hz : sq Z ≤ 1) :
      expectation (matTensorPow (Z*Zᴴ) n) B ≤ 1 := by
    rw [eq _ (posSemidef_self_mul_conjTranspose Z)]
    exact h Z hz
  have eff := post_effect hb sb upper
  have pos : 0 < overhead m n := by unfold overhead; positivity
  refine ⟨fun X => expectation (matTensorPow X n) ((overhead m n)⁻¹ • B),
    ⟨_,eff,fun _ _ => rfl⟩,fun X hx => ?_⟩
  simp only [← eq X hx, expectation, Matrix.mul_smul, trace_smul, Complex.smul_re,
    smul_eq_mul, mul_inv_cancel_left₀ pos.ne']

end QuantumSpectral
