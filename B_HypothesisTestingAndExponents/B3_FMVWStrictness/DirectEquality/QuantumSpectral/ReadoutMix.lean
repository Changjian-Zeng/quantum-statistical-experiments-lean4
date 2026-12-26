import QuantumSpectral.ReadoutOps

/-! Finite convex combinations use a single effect for all positive inputs. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder

variable {m n : ℕ} {ι : Type*} [Fintype ι] {F : ι → Space m → ℝ}

theorem readout_mix (hF : ∀ i, Readout m n (F i)) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    Readout m n (fun Z => ∑ i, w i * F i Z) := by
  unfold Readout at hF
  choose T hT eT using hF
  refine ⟨∑ i, w i • T i, ?_, fun Z hz => ?_⟩
  · exact (effect_convex (m^n)).sum_mem (fun i _ => hw i) hs (fun i _ => hT i)
  · simp only [expectation, Finset.mul_sum, trace_sum, Complex.re_sum, Matrix.mul_smul,
      trace_smul, Complex.smul_re, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => congrArg (w i * ·) (eT i Z hz)

theorem readout_avg [Nonempty ι] (hF : ∀ i, Readout m n (F i)) :
    Readout m n (fun Z => (∑ i, F i Z) / Fintype.card ι) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hs : ∑ _ : ι, (Fintype.card ι : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']
  simpa only [← Finset.mul_sum, div_eq_inv_mul] using
    readout_mix hF (fun _ => (inv_pos.mpr hn).le) hs

end QuantumSpectral
