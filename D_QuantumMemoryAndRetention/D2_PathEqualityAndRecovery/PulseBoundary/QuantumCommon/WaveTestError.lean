import QuantumCommon.SignedTest

/-! One-sided test errors and sums of effects. -/
namespace QuantumCommon
open Matrix
open scoped ComplexOrder MatrixOrder

variable {F : Type} [Fintype F] [DecidableEq F]
  {R Z Y : Matrix F F ℂ} {ε a : ℝ}

def waveError (Z Y : Matrix F F ℂ) (ε : ℝ) : Prop :=
  ∀ M : Matrix F F ℂ, M.PosSemidef → M ≤ 1 →
    (M * Z).trace.re ≤ (M * Y).trace.re + ε

theorem wave_test_error (h : waveError Z Y ε) (ha : 0 ≤ a) (hr : R ≤ (a : ℂ) • Z)
    (M : Matrix F F ℂ) (hp : M.PosSemidef) (hm : M ≤ 1) :
    (M * R).trace.re ≤ a * ((M * Y).trace.re + ε) := by
  have hd := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hr)
  have ht := (Complex.le_def.mp (positive_trace_product hp hd).1).1
  rw [Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, smul_eq_mul, Complex.sub_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at ht
  exact (sub_nonneg.mp ht).trans (mul_le_mul_of_nonneg_left (h M hp hm) ha)

theorem wave_error_of_remainder
    (h : ∃ E : Matrix F F ℂ, E.PosSemidef ∧ Z ≤ Y + E ∧ E.trace.re ≤ ε) :
    waveError Z Y ε := by
  obtain ⟨E, he, hz, ht⟩ := h
  intro M hp hm
  have hd := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hz)
  have hs := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hm)
  have h₁ := (Complex.le_def.mp (positive_trace_product hp hd).1).1
  have h₂ := (Complex.le_def.mp (positive_trace_product hs he).1).1
  rw [Matrix.mul_sub, Matrix.mul_add, trace_sub, trace_add,
    Complex.sub_re, Complex.add_re, Complex.zero_re] at h₁
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, Complex.zero_re] at h₂
  exact (sub_nonneg.mp h₁).trans (add_le_add le_rfl ((sub_nonneg.mp h₂).trans ht))

theorem wave_error_sum {J : Type} [Fintype J] (h : waveError Z Y ε)
    (M : J → Matrix F F ℂ) (hp : ∀ j, (M j).PosSemidef) (hm : ∑ j, M j ≤ 1) :
    ∑ j, (M j * Z).trace.re ≤ (∑ j, (M j * Y).trace.re) + ε := by
  have hs : (∑ j, M j).PosSemidef := by
    apply Matrix.posSemidef_sum
    exact fun j _ => hp j
  simpa only [Matrix.sum_mul, trace_sum, Complex.re_sum] using h _ hs hm

end QuantumCommon
