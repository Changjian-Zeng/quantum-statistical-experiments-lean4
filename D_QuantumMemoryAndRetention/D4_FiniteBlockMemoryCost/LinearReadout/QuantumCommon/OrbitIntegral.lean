import QuantumCommon.OrbitScalar
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! An integral estimate for a finite family of tests on any measure space. -/
namespace QuantumCommon
open MeasureTheory

theorem orbit_integral {I : Type*} [MeasurableSpace I] {μ : Measure I}
    {T : Type} [Fintype T] {a : I → T → ℝ} {b : T → ℝ}
    {s e : I → ℝ} {L : ℝ} {k : ℕ}
    (hb : ∀ x, 0 ≤ b x) (hk : ∑ x, b x ≤ (k:ℝ))
    (hs : Integrable s μ) (he : Integrable e μ)
    (ha : ∀ x, Integrable (fun i => a i x) μ) (hL : 0 ≤ L)
    (hl : ∀ x, (∫ i, a i x ∂μ) ≤ L)
    (hw : 15/16 ≤ ∫ i, s i ∂μ) (hd : (∫ i, e i ∂μ) ≤ 1/16)
    (h : ∀ i u, 0 < u → u < 1 →
      (1-u)*s i ≤ (∑ x, a i x * b x) + (1/u-1)*e i) :
    (Real.sqrt (15/16) - 1/4)^2 ≤ L * (k:ℝ) ∧ 1/2 < L * (k:ℝ) := by
  have ht (x : T) (_ : x ∈ Finset.univ) :
      Integrable (fun i => a i x * b x) μ := (ha x).mul_const _
  have hf : Integrable (fun i => ∑ x, a i x * b x) μ := integrable_finsetSum _ ht
  have hsum : (∫ i, ∑ x, a i x * b x ∂μ) ≤ L * (k:ℝ) := by
    rw [integral_finsetSum _ ht]
    calc
      _ ≤ ∑ x, L * b x := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [integral_mul_const]
        exact mul_le_mul_of_nonneg_right (hl x) (hb x)
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hk hL
  apply orbit_scalar hw hd
  intro u hu hv
  have he' := he.const_mul (1/u-1)
  have hmono := integral_mono (hs.const_mul (1-u)) (hf.add he')
    (fun i => h i u hu hv)
  simp only [Pi.add_apply, integral_add hf he', integral_const_mul] at hmono
  exact hmono.trans (add_le_add_left hsum _)

end QuantumCommon
