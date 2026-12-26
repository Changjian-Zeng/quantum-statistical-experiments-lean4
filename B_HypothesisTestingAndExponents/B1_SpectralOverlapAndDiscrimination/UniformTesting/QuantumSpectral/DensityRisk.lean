import QuantumSpectral.DensityMass

/-! Positive tests and the integrated operator inequality agree on a single block. -/
noncomputable section
namespace QuantumSpectral
open Matrix MeasureTheory ZeroInterDuality
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

variable {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] [Nonempty K]
    {m n : ℕ} {A : K → Space m} {C : Space m} {c : ℝ}

omit [Nonempty K] [T2Space K] in
private theorem compact_linear {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (μ : ProbabilityMeasure K) {F : K → E} (hf : Continuous F)
    (L : E →L[ℝ] ℝ) :
    L (∫ x, F x ∂(μ : Measure K)) = ∫ x, L (F x) ∂(μ : Measure K) :=
  (L.integral_comp_comm (hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace F))).symm

omit [Nonempty K] [T2Space K] in
theorem expectation_integral (μ : ProbabilityMeasure K) (ka : Continuous A) (T : Space m) :
    expectation (∫ x, A x ∂(μ : Measure K)) T =
      ∫ x, expectation (A x) T ∂(μ : Measure K) := by
  let L : Space m →L[ℝ] ℝ := LinearMap.toContinuousLinearMap {
    toFun := fun X => expectation X T
    map_add' := by
      intro X Y
      simp only [expectation, Matrix.add_mul, trace_add, Complex.add_re]
    map_smul' := by
      intro a X
      simp only [expectation, Matrix.smul_mul, trace_smul, Complex.smul_re, RingHom.id_apply] }
  exact compact_linear μ ka L

theorem integral_psd (μ : ProbabilityMeasure K) (ka : Continuous A)
    (ha : ∀ x, (A x).PosSemidef) :
    (∫ x, A x ∂(μ : Measure K)).PosSemidef := by
  obtain ⟨s,_,p,w,hw,e⟩ := atomic_barycenter μ A ka
  rw [e]
  exact sum_psd _ fun i => (ha (p i)).smul (hw.1 i)

private theorem scaled_order {X Y : Space m} (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    c • X ≤ Y ↔ ∀ T : Space m, T.PosSemidef → c * expectation X T ≤ expectation Y T := by
  rcases le_total 0 c with hp|hn
  · rw [test_order (hx.smul hp) hy]
    simp only [expectation, Matrix.smul_mul, trace_smul, Complex.smul_re, smul_eq_mul]
  · have minus : c • X ≤ 0 := by
      have h := (hx.smul (neg_nonneg.mpr hn)).nonneg
      rwa [neg_smul,neg_nonneg] at h
    exact iff_of_true (minus.trans hy.nonneg) (fun T ht =>
      (mul_nonpos_of_nonpos_of_nonneg hn (expectation_positive hx ht)).trans
        (expectation_positive hy ht))

theorem measure_trial_iff (μ : ProbabilityMeasure K) (ka : Continuous A)
    (ha : ∀ x, (A x).PosSemidef) (hc : C.PosSemidef) :
    c • matTensorPow C n ≤ (∫ x, matTensorPow (A x) n ∂(μ : Measure K)) ↔
      ∀ f : Space m → ℝ, Trial m n f →
        c * f C ≤ ∫ x, f (A x) ∂(μ : Measure K) := by
  have cont : Continuous (fun x => matTensorPow (A x) n) := (word_continuous n).comp ka
  have pos := integral_psd μ cont (fun x => tensor_positive (ha x) n)
  rw [scaled_order (tensor_positive hc n) pos]
  constructor
  · rintro h f ⟨T,ht,hf⟩
    have b := h T ht
    rw [expectation_integral μ cont T] at b
    simpa only [hf C hc,fun x => hf (A x) (ha x)] using b
  · intro h T ht
    rw [expectation_integral μ cont T]
    exact h (fun Z => expectation (matTensorPow Z n) T) ⟨T,ht,fun _ _ => rfl⟩

end QuantumSpectral
