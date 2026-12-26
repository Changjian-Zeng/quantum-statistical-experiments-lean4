import QuantumSpectral.DensityMeasure

/-! Tail and atom bounds with the squared Hilbert-Schmidt deviation as threshold. -/
namespace QuantumSpectral
open Matrix MeasureTheory ZeroInterDuality Filter Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

variable {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] [Nonempty K]
    {m n : ℕ} {A : K → Space m} {C : Space m} {δ : ℝ}

theorem density_tail (μ : ProbabilityMeasure K) (ka : Continuous A)
    (ha : ∀ x, (A x).PosSemidef) (hc : C.PosSemidef)
    (ta : ∀ x, (A x).trace = 1) (tc : C.trace = 1) (hn : 2 ≤ n)
    (h : (1-δ) • matTensorPow C n ≤ ∫ x, matTensorPow (A x) n ∂(μ : Measure K))
    {r : ℝ} (hr : 0 < r) :
    (μ : Measure K).real {x | r ≤ sq (A x-C)} ≤ δ*(1+sq C)/r := by
  have hi : Integrable (fun x => sq (A x-C)) (μ : Measure K) :=
    (continuous_deviation ka C).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have pos (x : K) : 0 ≤ sq (A x-C) := by rw [frobenius_square]; exact sq_nonneg _
  rw [le_div_iff₀ hr,mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall pos) hi r).trans
    (density_measure_refined μ ka ha hc ta tc hn h)

theorem density_fiber (μ : ProbabilityMeasure K) (ka : Continuous A)
    (ha : ∀ x, (A x).PosSemidef) (hc : C.PosSemidef)
    (ta : ∀ x, (A x).trace = 1) (tc : C.trace = 1) (hn : 2 ≤ n)
    (h : (1-δ) • matTensorPow C n ≤ ∫ x, matTensorPow (A x) n ∂(μ : Measure K))
    {X : Space m} (hx : X ≠ C) :
    (μ : Measure K).real {x | A x = X} ≤ δ*(1+sq C)/sq (X-C) := by
  have pos : 0 < sq (X-C) := by
    rw [frobenius_square]
    exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx)) 2
  refine (measureReal_mono ?_).trans (density_tail μ ka ha hc ta tc hn h pos)
  intro x e
  change A x = X at e
  change sq (X-C) ≤ sq (A x-C)
  rw [e]

theorem density_atom (μ : ProbabilityMeasure K) (ka : Continuous A)
    (ha : ∀ x, (A x).PosSemidef) (hc : C.PosSemidef)
    (ta : ∀ x, (A x).trace = 1) (tc : C.trace = 1) (hn : 2 ≤ n)
    (h : (1-δ) • matTensorPow C n ≤ ∫ x, matTensorPow (A x) n ∂(μ : Measure K))
    {x : K} (hx : A x ≠ C) :
    (μ : Measure K).real {x} ≤ δ*(1+sq C)/sq (A x-C) :=
  (measureReal_mono (singleton_subset_iff.mpr (show A x = A x from rfl))).trans
    (density_fiber μ ka ha hc ta tc hn h hx)

theorem density_exact_ae (μ : ProbabilityMeasure K) (ka : Continuous A)
    (ha : ∀ x, (A x).PosSemidef) (hc : C.PosSemidef)
    (ta : ∀ x, (A x).trace = 1) (tc : C.trace = 1) (hn : 2 ≤ n)
    (h : matTensorPow C n ≤ ∫ x, matTensorPow (A x) n ∂(μ : Measure K)) :
    ∀ᵐ x ∂(μ : Measure K), A x = C := by
  have hi : Integrable (fun x => sq (A x-C)) (μ : Measure K) :=
    (continuous_deviation ka C).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have pos (x : K) : 0 ≤ sq (A x-C) := by rw [frobenius_square]; exact sq_nonneg _
  have upper := density_measure_refined (δ := 0) μ ka ha hc ta tc hn (by simpa using h)
  rw [zero_mul] at upper
  have zero := (integral_eq_zero_iff_of_nonneg pos hi).mp
    (le_antisymm upper (integral_nonneg pos))
  filter_upwards [zero] with x hx
  change sq (A x-C) = 0 at hx
  simpa [frobenius_square, sub_eq_zero] using hx

end QuantumSpectral
