import QuantumSpectral.LogLimit
import QuantumSpectral.LogDominance

noncomputable section
namespace QuantumSpectral
open MeasureTheory
open scoped MatrixOrder ComplexOrder

variable {K : Type} [MeasurableSpace K] {m : ℕ} {A : K → Space m} {C : Space m}

/-- The measure is common to all ratios. The null set may depend on the ratio. -/
def ExactLogDom (A : K → Space m) (C : Space m) : Prop :=
  ∃ μ : ProbabilityMeasure K, ∀ v ∈ ratios A C, ExactLog (μ : Measure K) v

theorem ExactLog.one_le_integral {μ : Measure K} [IsProbabilityMeasure μ] {v : K → ℝ}
    (h : ExactLog μ v) (hv : Integrable v μ) : 1 ≤ ∫ x, v x ∂μ := by
  have b := h.2.2.trans (integral_mono_ae h.2.1 (hv.sub (integrable_const (1 : ℝ)))
    (h.1.mono fun _ hx => Real.log_le_sub_one_of_pos hx))
  rw [integral_sub' hv (integrable_const _), integral_const, probReal_univ, one_smul] at b
  exact sub_nonneg.mp b

variable [TopologicalSpace K] [CompactSpace K] [BorelSpace K]

theorem log_ratios_iff (ka : Continuous A) (ha : ∀ i, (A i).PosSemidef)
    (μ : ProbabilityMeasure K) :
    (∀ v ∈ ratios A C, ∀ δ : ℝ, 0 < δ → 0 ≤ ∫ x, Real.log (v x + δ) ∂(μ : Measure K)) ↔
    ∀ v ∈ ratios A C, ExactLog (μ : Measure K) v :=
  forall_congr' fun v => forall_congr' fun hv =>
    log_limit_iff _ (ratio_cont ka ha v hv) (ratio_nn ha v hv)

theorem log_dom_iff_exact (ka : Continuous A) (ha : ∀ i, (A i).PosSemidef) :
    LogDom A C ↔ ExactLogDom A C :=
  exists_congr fun μ => log_ratios_iff ka ha μ

theorem exact_log_dominance [T2Space K] [Nonempty K] (ka : Continuous A)
    (ha : ∀ i, (A i).PosSemidef) : TrialMax A C ↔ ExactLogDom A C :=
  (log_dominance ka ha).trans (log_dom_iff_exact ka ha)

/-- Arithmetic inequalities for precisely the same measure, including tests
whose value on the target is zero. -/
theorem exact_log_trials (ka : Continuous A) (ha : ∀ i, (A i).PosSemidef)
    (μ : ProbabilityMeasure K) (h : ∀ v ∈ ratios A C, ExactLog (μ : Measure K) v) :
    ∀ n : ℕ, ∀ f : Space m → ℝ, Trial m n f → f C ≤ ∫ x, f (A x) ∂(μ : Measure K) := by
  intro n f hf
  rcases le_or_gt (f C) 0 with hn | hp
  · exact hn.trans (integral_nonneg fun x => hf.nonneg (ha x))
  have hv : (fun x => f (A x) / f C) ∈ ratios A C := ⟨n, f, hf, hp, fun _ => rfl⟩
  have k := (h _ hv).one_le_integral ((ratio_cont ka ha _ hv).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))
  rw [integral_div] at k
  exact (one_le_div hp).mp k

theorem ExactLogDom.measured (h : ExactLogDom A C) (ka : Continuous A)
    (ha : ∀ i, (A i).PosSemidef) : Measured A C := by
  obtain ⟨μ, hμ⟩ := h
  exact ⟨μ, exact_log_trials ka ha μ hμ⟩

end QuantumSpectral
