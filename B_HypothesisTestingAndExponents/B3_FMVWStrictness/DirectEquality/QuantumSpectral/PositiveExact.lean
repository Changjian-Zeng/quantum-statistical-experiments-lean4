import QuantumSpectral.PositiveRadius
import QuantumSpectral.LogExact
import QuantumSpectral.StrongRigid

noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open ZeroInterDuality Set MeasureTheory Filter Topology
open scoped Matrix.Norms.Frobenius

theorem joint_exact {K : Type} [TopologicalSpace K] [T2Space K] [CompactSpace K]
    [Nonempty K] [MeasurableSpace K] [BorelSpace K] {A : K → Space m} {C : Space m}
    (ca : Continuous A) (ha : ∀ x, (A x).PosSemidef) (hc : C.PosSemidef) :
    TrialMax A C ↔ ∃ μ : ProbabilityMeasure K,
      (∀ v ∈ ratios A C, ExactLog (μ : Measure K) v) ∧
      ∀ n : ℕ, matTensorPow C n ≤ ∫ x, matTensorPow (A x) n ∂(μ : Measure K) := by
  rw [exact_log_dominance ca ha]
  exact ⟨fun ⟨μ,h⟩ => ⟨μ,h,(operator_measure_iff ca ha hc μ).mp
    (exact_log_trials ca ha μ h)⟩,fun ⟨μ,h,_⟩ => ⟨μ,h⟩⟩

theorem Positive.exact_prior {X : Space m} {T : Set (Space m)}
    (hx : X ∈ flatStates m) (ht : Positive.PositiveFamily T) (r a : ℝ) :
    let K := ↥(augmentedTests T r)
    let _ : MeasurableSpace K := borel _
    a ≤ strongRate {X} T r ↔ ∃ μ : ProbabilityMeasure K,
      (∀ v ∈ ratios (fun x : K => x.val) (Real.exp a • X), ExactLog (μ : Measure K) v) ∧
      ∀ n : ℕ, matTensorPow (Real.exp a • X) n ≤ ∫ x, matTensorPow x.val n ∂(μ : Measure K) := by
  let K := ↥(augmentedTests T r)
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (Positive.augmented_compact hx ht r)
  let _ : Nonempty K := ⟨⟨X,Or.inl hx⟩⟩
  let _ : MeasurableSpace K := borel _
  let _ : BorelSpace K := ⟨rfl⟩
  exact (Positive.strong_power hx ht r a).1.trans
    (joint_exact continuous_subtype_val (Positive.augmented_pos ht r)
       (hx.1.smul (Real.exp_pos a).le))

theorem equator_exact {r : ℝ} (hr : Real.log 2 < r) :
    let K := RingSpace r
    let _ : MeasurableSpace K := borel _
    ∃ ν : ProbabilityMeasure Circle, Measure.IsHaarMeasure (ν : Measure Circle) ∧
      NoAtoms ((ν.map (ringPoint r)) : Measure K) ∧
      ∀ μ : ProbabilityMeasure K,
        (∀ v ∈ ratios (fun x : K => x.val) (Real.exp (r-Real.log 2) • phaseState 0),
          ExactLog (μ : Measure K) v) ↔ μ = ν.map (ringPoint r) := by
  let K := RingSpace r
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp
    (augmented_compact equator_family equator_compact r)
  let _ : Nonempty K := ⟨ringPoint r 1⟩
  let _ : MeasurableSpace K := borel _
  let _ : BorelSpace K := ⟨rfl⟩
  obtain ⟨ν,haar,hn,uniq⟩ := unique_ring_prior hr
  have ca : Continuous (fun x : K => x.val) := continuous_subtype_val
  have ha := augmented_pos equator_family r
  have h := (exact_log_dominance (C := Real.exp (r-Real.log 2) • phaseState 0) ca ha).mp
    ((strong_power (X := phaseState 0) ⟨phase_positive 0,phase_center_trace⟩
      equator_family equator_compact r (r-Real.log 2)).1.mp (by rw [equator_rate]; exact le_max_right _ _))
  obtain ⟨τ,hτ⟩ := h
  have e := (uniq τ).mp (exact_log_trials ca ha τ hτ)
  exact ⟨ν,haar,hn,fun μ => ⟨fun hμ => (uniq μ).mp (exact_log_trials ca ha μ hμ),
    fun he => (he.trans e.symm).symm ▸ hτ⟩⟩

end QuantumSpectral
