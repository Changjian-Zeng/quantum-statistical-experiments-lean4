import QuantumSpectral.StrongRadius
import QuantumSpectral.StrongNoAtoms
import QuantumSpectral.StrongPriorMin
import QuantumSpectral.StrongPriorGrid

noncomputable section
namespace QuantumSpectral
open Set MeasureTheory ZeroInterDuality
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

/-- A finite list may use the entire augmented family, including arbitrary
normalized density matrices. One common list and one vector of weights
must work up to the chosen length. -/
def prefixSizes (r : ℝ) (N : ℕ) : Set ℕ :=
  {k | ∃ P : Fin k → Space 2, (∀ i, P i ∈ augmentedTests equator r) ∧
    ∃ w : Fin k → ℝ, Prior w ∧ ∀ n ≤ N,
      MixedDom P (Real.exp (r-Real.log 2) • phaseState 0) n w}

theorem prefix_minimum {r : ℝ} (hr : Real.log 2 < r) (N : ℕ) :
    IsLeast (prefixSizes r N) (N+1) := by
  refine ⟨equator_prior_grid r N,?_⟩
  rintro k ⟨P,hp,w,hw,hd⟩
  exact equator_prior_min hr P hp hw (hd N le_rfl)

theorem no_fixed_list {r : ℝ} (hr : Real.log 2 < r) {k : ℕ} (P : Fin k → Space 2)
    (hp : ∀ i, P i ∈ augmentedTests equator r) :
    ¬ FixedDom P (Real.exp (r-Real.log 2) • phaseState 0) := by
  rintro ⟨w,hw,hd⟩
  exact (Nat.not_succ_le_self k) (equator_prior_min hr P hp hw (hd k))

/-- The full optimum has a common operator-valued domination certificate.
No probability measure providing it can concentrate on a finite set. -/
theorem equator_separation {r : ℝ} (hr : Real.log 2 < r) :
    let K := ↥(augmentedTests equator r)
    let _ : MeasurableSpace K := borel _
    let C := Real.exp (r-Real.log 2) • phaseState 0
    let dominates := fun μ : ProbabilityMeasure K => ∀ n : ℕ,
      matTensorPow C n ≤ ∫ x, matTensorPow x.val n ∂(μ : Measure K)
    (∀ N, IsLeast (prefixSizes r N) (N+1)) ∧ (∃ μ, dominates μ) ∧
      ∀ μ, dominates μ → ¬ ∃ u : Set K, u.Finite ∧ ∀ᵐ x ∂(μ : Measure K), x ∈ u := by
  let K := ↥(augmentedTests equator r)
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp
    (augmented_compact equator_family equator_compact r)
  let _ : Nonempty K := ⟨⟨phaseState 0, Or.inl ⟨phase_positive 0,phase_center_trace⟩⟩⟩
  let _ : MeasurableSpace K := borel _
  let _ : BorelSpace K := ⟨rfl⟩
  have hx : phaseState 0 ∈ flatStates 2 := ⟨phase_positive 0,phase_center_trace⟩
  have win := (strong_operator hx equator_family equator_compact r (r-Real.log 2)).mp
    (by rw [equator_rate]; exact le_max_right _ _)
  refine ⟨prefix_minimum hr,win,fun μ h => ?_⟩
  exact equator_prior_not_finite hr μ
    ((operator_measure_iff (A := fun x : K => x.val) continuous_subtype_val
      (augmented_pos equator_family r)
      ((phase_positive 0).smul (Real.exp_pos (r-Real.log 2)).le) μ).mpr h)

end QuantumSpectral
