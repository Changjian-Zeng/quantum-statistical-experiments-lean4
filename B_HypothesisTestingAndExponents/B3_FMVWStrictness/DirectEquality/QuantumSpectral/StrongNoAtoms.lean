import QuantumSpectral.StrongHull
import QuantumSpectral.StrongEquatorGrid

namespace QuantumSpectral
open Set MeasureTheory
open scoped MatrixOrder ComplexOrder

/-- An endpoint prior cannot concentrate on any finite subset of the
augmented family. This permits individual atoms. -/
theorem equator_prior_not_finite {r : ℝ} (hr : Real.log 2 < r) :
    let K := ↥(augmentedTests equator r)
    let _ : MeasurableSpace K := borel _
    ∀ μ : ProbabilityMeasure K,
      (∀ (n : ℕ) (f : Space 2 → ℝ), Trial 2 n f →
        f (Real.exp (r - Real.log 2) • phaseState 0) ≤ ∫ x, f x.val ∂(μ : Measure K)) →
      ¬ ∃ u : Set K, u.Finite ∧ ∀ᵐ x ∂(μ : Measure K), x ∈ u := by
  intro K mK μ h
  rintro ⟨u,fin,ae⟩
  let _ : BorelSpace K := ⟨rfl⟩
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp
    (augmented_compact equator_family equator_compact r)
  obtain ⟨Y,hY⟩ := equator_family.1
  have cover (x : ↥u) : ∃ Z ∈ equator,
      x.val.val ∈ flatStates 2 ∨ x.val.val = Real.exp r • Z := by
    rcases x.val.property with hx|⟨Z,hZ,e⟩
    · exact ⟨Y,hY,Or.inl hx⟩
    · exact ⟨Z,hZ,Or.inr e.symm⟩
  choose Q hQ casesQ using cover
  let F := insert Y (range Q)
  have sub : F ⊆ equator := by
    rintro _ (rfl|⟨i,rfl⟩)
    · exact hY
    · exact hQ i
  have _ : Finite ↥u := fin.to_subtype
  have finF : F.Finite := (finite_range Q).insert Y
  have fam : StateFamily F := ⟨⟨Y,mem_insert _ _⟩, fun Z hz => equator_family.2 Z (sub hz)⟩
  let n := F.ncard + 1
  have gap := equator_grid_gap sub finF (Nat.succ_pos F.ncard) (Nat.le_succ _) hr
  obtain ⟨f,hf,lo,hi⟩ := best_realized phase_center_family fam n r
  have bound : ∀ᵐ x ∂(μ : Measure K), f x.val ≤ 1 := by
    filter_upwards [ae] with x hx
    rcases casesQ ⟨x,hx⟩ with hflat|e
    · exact (hf.bounds hflat.1 hflat.2).2
    · change x.val = Real.exp r • Q ⟨x,hx⟩ at e
      rw [e,hf.trial.exp_scale (equator_family.2 _ (hQ ⟨x,hx⟩)).1]
      exact (exp_equiv n r _).mpr (hi _ (mem_insert_of_mem _ (mem_range_self _)))
  have cont : Continuous (fun x : K => f x.val) :=
    hf.trial.continuous continuous_subtype_val (augmented_pos equator_family r)
  have integ : Integrable (fun x : K => f x.val) (μ : Measure K) :=
    cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have upper : f (Real.exp (r - Real.log 2) • phaseState 0) ≤ 1 := by
    refine (h n f hf.trial).trans ?_
    simpa using integral_mono_ae integ (integrable_const (1:ℝ)) bound
  rw [hf.trial.exp_scale (phase_positive 0)] at upper
  apply gap.not_ge
  rw [equator_best,max_eq_right (sub_nonneg.mpr hr.le)]
  exact (lo _ (mem_singleton _)).trans ((exp_equiv n _ _).mp upper)

end QuantumSpectral
