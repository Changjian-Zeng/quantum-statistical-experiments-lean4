import QuantumSpectral.FarThresholdCount
import QuantumSpectral.FarThresholdCompact
import QuantumSpectral.LatitudeExact

/-! Pointwise cuts do not imply simultaneous removal of an uncountable latitude. -/
noncomputable section
namespace QuantumSpectral
open Matrix Set
open scoped MatrixOrder ComplexOrder

variable {a b r : ℝ} {G : Set (Space 2)}

private theorem flat_qubit : StateFamily (flatStates 2) ∧ IsCompact (flatStates 2) := by
  have st : StateFamily (flatStates 2) :=
    ⟨⟨phaseState 0,phase_positive 0,phase_center_trace⟩,fun _ hx => hx⟩
  have eq : closure (flatStates 2) = flatStates 2 :=
    Subset.antisymm (fun X h => st.closed_family.2 X h) subset_closure
  exact ⟨st,eq ▸ st.compact_closure⟩

private theorem latitude_cuts (h : a^2+b^2=1) (hb : 0 < b)
    (sub : G ⊆ range (latitude a b)) (r e : ℝ) :
    ∀ B ∈ augmentedTests G r \ flatStates 2, ∃ f : Space 2 → ℝ, Trial 2 1 f ∧
      0 < f (Real.exp e • phaseState 0) ∧ f B = 0 := by
  rintro B ⟨hB,no⟩
  obtain ⟨Y,hy,rfl⟩ := hB.resolve_left no
  obtain ⟨test,pos,kill⟩ := latitude_test h (sub hy)
  have ht := test.trial
  refine ⟨_,ht,?_,?_⟩
  · rw [ht.exp_scale (phase_positive 0),pos]
    positivity
  · rw [ht.exp_scale ((latitude_family h).2 Y (sub hy)).1,kill,mul_zero]

private theorem latitude_scaled (st : StateFamily G) (cg : IsCompact G) (r : ℝ) :
    Real.exp (strongRate {phaseState 0} G r) • phaseState 0 ∈
      bareRegion (augmentedTests G r) :=
  ⟨(phase_positive 0).smul (Real.exp_pos _).le,
    (strong_power (X := phaseState 0) ⟨phase_positive 0,phase_center_trace⟩ st cg r _).1.mp le_rfl⟩

private theorem flat_trace_rate {e : ℝ}
    (h : Real.exp e • phaseState 0 ∈ bareRegion (flatStates 2)) : e ≤ 0 := by
  have t := bareRegion_trace flat_qubit.1 h
  rwa [trace_smul,phase_center_trace,Complex.smul_re,Complex.one_re,
    smul_eq_mul,mul_one,Real.exp_le_one_iff] at t

/-- Every nonempty compact countable selection has exponent zero, regardless
of its accumulation points or the real threshold. -/
theorem latitude_countable_rate (h : a^2+b^2=1) (hb : 0 < b)
    (sub : G ⊆ range (latitude a b)) (cg : IsCompact G) (co : G.Countable)
    (ng : G.Nonempty) (r : ℝ) : strongRate {phaseState 0} G r = 0 := by
  have st : StateFamily G := ⟨ng,fun Y hy => (latitude_family h).2 Y (sub hy)⟩
  have d : (augmentedTests G r \ flatStates 2).Countable :=
    (co.image (fun Z => Real.exp r • Z)).mono (fun _ hY => hY.1.resolve_left hY.2)
  refine le_antisymm (flat_trace_rate ?_) (rate_nonneg phase_center_family st r)
  exact omit_countable (augmented_compact st cg r) flat_qubit.2
    (fun Y hy => augmented_pos st r ⟨Y,hy⟩) (fun _ hy => hy.1)
    (flat_qubit.1.1.mono subset_union_left) d (latitude_cuts h hb sub r _)
    (latitude_scaled st cg r)

/-- The difference itself is uncountable. Both compact families are nonempty
and positive, and each omitted matrix has its own degree-one cut. -/
theorem latitude_omit_obstruction (h : a^2+b^2=1) (ha : 0 < a) (hb : 0 < b)
    (hr : Real.exp (-r) < a^2) :
    let T := range (latitude a b)
    let E := augmentedTests T r
    let F := flatStates 2
    let M := Real.exp (strongRate {phaseState 0} T r) • phaseState 0
    IsCompact E ∧ IsCompact F ∧ (∀ Y ∈ E, Y.PosSemidef) ∧ (∀ Y ∈ F, Y.PosSemidef) ∧
    E.Nonempty ∧ F.Nonempty ∧
    (∀ B ∈ E \ F, ∃ f : Space 2 → ℝ, Trial 2 1 f ∧ 0 < f M ∧ f B = 0) ∧
    M ∈ bareRegion E ∧ M ∉ bareRegion F ∧ ¬ (E \ F).Countable := by
  intro T E F M
  have st : StateFamily T := latitude_family h
  have ct : IsCompact T := isCompact_range (latitude_continuous a b)
  have ce : IsCompact E := augmented_compact st ct r
  have pe : ∀ Y ∈ E, Y.PosSemidef := fun Y hy => augmented_pos st r ⟨Y,hy⟩
  have pf : ∀ Y ∈ F, Y.PosSemidef := fun _ hy => hy.1
  have ne : E.Nonempty := flat_qubit.1.1.mono subset_union_left
  have cuts := latitude_cuts h hb (Subset.refl T) r (strongRate {phaseState 0} T r)
  have hit : M ∈ bareRegion E := latitude_scaled st ct r
  have miss : M ∉ bareRegion F := fun w => (latitude_split h ha hb hr).1.not_ge
    (flat_trace_rate w)
  exact ⟨ce,flat_qubit.2,pe,pf,ne,flat_qubit.1.1,cuts,hit,miss,
    fun d => miss (omit_countable ce flat_qubit.2 pe pf ne d cuts hit)⟩

end QuantumSpectral

#print axioms QuantumSpectral.latitude_countable_rate
#print axioms QuantumSpectral.latitude_omit_obstruction
