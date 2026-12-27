import OuterComparison.OuterRegister
import OuterComparison.OrderCutResidual
import OuterComparison.OuterDirectedBound

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 1300000
variable {I J H τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype H] [DecidableEq H] {X : τ → Sq I} {Y Z : τ → Sq J} {K : τ → Sq H}
    {P : Sq I} {Q : Sq J} {o : τ} {D : Sq J}
def outerGap (X : τ → Sq I) (Y : τ → Sq J) (P : Sq I) (Q : Sq J) (i : τ) : ℝ :=
  max (outerMass Q Y i - outerMass P X i) 0

/-- The same classical auxiliary works for every admissible choice of blocks. -/
theorem outer_label_prepare [Fintype τ] [DecidableEq τ] (m : OuterRows X Y o P Q)
    {F : τ → Sq J} (hf : ∀ i, F i ∈ outerDomain Q) :
    Exact (fun i => X i ⊗ₖ outerRegister id o i)
      (fun i => outerCandidate X Y o P id F i ⊗ₖ outerRegister id o i) := by
  choose T hT using fun a => outer_prepare m.input m.sourceProjection.1 m.sourceProjection.2.1
    (m.target o) (hf a).1 (hf a).2.1
  refine outer_register_exact (g := id) (o := o) (Z := outerCandidate X Y o P id F)
    T (fun i => hT i i) ?_
  intro a
  have s : (T a).apply (X o) = outerMix (Y o) (outerMass P X o) (F a) := hT a o
  rw [s,outerCandidate,outerMass,m.sourceProjection.2.2.1,trace_zero,Complex.zero_re,
    outer_mix_zero,outer_mix_zero]

theorem outer_label_iff [Fintype τ] [DecidableEq τ] (m : OuterRows X Y o P Q) :
    OuterNested X o Y ↔ Exact (fun i => X i ⊗ₖ outerRegister id o i)
      (fun i => Y i ⊗ₖ outerRegister id o i) := by
  constructor
  · intro h
    obtain ⟨F,hf,b⟩ := (outer_nested_allocation m).reduce Y m.target rfl h
    have e : outerCandidate X Y o P id F = Y := by
      funext i
      rw [outerCandidate,outer_mix_formula,← b i]
      exact (m.interior i).symm
    have t := outer_label_prepare m hf
    rw [e] at t
    exact t
  · intro h
    exact ⟨τ,inferInstance,inferInstance,outerRegister id o,outer_register_state id o,
      outer_register_cover id o,h⟩

theorem outer_gap_lower (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hp : OuterProjection (X o) P) (hq : OuterProjection (Y o) Q)
    (hz : ∀ i, IsQuantumState (Z i)) (e : Z o = Y o) (h : OuterNested X o Z) :
    ∀ i, outerGap X Y P Q i ≤ traceDist (Z i) (Y i) (hz i).1.1 (hy i).1.1 := by
  obtain ⟨H,f,d,K,hk,hs,t⟩ := h
  exact outer_directed_bound hx hy hz hp hq.1 hq.2.1 (by rw [e,hq.2.2.1]) hk hs t

theorem outer_gap_attained [Fintype τ] [DecidableEq τ] (m : OuterRows X Y o P Q) :
    ∃ Z : τ → Sq J, ∃ hz : ∀ i, IsQuantumState (Z i), Z o = Y o ∧
      Exact (fun i => X i ⊗ₖ outerRegister id o i) (fun i => Z i ⊗ₖ outerRegister id o i) ∧
      ∀ i, traceDist (Z i) (Y i) (hz i).1.1 (m.target i).1.1 = outerGap X Y P Q i := by
  have a := outer_nested_allocation m
  choose F hf b using fun i => outer_residual_slack (p := outerMass P X i)
    (m.target o) (m.target i) m.targetProjection (m.interior i)
    (outer_mass_bounds (m.input i) m.sourceProjection.1 m.sourceProjection.2.1).2.1
  have hz := outer_candidate_state a hf
  have e := outer_candidate_origin a F
  have t := outer_gap_lower m.input m.target m.sourceProjection m.targetProjection hz e
    (a.prepare F hf)
  refine ⟨_,hz,e,outer_label_prepare m hf,fun i => le_antisymm ?_ (t i)⟩
  exact (outer_slack_iff (hz i) (m.target i) _).mpr (b i)

theorem outer_gap_test [Fintype τ] (m : OuterRows X Y o P Q) (r : ℝ) :
    (r ∈ outerLevels Y m.target o (OuterNested X o) ↔ ∀ i, outerGap X Y P Q i ≤ r) ∧
    (OuterNear Y m.target o (OuterNested X o) r ↔ ∀ i, outerGap X Y P Q i < r) := by
  classical
  obtain ⟨Z,hz,e,t,b⟩ := outer_gap_attained m
  have s : OuterNested X o Z :=
    ⟨τ,inferInstance,inferInstance,outerRegister id o,outer_register_state id o,
      outer_register_cover id o,t⟩
  have a {W : τ → Sq J} := outer_gap_lower (Z := W) m.input m.target m.sourceProjection m.targetProjection
  constructor
  · constructor
    · rintro ⟨W,hw,u,v,c⟩ i
      exact (a hw u v i).trans (c i)
    · intro h
      exact ⟨Z,hz,e,s,fun i => (b i).trans_le (h i)⟩
  · constructor
    · rintro ⟨W,hw,u,v,c⟩ i
      exact (a hw u v i).trans_lt (c i)
    · intro h
      exact ⟨Z,hz,e,s,fun i => (b i).trans_lt (h i)⟩

end QuantumCommon
