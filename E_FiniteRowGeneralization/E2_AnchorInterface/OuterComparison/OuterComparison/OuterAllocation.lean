import OuterComparison.OuterGroups
import OuterComparison.OuterPrepareBound
import OuterComparison.OuterPrepareSlack

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 1300000
variable {I J H τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype H] [DecidableEq H] {X : τ → Sq I} {Y Z : τ → Sq J} {K : τ → Sq H}
    {P : Sq I} {Q : Sq J} {o : τ} {D : Sq J}
variable {G : Type} {g : τ → G} {F : G → Sq J}

variable {S : (τ → Sq J) → Prop}

def outerCandidate (X : τ → Sq I) (Y : τ → Sq J) (o : τ) (P : Sq I)
    (g : τ → G) (F : G → Sq J) (i : τ) :=
  outerMix (Y o) (outerMass P X i) (F (g i))

structure OuterAllocation (X : τ → Sq I) (Y : τ → Sq J) (o : τ) (P : Sq I) (Q : Sq J)
    (g : τ → G) (S : (τ → Sq J) → Prop) : Prop where
  input : ∀ i, IsQuantumState (X i)
  target : ∀ i, IsQuantumState (Y i)
  sourceProjection : OuterProjection (X o) P
  targetProjection : OuterProjection (Y o) Q
  interior : ∀ i, Y i = (1 - (Q * Y i * Q).trace.re) • Y o + Q * Y i * Q
  prepare : ∀ F : G → Sq J, (∀ a, F a ∈ outerDomain Q) → S (outerCandidate X Y o P g F)
  reduce : ∀ Z : τ → Sq J, (∀ i, IsQuantumState (Z i)) → Z o = Y o → S Z →
    ∃ F : G → Sq J, (∀ a, F a ∈ outerDomain Q) ∧ ∀ i, Q * Z i * Q = outerMass P X i • F (g i)

theorem outer_common_allocation [Fintype G] (m : OuterFrame X Y o P Q)
    (hg : OuterClasses (outerPart P X) g) :
    OuterAllocation X Y o P Q g (OuterReturn X) := by
  refine ⟨m.input,m.target,m.sourceProjection,m.targetProjection,m.interior,
    fun _ hf => outer_exact_return o m.input (outer_group_measure m hg hf),?_⟩
  rintro Z hz e ⟨H,f,d,K,hk,hs,h⟩
  have v := m.targetProjection
  exact outer_group_reduce m hg hz (outer_comparison m.input hz m.sourceProjection
    v.1 v.2.1 (by rw [e,v.2.2.1]) hk hs h)

theorem outer_candidate_state (m : OuterAllocation X Y o P Q g S)
    (hf : ∀ a, F a ∈ outerDomain Q) (i : τ) :
    IsQuantumState (outerCandidate X Y o P g F i) :=
  outer_prepared_state m.input m.sourceProjection.1 m.sourceProjection.2.1
    (m.target o) (hf (g i)).1 (hf (g i)).2.1 i

theorem outer_candidate_origin (m : OuterAllocation X Y o P Q g S) (F : G → Sq J) :
    outerCandidate X Y o P g F o = Y o := by
  rw [outerCandidate,outerMass,m.sourceProjection.2.2.1,trace_zero,Complex.zero_re,outer_mix_zero]

theorem outer_candidate_improve (m : OuterAllocation X Y o P Q g S)
    (hz : ∀ i, IsQuantumState (Z i)) (e : Z o = Y o) (h : S Z) :
    ∃ F : G → Sq J, ∃ hf : ∀ a, F a ∈ outerDomain Q,
      ∀ i, traceDist (outerCandidate X Y o P g F i) (Y i)
        (outer_candidate_state m hf i).1.1 (m.target i).1.1 ≤
        traceDist (Z i) (Y i) (hz i).1.1 (m.target i).1.1 := by
  obtain ⟨F,hf,t⟩ := m.reduce Z hz e h
  have v := m.targetProjection
  obtain ⟨T,hT⟩ := outer_refill v.1 v.2.1 (m.target o)
  refine ⟨F,hf,fun i => ?_⟩
  have a : T.apply (Z i) = outerCandidate X Y o P g F i := by
    rw [hT _ (hz i),t,outerCandidate,outer_mix_formula]
  have b : T.apply (Y i) = Y i := (hT _ (m.target i)).trans (m.interior i).symm
  simpa only [a,b] using row_channel_distance T (hz i) (m.target i)

theorem outer_allocation_test (m : OuterAllocation X Y o P Q g S) :
    S Y ↔ (∀ i, outerMass Q Y i ≤ outerMass P X i) ∧
      ∀ i j, g i = g j →
        outerMass P X j • outerPart Q Y i = outerMass P X i • outerPart Q Y j := by
  have k := outer_group_test (outer_part_pos m.input m.sourceProjection)
    (outer_part_pos m.target m.targetProjection) (outer_part_fixed m.targetProjection) g
  constructor
  · intro h
    obtain ⟨F,hf,t⟩ := m.reduce Y m.target rfl h
    exact k.mp ⟨F,fun a => ⟨(hf a).1,(hf a).2.2,(hf a).2.1⟩,t⟩
  · intro test
    obtain ⟨F,hf,t⟩ := k.mpr test
    have e : outerCandidate X Y o P g F = Y := by
      funext i
      have b : Q * Y i * Q = outerMass P X i • F (g i) := t i
      rw [outerCandidate,outer_mix_formula,← b]
      exact (m.interior i).symm
    exact e ▸ m.prepare F (fun a => ⟨(hf a).1,(hf a).2.2,(hf a).2.1⟩)

def outerLevels (Y : τ → Sq J) (hy : ∀ i, IsQuantumState (Y i)) (o : τ)
    (S : (τ → Sq J) → Prop) : Set ℝ :=
  {r | ∃ (Z : τ → Sq J) (hz : ∀ i, IsQuantumState (Z i)), Z o = Y o ∧ S Z ∧
    ∀ i, traceDist (Z i) (Y i) (hz i).1.1 (hy i).1.1 ≤ r}

def OuterNear (Y : τ → Sq J) (hy : ∀ i, IsQuantumState (Y i)) (o : τ)
    (S : (τ → Sq J) → Prop) (ε : ℝ) : Prop :=
  ∃ (Z : τ → Sq J) (hz : ∀ i, IsQuantumState (Z i)), Z o = Y o ∧ S Z ∧
    ∀ i, traceDist (Z i) (Y i) (hz i).1.1 (hy i).1.1 < ε

def OuterFeasible (X : τ → Sq I) (Y : τ → Sq J) (o : τ) (P : Sq I) (Q : Sq J)
    (g : τ → G) (r : ℝ) : Prop :=
  ∃ (F : G → Sq J) (U : τ → Sq J), (∀ a, F a ∈ outerDomain Q) ∧
    ∀ i, (U i).PosSemidef ∧ (U i - (outerCandidate X Y o P g F i - Y i)).PosSemidef ∧
      (U i).trace.re ≤ r

theorem outer_allocation_sdp (m : OuterAllocation X Y o P Q g S) (r : ℝ) :
    r ∈ outerLevels Y m.target o S ↔ OuterFeasible X Y o P Q g r := by
  constructor
  · rintro ⟨Z,hz,e,h,b⟩
    obtain ⟨F,hf,t⟩ := outer_candidate_improve m hz e h
    choose U hu using fun i =>
      (outer_slack_iff (outer_candidate_state m hf i) (m.target i) r).mp ((t i).trans (b i))
    exact ⟨F,U,hf,hu⟩
  · rintro ⟨F,U,hf,t⟩
    exact ⟨_,outer_candidate_state m hf,outer_candidate_origin m F,m.prepare F hf,fun i =>
      (outer_slack_iff (outer_candidate_state m hf i) (m.target i) r).mpr ⟨U i,t i⟩⟩

end QuantumCommon
