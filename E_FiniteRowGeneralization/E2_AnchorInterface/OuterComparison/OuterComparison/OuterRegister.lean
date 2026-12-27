import OuterComparison.OuterMinimum
import OuterComparison.OuterDirectedGroups
import OuterComparison.OrderCutLabels
import OuterComparison.OuterControl

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 1300000
variable {I J H τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype H] [DecidableEq H] {X : τ → Sq I} {Y Z : τ → Sq J} {K : τ → Sq H}
    {P : Sq I} {Q : Sq J} {o : τ} {D : Sq J}
variable {G : Type} {g : τ → G} {F : G → Sq J}

/-- Every auxiliary support lies in the support of the protected row.
Within each class the non-protected rows have equal auxiliary support. -/
def OuterTagged (X : τ → Sq I) (o : τ) (g : τ → G) (Z : τ → Sq J) : Prop :=
  ∃ (H : Type) (_ : Fintype H) (_ : DecidableEq H) (K : τ → Sq H),
    (∀ i, IsQuantumState (K i)) ∧ (∀ i, supportedIn (K i) (K o)) ∧
    (∀ i j, i ≠ o → j ≠ o → g i = g j → supportedIn (K i) (K j)) ∧
    Exact (fun i => X i ⊗ₖ K i) (fun i => Z i ⊗ₖ K i)

theorem outer_register_exact [Fintype G] [DecidableEq G] [DecidableEq τ]
    (T : G → CPTPMap I J) (h : ∀ i, (T (g i)).apply (X i) = Z i)
    (k : ∀ a, (T a).apply (X o) = Z o) :
    Exact (fun i => X i ⊗ₖ outerRegister g o i) (fun i => Z i ⊗ₖ outerRegister g o i) := by
  obtain ⟨Φ,a,b⟩ := outer_control T
  refine ⟨Φ,fun i => ?_⟩
  dsimp only
  by_cases e : i = o
  · subst i
    rw [outerRegister,ite_eq_left rfl]
    exact b _ _ k _
  · rw [outerRegister,ite_eq_right e,outerLabel,a,h]

theorem outer_tagged_prepare [Fintype G] (hx : ∀ i, IsQuantumState (X i))
    (hp : OuterProjection (X o) P) (hr : IsQuantumState (Y o))
    (g : τ → G) (hf : ∀ a, F a ∈ outerDomain Q) :
    OuterTagged X o g (outerCandidate X Y o P g F) := by
  classical
  choose T hT using fun a => outer_prepare hx hp.1 hp.2.1 hr (hf a).1 (hf a).2.1
  refine ⟨G,inferInstance,inferInstance,outerRegister g o,outer_register_state g o,
    outer_register_cover g o,fun _ _ hi hj he => outer_register_same hi hj he,
    outer_register_exact T (fun i => hT (g i) i) ?_⟩
  intro a
  have s : (T a).apply (X o) = outerMix (Y o) (outerMass P X o) (F a) := hT a o
  rw [s,outerCandidate,outerMass,hp.2.2.1,trace_zero,Complex.zero_re,
    outer_mix_zero,outer_mix_zero]

structure OuterRows (X : τ → Sq I) (Y : τ → Sq J) (o : τ) (P : Sq I) (Q : Sq J) : Prop where
  input : ∀ i, IsQuantumState (X i)
  target : ∀ i, IsQuantumState (Y i)
  sourceProjection : OuterProjection (X o) P
  targetProjection : OuterProjection (Y o) Q
  interior : ∀ i, Y i = (1 - (Q * Y i * Q).trace.re) • Y o + Q * Y i * Q

theorem outer_tagged_allocation [Fintype G] (m : OuterRows X Y o P Q) (g : τ → G)
    (hg : ∀ i j, g i = g j →
      outerMass P X j • outerPart P X i = outerMass P X i • outerPart P X j) :
    OuterAllocation X Y o P Q g (OuterTagged X o g) := by
  refine ⟨m.input,m.target,m.sourceProjection,m.targetProjection,m.interior,
    fun _ hf => outer_tagged_prepare m.input m.sourceProjection (m.target o) g hf,?_⟩
  rintro Z hz e ⟨H,f,d,K,hk,hs,hw,h⟩
  have v := m.targetProjection
  exact outer_directed_groups m.input hz m.sourceProjection v.1 v.2.1
    (by rw [e,v.2.2.1]) hk hs g hw hg h

theorem outer_tagged_test [Fintype G] (m : OuterRows X Y o P Q) (g : τ → G)
    (hg : ∀ i j, g i = g j →
      outerMass P X j • outerPart P X i = outerMass P X i • outerPart P X j) :
    (OuterTagged X o g Y ↔ ∀ ε : ℝ, 0 < ε → OuterNear Y m.target o (OuterTagged X o g) ε) ∧
    (OuterTagged X o g Y ↔ (∀ i, outerMass Q Y i ≤ outerMass P X i) ∧
      ∀ i j, g i = g j →
        outerMass P X j • outerPart Q Y i = outerMass P X i • outerPart Q Y j) :=
  ⟨outer_levels_limit (outer_tagged_allocation m g hg),
   outer_allocation_test (outer_tagged_allocation m g hg)⟩

def OuterNested (X : τ → Sq I) (o : τ) (Z : τ → Sq J) : Prop :=
  ∃ (H : Type) (_ : Fintype H) (_ : DecidableEq H) (K : τ → Sq H),
    (∀ i, IsQuantumState (K i)) ∧ (∀ i, supportedIn (K i) (K o)) ∧
    Exact (fun i => X i ⊗ₖ K i) (fun i => Z i ⊗ₖ K i)

theorem outer_nested_iff : OuterNested X o Z ↔ OuterTagged X o id Z := by
  constructor
  · rintro ⟨H,f,d,K,hk,hs,h⟩
    refine ⟨H,f,d,K,hk,hs,?_,h⟩
    intro i j _ _ e
    change i = j at e
    subst j
    exact domain_of_le (by rw [sub_self]; exact PosSemidef.zero)
  · rintro ⟨H,f,d,K,hk,hs,_,h⟩
    exact ⟨H,f,d,K,hk,hs,h⟩

theorem outer_nested_allocation [Fintype τ] (m : OuterRows X Y o P Q) :
    OuterAllocation X Y o P Q id (OuterNested X o) := by
  have e : OuterNested X o (J := J) = OuterTagged X o id := funext fun _ =>
    propext outer_nested_iff
  rw [e]
  exact outer_tagged_allocation m id (fun i j h => by rw [show i = j from h])

theorem outer_nested_test [Fintype τ] (m : OuterRows X Y o P Q) :
    OuterNested X o Y ↔ ∀ i, outerMass Q Y i ≤ outerMass P X i := by
  rw [outer_allocation_test (outer_nested_allocation m)]
  exact ⟨And.left,fun h => ⟨h,fun i j e => by rw [show i = j from e]⟩⟩

end QuantumCommon
