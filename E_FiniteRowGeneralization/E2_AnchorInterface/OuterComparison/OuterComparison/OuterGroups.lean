import OuterComparison.OuterFinite
import OuterComparison.OrderCutGroups
import OuterComparison.OrderCutPartition
import OuterComparison.OuterCutSupport
import OuterComparison.OuterCutGroups
import OuterComparison.OuterPrepareMany

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 1300000
variable {I J H τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype H] [DecidableEq H] {X : τ → Sq I} {Y Z : τ → Sq J} {K : τ → Sq H}
    {P : Sq I} {Q : Sq J} {o : τ} {D : Sq J}
variable {G : Type} {g : τ → G} {F : G → Sq J}

def outerPart (P : Sq I) (X : τ → Sq I) (i : τ) := P * X i * P

def OuterClasses (C : τ → Sq I) (g : τ → G) : Prop :=
  (∀ i j, g i = g j → (C j).trace.re • C i = (C i).trace.re • C j) ∧
    ∀ i j, g i ≠ g j → C i * C j = 0

def OuterTest (C : τ → Sq I) (B : τ → Sq J) : Prop :=
  (∀ i, (B i).trace.re ≤ (C i).trace.re) ∧
    ∀ i j, C i * C j ≠ 0 → (C j).trace.re • B i = (C i).trace.re • B j

structure OuterFrame (X : τ → Sq I) (Y : τ → Sq J) (o : τ) (P : Sq I) (Q : Sq J) : Prop where
  input : ∀ i, IsQuantumState (X i)
  target : ∀ i, IsQuantumState (Y i)
  sourceProjection : OuterProjection (X o) P
  targetProjection : OuterProjection (Y o) Q
  pairs : ∀ i j, outerPart P X i * outerPart P X j = 0 ∨
    outerMass P X j • outerPart P X i = outerMass P X i • outerPart P X j
  interior : ∀ i, Y i = (1 - (Q * Y i * Q).trace.re) • Y o + Q * Y i * Q

theorem outer_part_pos (hx : ∀ i, IsQuantumState (X i)) (hp : OuterProjection (X o) P) :
    ∀ i, (outerPart P X i).PosSemidef := fun i => (outer_mass_bounds (hx i) hp.1 hp.2.1).1

theorem outer_part_fixed (hp : OuterProjection (X o) P) (i : τ) :
    P * outerPart P X i * P = outerPart P X i := by
  unfold outerPart
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hp.2.1, Matrix.mul_assoc, hp.2.1]

theorem outer_classes (m : OuterFrame X Y o P Q) :
    ∃ g : τ → τ, OuterClasses (outerPart P X) g :=
  outer_partition (outer_part_pos m.input m.sourceProjection) m.pairs

theorem outer_group_measure [Fintype G] (m : OuterFrame X Y o P Q)
    (hg : OuterClasses (outerPart P X) g) (hf : ∀ a, F a ∈ outerDomain Q) :
    Exact X (fun i => outerMix (Y o) (outerMass P X i) (F (g i))) := by
  classical
  have hp := m.sourceProjection
  have h (i) : P * outerPart P X i = outerPart P X i := by
    unfold outerPart
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hp.2.1]
  obtain ⟨E,he,ee,orth,sub,hit⟩ := outer_cut_support g (outer_part_pos m.input hp) h hg.1 hg.2
  obtain ⟨u,v,w⟩ := outer_cut_groups (X := X) (g := g) hp.1 hp.2.1 he ee orth sub hit
  exact outer_prepare_many (g := g) (p := outerMass P X) m.input u v (m.target o)
    (fun a => (hf a).1) (fun a => (hf a).2.1) w

theorem outer_group_state (m : OuterFrame X Y o P Q) (hf : ∀ a, F a ∈ outerDomain Q)
    (g : τ → G) (i : τ) :
    IsQuantumState (outerMix (Y o) (outerMass P X i) (F (g i))) :=
  outer_prepared_state m.input m.sourceProjection.1 m.sourceProjection.2.1
    (m.target o) (hf (g i)).1 (hf (g i)).2.1 i

theorem outer_group_origin (m : OuterFrame X Y o P Q) (D : Sq J) :
    outerMix (Y o) (outerMass P X o) D = Y o := by
  rw [outerMass,m.sourceProjection.2.2.1,trace_zero,Complex.zero_re,outer_mix_zero]

theorem outer_group_fix (m : OuterFrame X Y o P Q) (Z : τ → Sq J) (i : τ) :
    Q * outerPart Q Z i * Q = outerPart Q Z i := by
  unfold outerPart
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, m.targetProjection.2.1,
    Matrix.mul_assoc, m.targetProjection.2.1]

theorem outer_group_reduce (m : OuterFrame X Y o P Q)
    (hg : OuterClasses (outerPart P X) g) (hz : ∀ i, IsQuantumState (Z i))
    (h : OuterRule (outerPart P X) (outerPart Q Z)) :
    ∃ F : G → Sq J, (∀ a, F a ∈ outerDomain Q) ∧
      ∀ i, Q * Z i * Q = outerMass P X i • F (g i) := by
  have v := m.targetProjection
  have hb : ∀ i, (outerPart Q Z i).PosSemidef :=
    fun i => (outer_mass_bounds (hz i) v.1 v.2.1).1
  obtain ⟨F,hf,e⟩ := outer_group_factor (outer_part_pos m.input m.sourceProjection)
    hb (outer_group_fix m Z) g hg.1 h
  exact ⟨F,fun a => ⟨(hf a).1,(hf a).2.2,(hf a).2.1⟩,e⟩

theorem outer_group_test_of_rule (m : OuterFrame X Y o P Q)
    (r : OuterRule (outerPart P X) (outerPart Q Y)) :
    OuterTest (outerPart P X) (outerPart Q Y) := by
  obtain ⟨g,hg⟩ := outer_classes m
  have t := outer_group_rule (outer_part_pos m.input m.sourceProjection)
    (outer_part_pos m.target m.targetProjection) (outer_part_fixed m.targetProjection) g hg.1 r
  exact ⟨t.1,fun i j h => t.2 i j (by by_contra e; exact h (hg.2 _ _ e))⟩

theorem outer_group_exact [Fintype G] (m : OuterFrame X Y o P Q)
    (hg : OuterClasses (outerPart P X) g)
    (t : OuterTest (outerPart P X) (outerPart Q Y)) : Exact X Y := by
  have hc := outer_part_pos m.input m.sourceProjection
  have hb := outer_part_pos m.target m.targetProjection
  obtain ⟨F,hf,e⟩ := (outer_group_test hc hb (outer_part_fixed m.targetProjection) g).mpr
    ⟨t.1,outer_partition_cross hc hb t.1 g hg.1 t.2⟩
  have h : (fun i => outerMix (Y o) (outerMass P X i) (F (g i))) = Y := by
    funext i
    rw [outer_mix_formula]
    have k : Q * Y i * Q = outerMass P X i • F (g i) := e i
    rw [← k]
    exact (m.interior i).symm
  exact h ▸ outer_group_measure m hg (F := F) (fun a => ⟨(hf a).1,(hf a).2.2,(hf a).2.1⟩)

theorem outer_group_criterion [Fintype τ] (m : OuterFrame X Y o P Q) :
    (Exact X Y ↔ OuterReturn X Y) ∧
    (Exact X Y ↔ ∀ ε : ℝ, 0 < ε → NearCommonReturn X Y m.target o ε) ∧
    (Exact X Y ↔ OuterRule (outerPart P X) (outerPart Q Y)) ∧
    (Exact X Y ↔ OuterTest (outerPart P X) (outerPart Q Y)) := by
  obtain ⟨g,hg⟩ := outer_classes m
  have a := outer_exact_return (Y := Y) o m.input
  have b := outer_return_near (X := X) m.target o
  have c := outer_near_rule m.input m.target m.sourceProjection m.targetProjection
  have d := outer_group_test_of_rule m
  have e := outer_group_exact m hg
  exact ⟨⟨a,fun h => e (d (c (b h)))⟩,⟨fun h => b (a h),fun h => e (d (c h))⟩,
    ⟨fun h => c (b (a h)),fun h => e (d h)⟩,⟨fun h => d (c (b (a h))),e⟩⟩

end QuantumCommon
