import OuterComparison.OuterOptimum
import OuterComparison.OrderCutTest
import OuterComparison.OuterPrepareClass
import OuterComparison.OuterCutRatio

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 1300000
variable {I J H τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype H] [DecidableEq H] {X : τ → Sq I} {Y Z : τ → Sq J} {K : τ → Sq H}
    {P : Sq I} {Q : Sq J} {o : τ} {D : Sq J}

def OuterCheck (C : τ → Sq I) (B : τ → Sq J) : Prop :=
  (∀ i, (B i).trace.re ≤ (C i).trace.re) ∧
    ∀ i j, (C j).trace.re • B i = (C i).trace.re • B j

theorem outer_finite_criterion (m : OuterModel X Y o P Q) :
    Exact X Y ↔ OuterCheck (fun i => P * X i * P) (fun i => Q * Y i * Q) := by
  have hp := m.sourceProjection
  have hq := m.targetProjection
  refine (outer_criterion m).2.2.2.trans ?_
  have eq (i) : Q * (Q * Y i * Q) * Q = Q * Y i * Q := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hq.2.1, Matrix.mul_assoc, hq.2.1]
  refine Iff.trans ?_ (outer_shape_test (C := fun i => P * X i * P)
    (B := fun i => Q * Y i * Q) (fun i => (outer_mass_bounds (m.input i) hp.1 hp.2.1).1)
      (fun i => (outer_mass_bounds (m.target i) hq.1 hq.2.1).1) eq)
  constructor
  · rintro ⟨D,hd,e⟩
    exact ⟨D,hd.1,hd.2.2,hd.2.1,e⟩
  · rintro ⟨D,hd,he,ht,e⟩
    exact ⟨D,⟨hd,ht,he⟩,e⟩

theorem outer_pure_model (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hp : OuterProjection (X o) P) (pure : Y o * Y o = Y o)
    (comm : ∀ i, Commute (Y o) (Y i))
    (hc : ∀ i j, outerMass P X j • (P * X i * P) = outerMass P X i • (P * X j * P)) :
    OuterModel X Y o P (1-Y o) :=
  ⟨hx,hy,hp,outer_pure_projection (hy o) pure,
    (outer_source_test (C := fun i => P * X i * P)
      (fun i => (outer_mass_bounds (hx i) hp.1 hp.2.1).1)).mpr hc,
    fun i => outer_pure_target (hy o) pure (hy i) (comm i)⟩

theorem outer_sample_model : OuterModel anchorInput anchorGoal 0 outerSampleP outerSampleQ :=
  ⟨anchor_input_state,anchor_goal_state,outer_sample_source,outer_sample_target,
    ⟨outerSampleP,outer_sample_proportional⟩,outer_sample_interior⟩

theorem outer_sample_bound {r : ℝ} (hr : r ∈ outerBounds anchorInput anchorGoal
    anchor_goal_state 0) : 1/50 ≤ r := by
  obtain ⟨Z,hz,e,⟨H,f,d,K,hk,hs,h⟩,b⟩ := hr
  have v := outer_sample_model.targetProjection
  have c := outer_comparison anchor_input_state hz outer_sample_model.sourceProjection
    v.1 v.2.1 (by rw [e,v.2.2.1]) hk hs h
  obtain ⟨i,hi⟩ := outer_cut_example hz c.2
  exact hi.trans (b i)

theorem outer_strict_error_iff (m : OuterModel X Y o P Q) (ε : ℝ) :
    NearCommonReturn X Y m.target o ε ↔
      ∃ D : Sq J, ∃ hd : D ∈ outerDomain Q, ∀ i, outerError m D hd i < ε := by
  constructor
  · rintro ⟨H,f,d,K,hk,hs,Z,hz,e,b,h⟩
    obtain ⟨D,hd,c⟩ := outer_no_loss m hz e ⟨H,f,d,K,hk,hs,h⟩
    exact ⟨D,hd,fun i => (c i).trans_lt (b i)⟩
  · rintro ⟨D,hd,b⟩
    obtain ⟨H,f,d,K,hk,hs,h⟩ := outer_exact_return o m.input (outer_model_prepare m hd)
    refine ⟨H,f,d,K,hk,hs,_,outer_model_state m hd,?_,?_,h⟩
    · rw [outer_mass_origin m,outer_mix_zero]
    · intro i
      exact (outer_error_formula m hd i).trans_lt (b i)

theorem outer_strict_minimum [Fintype τ] (m : OuterModel X Y o P Q) {r : ℝ}
    (hr : IsLeast (outerBounds X Y m.target o) r) (ε : ℝ) :
    NearCommonReturn X Y m.target o ε ↔ r < ε := by
  rw [outer_strict_error_iff m]
  constructor
  · rintro ⟨D,hd,b⟩
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (outerError m D hd)
      ⟨o,Finset.mem_univ o⟩
    exact (hr.2 ((outer_bound_iff m _).mpr
      ⟨D,hd,fun j => hi j (Finset.mem_univ _)⟩)).trans_lt (b i)
  · intro h
    obtain ⟨D,hd,b⟩ := (outer_bound_iff m _).mp hr.1
    exact ⟨D,hd,fun i => (b i).trans_lt h⟩

end QuantumCommon
