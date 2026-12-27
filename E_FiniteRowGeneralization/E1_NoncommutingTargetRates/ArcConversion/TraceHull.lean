import TraceClosure
import TraceReadings

noncomputable section
namespace TraceHull
open Matrix QuantumCommon QCert BlockDiagMemory Real Filter Topology
open JointGrid CongruentForms OrderFamily PacketSystems
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1200000

variable {L J : Type} [Fintype L] [Fintype J] {b : L} {D : Packet L → ℝ}

def images (W : J → States L) : Set (J → ℝ) :=
  Set.range (fun a : Direct L => fun i => a.read (W i))

theorem block_sign (r : Tangent b D) (W : J → States L) :
    BlockSign (images W) (fun i => D (W i).val.val) := by
  intro a c h
  obtain ⟨X,hX⟩ := combine W a
  obtain ⟨Y,hY⟩ := combine W c
  have v : ∀ p : Direct L, p.read Y ≤ p.read X := by
    intro p
    rw [hY _ p.direction,hX _ p.direction]
    exact h _ ⟨p,rfl⟩
  have z := direct_compare r v
  exact (hY _ (tangent_direction r)).symm.trans_le (z.trans_eq (hX _ (tangent_direction r)))

theorem simultaneous (r : Tangent b D) (W : J → States L) :
    (fun i => D (W i).val.val) ∈ closure (sums (images W)) := by
  refine joint_closure ?_ (fun i => (tangent_direction r).nonneg (W i)) (block_sign r W)
  rintro _ ⟨p,rfl⟩ i
  exact p.direction.nonneg (W i)

theorem approximation (r : Tangent b D) (W : J → States L) {ε : ℝ} (he : 0 < ε) :
    ∃ (I : Type) (_ : Fintype I) (p : I → Direct L) (c : I → ℝ), (∀ i, 0 ≤ c i) ∧
      ∀ j, |D (W j).val.val - ∑ i, c i * (p i).read (W j)| < ε := by
  obtain ⟨v,⟨I,iI,A,c,h,hc,e⟩,q⟩ := Metric.mem_closure_iff.mp (simultaneous r W) ε he
  choose p hp using fun i => (show ∃ a : Direct L, (fun j => a.read (W j)) = A i from h i)
  refine ⟨I,iI,p,c,hc,fun j => ?_⟩
  have g := (dist_pi_lt_iff he).mp q j
  simpa only [Real.dist_eq,e,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← hp] using g

end TraceHull
