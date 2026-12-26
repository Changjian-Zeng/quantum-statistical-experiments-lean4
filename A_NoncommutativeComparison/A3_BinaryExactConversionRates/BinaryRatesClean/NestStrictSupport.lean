import WeakSource
import NestStrictRanges

noncomputable section
namespace ArcRates
open Matrix QuantumCommon BlockDiagMemory QCert Filter Topology
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000
variable {G : Type} [Fintype G] [DecidableEq G] {ρ σ : Sq G}

variable {I : Type} [Fintype I] [DecidableEq I]
    {X : Fin 2 → Sq I} (hx : ∀ i, IsQuantumState (X i)) (e d : Set.Ioo (0:ℝ) 1)
include hx

theorem mixed_step (le : e ≤ d) :
    Exact (mixedTarget (X 0) (X 1) e.val) (mixedTarget (X 0) (X 1) d.val) := by
  rcases le.eq_or_lt with rfl | l
  · exact exact_id _
  obtain ⟨a,ha,eq⟩ := mix_twice (X 0) (X 1) e.property d.property l
  have h := source_mix (mixed_state (hx 0) (hx 1) e.property) ha
  change Exact (mixedTarget (X 0) (X 1) e.val)
    (binaryRows (firstMix (firstMix (X 0) (X 1) e.val) (X 1) a) (X 1)) at h
  rw [eq] at h
  exact h

end ArcRates
#print axioms ArcRates.mixed_step
