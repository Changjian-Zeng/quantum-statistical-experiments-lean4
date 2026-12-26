import QuantumCommon.MeanAdjoint
import QuantumCommon.MeanDualProjection
import QuantumCommon.MeanBlockTransition
import QuantumCommon.MeanBlockMoment

/-! One quadratic statistic decides reversibility along a given
channel on two spanning families of projections. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1400000
variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype τ] {P : τ → Sq I} {Q : τ → Sq J}

theorem mean_projection_iff (T : CPTPMap I J)
    (hp : ∀ i, (P i).PosSemidef) (hq : ∀ i, (Q i).PosSemidef)
    (ep : ∀ i, P i * P i = P i) (eq : ∀ i, Q i * Q i = Q i)
    (hs : (∑ i, P i).PosDef) (ht : (∑ i, Q i).PosDef)
    (hT : ∀ i, T.apply (P i) = Q i) :
    Exact Q P ↔ ∀ i j, (P i * P j).trace = (Q i * Q j).trace := by
  constructor
  · intro h
    exact projection_transition_eq hp hq ep eq ⟨T,hT⟩ h
  · intro h
    have hi := mean_dual_intertwine T P Q (fun i => (hp i).1) ep
      (fun i => (hq i).1) eq hT hs h
    obtain ⟨U,hr,_⟩ := mean_adjoint_recovery T hT ht hi
    exact ⟨U,hr⟩

theorem mean_projection_total_iff (T : CPTPMap I J)
    (hp : ∀ i, (P i).PosSemidef) (hq : ∀ i, (Q i).PosSemidef)
    (ep : ∀ i, P i * P i = P i) (eq : ∀ i, Q i * Q i = Q i)
    (hs : (∑ i, P i).PosDef) (ht : (∑ i, Q i).PosDef)
    (hT : ∀ i, T.apply (P i) = Q i) :
    Exact Q P ↔ ((∑ i, P i)^2).trace = ((∑ i, Q i)^2).trace := by
  rw [mean_projection_iff T hp hq ep eq hs ht hT]
  exact (projection_moment_iff (P:=P) (Q:=Q) (fun i j => by
    simpa only [hT] using projection_transition_le T (hp i) (hq i) (ep i) (eq i) (hT i) (hp j))).symm

end QuantumCommon
