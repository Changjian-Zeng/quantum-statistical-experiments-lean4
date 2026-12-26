import PinnedFlag
import QuantumCommon.Join
import QuantumCommon.Matched
import QuantumCommon.Reuse

noncomputable section
namespace PinnedRates.Faithful
open JointGrid (Packet)
open Matrix QuantumCommon QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker

variable {X Y Z T : Packet (Fin 2)}

def Mutual (X Y : Packet (Fin 2)) : Prop := Exact X.val Y.val ∧ Exact Y.val X.val

theorem pair_sum (h : Exact X.val Y.val) (g : Exact Z.val T.val) :
    Exact (X.sum Z).val (Y.sum T).val := by
  obtain ⟨Φ, p⟩ := h
  obtain ⟨Ψ, q⟩ := g
  refine ⟨JointLift.sumChannel Φ Ψ, fun i => ?_⟩
  change (JointLift.sumChannel Φ Ψ).apply (fromBlocks (X.val i) 0 0 (Z.val i)) =
    fromBlocks (Y.val i) 0 0 (T.val i)
  rw [JointLift.sum_apply]
  change fromBlocks (Φ.apply (X.val i)) 0 0 (Ψ.apply (Z.val i)) = _
  rw [p, q]

theorem pair_prod (h : Exact X.val Y.val) (g : Exact Z.val T.val) :
    Exact (X.prod Z).val (Y.prod T).val := exact_kron h g

theorem pair_reindex (e : X.D ≃ Y.D)
    (h : ∀ i, (Y.val i).submatrix e e = X.val i) : Mutual X Y := by
  refine ⟨⟨relabel e (Equiv.refl Y.D) (CPTPMap.id Y.D), fun i => ?_⟩,
    ⟨relabel (Equiv.refl Y.D) e (CPTPMap.id Y.D), fun i => ?_⟩⟩
  · rw [← h, relabel_apply, CPTPMap.id_apply]
    <;> rfl
  · have g := relabel_apply (Equiv.refl Y.D) e (CPTPMap.id Y.D) (Y.val i)
    rw [CPTPMap.id_apply, h] at g
    exact g

theorem pair_trace (h : Exact X.val Y.val) (i : Fin 2) :
    (X.val i).trace = (Y.val i).trace := by
  obtain ⟨Φ, p⟩ := h
  rw [← p, Φ.apply_trace]

end PinnedRates.Faithful

#print axioms PinnedRates.Faithful.Mutual
#print axioms PinnedRates.Faithful.pair_sum
#print axioms PinnedRates.Faithful.pair_prod
#print axioms PinnedRates.Faithful.pair_reindex
#print axioms PinnedRates.Faithful.pair_trace
