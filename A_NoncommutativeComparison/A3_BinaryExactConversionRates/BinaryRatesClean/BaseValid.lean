import ExtractSource

noncomputable section
namespace AnchorLift
open Matrix QuantumCommon QCert BlockDiagMemory WordFixed RegularBridge
open scoped MatrixOrder ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {Z : Fin 2 → Sq I}
    (hz : ∀ i, IsQuantumState (Z i))
    (hZ : LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)

include hz hZ

theorem base_meet : HasMeet Z := by
  have h : ∃ x, Z 0 *ᵥ x ≠ 0 := by
    by_contra! e
    have z : Z 0 = 0 := by
      apply Matrix.ext_of_mulVec_single
      intro i
      rw [e,Matrix.zero_mulVec]
    have t := (hz 0).2
    rw [z,Matrix.trace_zero] at t
    exact zero_ne_one t
  obtain ⟨x,p⟩ := h
  have m : Z 0 *ᵥ x ∈ LinearMap.range (Z 0).mulVecLin := ⟨x,rfl⟩
  exact ⟨_,p,arcOrbitProj_fix m,arcOrbitProj_fix (hZ m)⟩

theorem base_state (u : Charts Z) : IsQuantumState (baseState u) := by
  apply unembed u.hi
  rw [base_restore hz hZ]
  exact hz 0

end AnchorLift
#print axioms AnchorLift.base_meet
#print axioms AnchorLift.base_state
