import BridgeAudit

noncomputable section
namespace WordFixed
open Matrix QuantumCommon QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Orthogonally project onto the common fixed space. For two support projections this
is their meet, whether or not they commute. -/
theorem support_meet (P Q : Sq I) :
    ∃ R : Sq I, R.IsHermitian ∧ R * R = R ∧ P * R = R ∧ Q * R = R ∧
      ∀ x : I → ℂ, P *ᵥ x = x → Q *ᵥ x = x → R *ᵥ x = x := by
  let W := LinearMap.ker (P.mulVecLin - LinearMap.id) ⊓
    LinearMap.ker (Q.mulVecLin - LinearMap.id)
  have mem (x : I → ℂ) : x ∈ W ↔ P *ᵥ x = x ∧ Q *ᵥ x = x := by
    change (P *ᵥ x - x = 0 ∧ Q *ᵥ x - x = 0) ↔ _
    rw [sub_eq_zero, sub_eq_zero]
  refine ⟨arcOrbitProj W, arcOrbitProj_hermitian W, arcOrbitProj_idem W, ?_, ?_, ?_⟩
  · apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec]
    exact ((mem _).mp (arcOrbitProj_mem W _)).1
  · apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec]
    exact ((mem _).mp (arcOrbitProj_mem W _)).2
  · intro x hp hq
    exact arcOrbitProj_fix ((mem x).mpr ⟨hp,hq⟩)

end WordFixed
#print axioms WordFixed.support_meet
