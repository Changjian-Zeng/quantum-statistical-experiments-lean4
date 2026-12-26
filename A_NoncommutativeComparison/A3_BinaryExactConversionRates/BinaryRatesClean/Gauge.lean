import PTP

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Matrix
open scoped Kronecker ComplexOrder
namespace QCert

abbrev I27 := I9 × I3

def swapLast (I : Type) : Equiv.Perm ((I × I) × I) where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Transpose the whole matrix and then permute the two final factors. -/
def transposeSwap (I : Type) : Sq ((I × I) × I) →ₗ[ℂ] Sq ((I × I) × I) where
  toFun M := Mᵀ.submatrix (swapLast I) (swapLast I)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem transposeSwap_ptp (I : Type) [Fintype I] : PTP (transposeSwap I) := by
  constructor
  · intro M hp
    exact hp.transpose.submatrix (swapLast I)
  · intro M
    exact Equiv.sum_comp (swapLast I) (fun i => M i i)

theorem transposeSwap_twice {I : Type} (M : Sq ((I × I) × I)) :
    transposeSwap I (transposeSwap I M) = M := by
  ext i j
  rfl

theorem transposeSwap_tensor {I : Type} (A B C : Sq I) :
    transposeSwap I ((A ⊗ₖ B) ⊗ₖ C) = (Aᵀ ⊗ₖ Cᵀ) ⊗ₖ Bᵀ := by
  ext i j
  exact mul_right_comm _ _ _

def catalyst : Sq I27 →ₗ[ℂ] Sq I27 := transposeSwap I3

theorem catalyst_ptp : PTP catalyst := transposeSwap_ptp I3

theorem catalyst_forward :
    catalyst (XR ⊗ₖ R) = YR ⊗ₖ R ∧ catalyst (XS ⊗ₖ S) = YS ⊗ₖ S := by
  simp only [catalyst, XR, XS, YR, YS, transposeSwap_tensor, transpose_transpose, and_self]

theorem catalyst_backward :
    catalyst (YR ⊗ₖ R) = XR ⊗ₖ R ∧ catalyst (YS ⊗ₖ S) = XS ⊗ₖ S := by
  rw [← catalyst_forward.1, ← catalyst_forward.2]
  exact ⟨transposeSwap_twice _, transposeSwap_twice _⟩

end QCert

#print axioms QCert.I27
#print axioms QCert.swapLast
#print axioms QCert.transposeSwap
#print axioms QCert.transposeSwap_ptp
#print axioms QCert.transposeSwap_twice
#print axioms QCert.transposeSwap_tensor
#print axioms QCert.catalyst
#print axioms QCert.catalyst_ptp
#print axioms QCert.catalyst_forward
#print axioms QCert.catalyst_backward
