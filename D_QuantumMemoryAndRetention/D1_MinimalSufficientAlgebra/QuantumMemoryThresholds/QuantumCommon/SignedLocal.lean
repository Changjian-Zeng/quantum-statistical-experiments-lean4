import QuantumCommon.SignedIteration

/-! Equal inputs and faithful local returned states force equal ordinary outputs. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped Kronecker

def localSwap (a d : ℕ) : Fin d × Fin a ≃ Fin (a*d) :=
  (Equiv.prodComm _ _).trans finProdFinEquiv

theorem localSwap_matrix {a d : ℕ} (X : Matrix (Fin a) (Fin a) ℂ)
    (R : Matrix (Fin d) (Fin d) ℂ) :
    (CatalystCenterPetz.matTensor X R).submatrix (localSwap a d) (localSwap a d) = R ⊗ₖ X := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [localSwap, CatalystCenterPetz.matTensor, submatrix_apply, Matrix.of_apply,
    Equiv.trans_apply, Equiv.symm_apply_apply, kronecker_apply]
  exact mul_comm _ _

theorem local_equal {a b d : ℕ} {X : Matrix (Fin a) (Fin a) ℂ}
    {U V : Matrix (Fin b) (Fin b) ℂ} {R S : Matrix (Fin d) (Fin d) ℂ}
    (hx : CatalystCenterPetz.IsDensityMatrix X)
    (hu : CatalystCenterPetz.IsDensityMatrix U) (hv : CatalystCenterPetz.IsDensityMatrix V)
    (hr : CatalystCenterPetz.IsFaithfulState R) (hs : CatalystCenterPetz.IsFaithfulState S)
    (Φ : CatalystCenterPetz.CPTPMap (a*d) (b*d))
    (hu' : Φ.apply (CatalystCenterPetz.matTensor X R) = CatalystCenterPetz.matTensor U R)
    (hv' : Φ.apply (CatalystCenterPetz.matTensor X S) = CatalystCenterPetz.matTensor V S) :
    U = V := by
  let Ψ : CPTPMap (Fin (a*d)) (Fin (b*d)) :=
    { krausLen := Φ.r, kraus := Φ.K, trace_preserving := Φ.trace_preserving }
  have hw {Z : Matrix (Fin d) (Fin d) ℂ} {W : Matrix (Fin b) (Fin b) ℂ}
      (h : Φ.apply (CatalystCenterPetz.matTensor X Z) = CatalystCenterPetz.matTensor W Z) :
      (relabel (localSwap a d) (localSwap b d) Ψ).apply (Z ⊗ₖ X) = Z ⊗ₖ W := by
    have h' : Ψ.apply (CatalystCenterPetz.matTensor X Z) = CatalystCenterPetz.matTensor W Z := h
    rw [← localSwap_matrix, relabel_apply, h', localSwap_matrix]
  have den {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
      (h : CatalystCenterPetz.IsDensityMatrix A) : IsQuantumState A :=
    ⟨(zero_psd_iff A).mp h.1, h.2⟩
  have hf : IsFaithfulState S := ⟨(zero_pd_iff S).mp hs.1,hs.2⟩
  exact common_input_equal (den hx) (den hu) (den hv) (den hr.isDensityMatrix)
    hf _ (hw hu') (hw hv')

end QuantumCommon
