import QuantumCommon.IndexOrderCommon
import QuantumCommon.Amplify

/-! Order preservation by tensor products of positive operators. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 500000

variable {I J : Type} {A B : Sq I} {C D : Sq J}

theorem indexOrder_kron_mono (ha : A.PosSemidef) (hc : C.PosSemidef)
    (h : (B-A).PosSemidef) (g : (D-C).PosSemidef) :
    (B ⊗ₖ D - A ⊗ₖ C).PosSemidef := by
  have hd : D.PosSemidef := by simpa only [sub_add_cancel] using g.add hc
  have he : B ⊗ₖ D - A ⊗ₖ C = (B-A) ⊗ₖ D + A ⊗ₖ (D-C) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [Matrix.add_apply,Matrix.sub_apply,kronecker_apply]
    ring
  rw [he]
  exact (h.kronecker hd).add (ha.kronecker g)

variable [Fintype I] [DecidableEq I]

theorem indexOrder_state_le (ha : IsQuantumState A) : (1 - A).PosSemidef :=
  psd_le_one_of_trace_re_le_one ha.1 (by rw [ha.2]; simp)

theorem indexOrder_tensor_mono (ha : A.PosSemidef) (h : (B-A).PosSemidef) (n : ℕ) :
    (tensorPowerMat B n - tensorPowerMat A n).PosSemidef := by
  induction n with
  | zero =>
    have he : tensorPowerMat B 0 = tensorPowerMat A 0 := by
      ext x y
      simp [tensorPowerMat_apply]
    rw [he,sub_self]
    exact PosSemidef.zero
  | succ n ih =>
    rw [step_tensor,step_tensor]
    exact (indexOrder_kron_mono ha (tensorPowerMat_posSemidef ha n) h ih).submatrix (stepWord I n)

end QuantumCommon
