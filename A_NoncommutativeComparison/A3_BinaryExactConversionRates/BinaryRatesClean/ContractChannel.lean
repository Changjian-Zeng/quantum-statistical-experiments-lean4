import ChannelBound

noncomputable section
namespace SingleSign
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge JointGrid WindowBridge
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]

def contractChannel (K L : Sq D) (h : Kᴴ*K + Lᴴ*L = 1) : CPTPMap D (D ⊕ D) where
  krausLen := 2
  kraus := ![fromRows K 0,fromRows 0 L]
  trace_preserving := by
    simp [Fin.sum_univ_two,conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromCols_mul_fromRows,h]

theorem contract_apply (K L : Sq D) (h : Kᴴ*K + Lᴴ*L = 1) (T : Sq D) :
    (contractChannel K L h).apply T = fromBlocks (K*T*Kᴴ) 0 0 (L*T*Lᴴ) := by
  change (∑ i : Fin 2, (contractChannel K L h).kraus i * T *
    ((contractChannel K L h).kraus i)ᴴ) = _
  rw [Fin.sum_univ_two]
  ext (a|a) (b|b) : 1 <;>
    simp [contractChannel,conjTranspose_fromRows_eq_fromCols_conjTranspose,Matrix.fromRows_mul,
      Matrix.mul_fromCols]

theorem contract_amp (K L : Sq D) (h : Kᴴ*K + Lᴴ*L = 1) (T : Sq (I × D)) :
    let e := Equiv.prodSumDistrib I D D
    (amp I (contractChannel K L h)).apply T =
      (fromBlocks (((1:Sq I) ⊗ₖ K)*T*((1:Sq I) ⊗ₖ K)ᴴ) 0 0
        (((1:Sq I) ⊗ₖ L)*T*((1:Sq I) ⊗ₖ L)ᴴ)).submatrix e e := by
  intro e
  ext ⟨i,a|a⟩ ⟨j,b|b⟩ : 1
  · rw [amp_apply,contract_apply,fromBlocks_apply₁₁]
    exact congrArg (fun M => M a b) (amp_isometry_block K T i j).symm
  · rw [amp_apply,contract_apply,fromBlocks_apply₁₂]
    rfl
  · rw [amp_apply,contract_apply,fromBlocks_apply₂₁]
    rfl
  · rw [amp_apply,contract_apply,fromBlocks_apply₂₂]
    exact congrArg (fun M => M a b) (amp_isometry_block L T i j).symm

theorem contract_rest {K : Sq D} (hk : Kᴴ * K ≤ 1) :
    ∃ L : Sq D, Kᴴ*K + Lᴴ*L = 1 := by
  let H := 1 - Kᴴ*K
  have hh : 0 ≤ H := sub_nonneg.mpr hk
  have he : (CFC.sqrt H)ᴴ = CFC.sqrt H := (CFC.sqrt_nonneg H).posSemidef.isHermitian.eq
  refine ⟨CFC.sqrt H,?_⟩
  rw [he,CFC.sqrt_mul_sqrt_self H hh]
  exact add_sub_cancel _ _

end SingleSign

#print axioms SingleSign.contractChannel
#print axioms SingleSign.contract_apply
#print axioms SingleSign.contract_amp
#print axioms SingleSign.contract_rest
