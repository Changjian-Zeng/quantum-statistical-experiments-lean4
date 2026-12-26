import QuantumCommon.BinaryPTP

/-! The same auxiliary experiment is returned in product form in both directions.
The auxiliary transformation is positive and trace preserving. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped Kronecker

/-- The same involution works for every row of an arbitrary experiment. -/
theorem transverse_product_involution {I : Type} [Fintype I] {τ : Type}
    (K : τ → QCert.Sq I) :
    ∃ Φ : PositiveTP ((I × I) × I) ((I × I) × I), Function.Involutive Φ.act ∧
      ∀ i, Φ.act ((K i ⊗ₖ (K i)ᵀ) ⊗ₖ K i) = ((K i)ᵀ ⊗ₖ (K i)ᵀ) ⊗ₖ K i := by
  refine ⟨positiveOfCert _ (QCert.transposeSwap_ptp I), fun M => QCert.transposeSwap_twice M,
    fun i => ?_⟩
  change QCert.transposeSwap I _ = _
  rw [QCert.transposeSwap_tensor,transpose_transpose]

open QCert in
theorem galke_joint_witness :
    let X := binaryRows XR XS
    let Y := binaryRows YR YS
    let K := binaryRows R S
    (∀ i, IsFaithfulState (X i)) ∧ (∀ i, IsFaithfulState (Y i)) ∧
    (∀ i, IsFaithfulState (K i)) ∧
    (∀ α : ℝ, 1 < α → α < 2 →
      0 < (sandTrace (X 0) (X 1) α).re ∧ 0 < (sandTrace (Y 0) (Y 1) α).re ∧
      renyi (X 0) (X 1) α = renyi (Y 0) (Y 1) α) ∧
    ¬ PositiveExact X Y ∧ ¬ Exact X Y ∧
    PositiveExact (fun i => X i ⊗ₖ K i) (fun i => Y i ⊗ₖ K i) ∧
    PositiveExact (fun i => Y i ⊗ₖ K i) (fun i => X i ⊗ₖ K i) := by
  obtain ⟨a,b,c,d,e,f,hboth,hn⟩ := catalyst_no_cancel
  have hp := (converts_iff_positive _ _ _ _).not.mp hn
  have hc := (both_iff_positive _ _ _ _).mp hboth
  rw [binary_tensor_rows,binary_tensor_rows] at hc
  refine ⟨(binary_faithful_iff _ _).mpr ⟨a,b⟩, (binary_faithful_iff _ _).mpr ⟨c,d⟩,
    (binary_faithful_iff _ _).mpr ⟨e,f⟩, ?_, hp, fun h => hp (exact_positive h), hc⟩
  intro α _ _
  obtain ⟨h₁,h₂,_,he⟩ := equality22 α
  exact ⟨h₁,h₂,he⟩

end QuantumCommon
