import CompleteStep

noncomputable section
namespace JointLift
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge JointGrid
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {I D O F G : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype O] [DecidableEq O] [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G]

omit [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F] in
theorem sum_sides {E J : Type} [Fintype E] [Fintype J] (A : E → Sq D) (B : J → Sq F) :
    (∑ i, fromBlocks (A i) 0 0 (0:Sq F)) + (∑ j, fromBlocks (0:Sq D) 0 0 (B j)) =
      fromBlocks (∑ i, A i) 0 0 (∑ j, B j) := by
  ext (x|x) (y|y) : 1 <;> simp [Matrix.sum_apply]

variable (Φ : CPTPMap D O) (Ψ : CPTPMap F G)

def sumColumn : (Fin Φ.krausLen ⊕ Fin Ψ.krausLen) → Matrix (O ⊕ G) (D ⊕ F) ℂ :=
  Sum.elim (fun i => fromBlocks (Φ.kraus i) 0 0 0) (fun j => fromBlocks 0 0 0 (Ψ.kraus j))

theorem sum_norm : ∑ k, (sumColumn Φ Ψ k)ᴴ * (sumColumn Φ Ψ k) = 1 := by
  rw [Fintype.sum_sum_type]
  simp only [sumColumn,Sum.elim_inl,Sum.elim_inr,fromBlocks_conjTranspose,conjTranspose_zero,
    fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add]
  rw [sum_sides,Φ.trace_preserving,Ψ.trace_preserving]
  ext (x|x) (y|y) : 1 <;> simp [Matrix.one_apply]

def sumChannel : CPTPMap (D ⊕ F) (O ⊕ G) := kraus_channel (sumColumn Φ Ψ) (sum_norm Φ Ψ)

theorem sum_apply (H : Sq (D ⊕ F)) :
    (sumChannel Φ Ψ).apply H =
      fromBlocks (Φ.apply H.toBlocks₁₁) 0 0 (Ψ.apply H.toBlocks₂₂) := by
  rw [sumChannel,kraus_channel_apply,Fintype.sum_sum_type]
  conv_lhs => rw [← fromBlocks_toBlocks H]
  simp only [sumColumn,Sum.elim_inl,Sum.elim_inr,fromBlocks_conjTranspose,conjTranspose_zero,
    fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add]
  rw [sum_sides]
  rfl

theorem sum_amp (H : Sq (I × (D ⊕ F))) :
    let e := (Equiv.prodSumDistrib I D F).symm
    let f := (Equiv.prodSumDistrib I O G).symm
    let T := H.submatrix e e
    ((amp I (sumChannel Φ Ψ)).apply H).submatrix f f =
      fromBlocks ((amp I Φ).apply T.toBlocks₁₁) 0 0 ((amp I Ψ).apply T.toBlocks₂₂) := by
  intro e f T
  ext (⟨i,a⟩|⟨i,a⟩) (⟨j,b⟩|⟨j,b⟩) : 1
  · change (amp I (sumChannel Φ Ψ)).apply H (i,.inl a) (j,.inl b) = _
    rw [amp_apply,sum_apply,fromBlocks_apply₁₁,fromBlocks_apply₁₁,amp_apply]
    rfl
  · change (amp I (sumChannel Φ Ψ)).apply H (i,.inl a) (j,.inr b) = _
    rw [amp_apply,sum_apply,fromBlocks_apply₁₂,fromBlocks_apply₁₂]
    rfl
  · change (amp I (sumChannel Φ Ψ)).apply H (i,.inr a) (j,.inl b) = _
    rw [amp_apply,sum_apply,fromBlocks_apply₂₁,fromBlocks_apply₂₁]
    rfl
  · change (amp I (sumChannel Φ Ψ)).apply H (i,.inr a) (j,.inr b) = _
    rw [amp_apply,sum_apply,fromBlocks_apply₂₂,fromBlocks_apply₂₂,amp_apply]
    rfl

end JointLift

#print axioms JointLift.sum_sides
#print axioms JointLift.sumColumn
#print axioms JointLift.sum_norm
#print axioms JointLift.sumChannel
#print axioms JointLift.sum_apply
#print axioms JointLift.sum_amp
