import SplitBlocks

noncomputable section
namespace JointLift
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge JointGrid
open scoped MatrixOrder ComplexOrder Kronecker

variable {D F : Type} [Fintype D] [Fintype F]

theorem split_pos {T : Sq D} {Z : Sq F} (ht : T.PosSemidef) (hz : Z.PosSemidef) :
    (fromBlocks T 0 0 Z).PosSemidef :=
  blk_posSemidef ht hz

omit [Fintype D] [Fintype F] in
theorem split_weight (I : Type) [DecidableEq I] (X : Sq D) (W : Sq F) :
    let e := Equiv.prodSumDistrib I D F
    (1:Sq I) ⊗ₖ (fromBlocks X 0 0 W) =
      (fromBlocks ((1:Sq I) ⊗ₖ X) 0 0 ((1:Sq I) ⊗ₖ W)).submatrix e e := by
  intro e
  ext ⟨i,a|a⟩ ⟨j,b|b⟩ : 1
  · rfl
  · rw [kronecker_apply,fromBlocks_apply₁₂,Matrix.zero_apply,mul_zero]
    rfl
  · rw [kronecker_apply,fromBlocks_apply₂₁,Matrix.zero_apply,mul_zero]
    rfl
  · rfl

theorem split_sandwich (X : Sq D) (W : Sq F) (H : Sq (D ⊕ F)) :
    (fromBlocks X 0 0 W * H * (fromBlocks X 0 0 W)ᴴ).toBlocks₁₁ = X * H.toBlocks₁₁ * Xᴴ ∧
    (fromBlocks X 0 0 W * H * (fromBlocks X 0 0 W)ᴴ).toBlocks₂₂ = W * H.toBlocks₂₂ * Wᴴ := by
  rw [← fromBlocks_toBlocks H]
  simp [fromBlocks_conjTranspose,fromBlocks_multiply]

theorem split_diagonal (X : Sq D) (W : Sq F) (A : Sq D) (B : Sq F) :
    fromBlocks X 0 0 W * fromBlocks A 0 0 B * (fromBlocks X 0 0 W)ᴴ =
      fromBlocks (X * A * Xᴴ) 0 0 (W * B * Wᴴ) := by
  simp [fromBlocks_conjTranspose,fromBlocks_multiply]

end JointLift

#print axioms JointLift.split_pos
#print axioms JointLift.split_weight
#print axioms JointLift.split_sandwich
#print axioms JointLift.split_diagonal
