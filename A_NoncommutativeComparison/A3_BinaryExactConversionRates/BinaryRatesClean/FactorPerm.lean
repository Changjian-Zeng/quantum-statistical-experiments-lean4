import FactorOrder

noncomputable section
namespace JointGrid
open Matrix QuantumCommon QCert BlockDiagMemory
open scoped Kronecker

variable {D O J : Type}

theorem sum_assoc_mat (X : Sq D) (Y : Sq O) (Z : Sq J) :
    (fromBlocks X 0 0 (fromBlocks Y 0 0 Z)).submatrix
      (Equiv.sumAssoc D O J) (Equiv.sumAssoc D O J) =
      fromBlocks (fromBlocks X 0 0 Y) 0 0 Z := by
  ext x y : 1
  rcases x with (x | x) | x <;> rcases y with (y | y) | y <;> rfl

theorem sum_comm_mat (X : Sq D) (Y : Sq O) :
    (fromBlocks Y 0 0 X).submatrix (Equiv.sumComm D O) (Equiv.sumComm D O) =
      fromBlocks X 0 0 Y := by
  ext x y : 1
  cases x <;> cases y <;> rfl

theorem sum_zero_mat (X : Sq D) :
    X.submatrix (Equiv.sumEmpty D Empty) (Equiv.sumEmpty D Empty) =
      fromBlocks X 0 0 (1 : Sq Empty) := by
  ext x y : 1
  rcases x with x | e
  · rcases y with y | e
    · rfl
    · exact e.elim
  · exact e.elim

theorem mul_one_mat (X : Sq D) :
    X.submatrix (Equiv.prodPUnit D) (Equiv.prodPUnit D) = X ⊗ₖ (1 : Sq Unit) := by
  ext ⟨x,u⟩ ⟨y,v⟩ : 1
  rw [kronecker_apply,Subsingleton.elim u v,Matrix.one_apply_eq,mul_one]
  rfl

theorem mul_zero_mat (X : Sq D) :
    (1 : Sq Empty).submatrix (Equiv.prodEmpty D) (Equiv.prodEmpty D) =
      X ⊗ₖ (1 : Sq Empty) := by
  ext x y : 1
  exact x.2.elim

theorem mul_add_mat (X : Sq D) (Y : Sq O) (Z : Sq J) :
    (fromBlocks (X ⊗ₖ Y) 0 0 (X ⊗ₖ Z)).submatrix
      (Equiv.prodSumDistrib D O J) (Equiv.prodSumDistrib D O J) =
      X ⊗ₖ (fromBlocks Y 0 0 Z) := by
  ext ⟨x,a⟩ ⟨y,b⟩ : 1
  cases a <;> cases b
  · rfl
  · exact (mul_zero (X x y)).symm
  · exact (mul_zero (X x y)).symm
  · rfl

end JointGrid
#print axioms JointGrid.sum_assoc_mat
#print axioms JointGrid.sum_comm_mat
#print axioms JointGrid.sum_zero_mat
#print axioms JointGrid.mul_one_mat
#print axioms JointGrid.mul_zero_mat
#print axioms JointGrid.mul_add_mat