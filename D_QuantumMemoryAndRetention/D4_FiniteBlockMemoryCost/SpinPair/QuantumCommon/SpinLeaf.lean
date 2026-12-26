import QuantumCommon.SpinBranch

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open scoped Kronecker

theorem spin_sub_product {I J K L R : Type} [Fintype J] (A : Matrix I J ℂ)
    (B : Matrix J K ℂ) (f : L → I) (g : R → K) :
    A.submatrix f id * B.submatrix id g = (A * B).submatrix f g :=
  Matrix.submatrix_mul_equiv A B f (Equiv.refl J) g

def spinLeafEquiv : Fin 2 × Fin 1 ≃ Fin 2 where
  toFun x := x.1
  invFun i := (i,0)
  left_inv _x := Prod.ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl

def spinLeaf : SpinBranch 0 where
  I := Unit
  inst := inferInstance
  d := fun _ => 1
  z := fun _ => 0
  size := by simp
  U := fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ).submatrix spinLeafEquiv id
  unit := by
    intro i
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_id_id, Matrix.conjTranspose_one, Matrix.one_mul]
  full := by
    rw [Fintype.sum_unique, Matrix.conjTranspose_submatrix,
      spin_sub_product, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.submatrix_one_equiv]
  count := by simp
  act := by
    intro A M ha i
    change (A ⊗ₖ M 0) * (1 : Matrix (Fin 2) (Fin 2) ℂ).submatrix spinLeafEquiv id =
      _ * (A.det ^ 0 • M 1)
    rw [ha.2.1,ha.2.2.1,pow_zero,one_smul]
    have he : A ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ) =
        A.submatrix spinLeafEquiv spinLeafEquiv := by
      ext x y
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Subsingleton.elim x.2 y.2,
        spinLeafEquiv]
    rw [he,Matrix.submatrix_mul_equiv,Matrix.mul_one]
    simpa only [Matrix.submatrix_id_id, Matrix.one_mul] using
      (spin_sub_product (1 : Matrix (Fin 2) (Fin 2) ℂ) A
        spinLeafEquiv id).symm

end QuantumCommon
