import QuantumCommon.SpinLeaf
import QuantumCommon.SpinCGTensor

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open scoped Kronecker

variable {n h : ℕ}

def spinGraft (U : Matrix (Fin n → Fin 2) (Fin (h+1)) ℂ) :=
  ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U).submatrix (spinCGWord n).symm id

theorem spin_graft_unit (U : Matrix (Fin n → Fin 2) (Fin (h+1)) ℂ) (hu : Uᴴ * U = 1) :
    (spinGraft U)ᴴ * spinGraft U = 1 := by
  rw [spinGraft, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_one, Matrix.one_mul,hu,Matrix.one_kronecker_one]

theorem spin_graft_full {I : Type} [Fintype I] (d : I → ℕ)
    (U : ∀ i, Matrix (Fin n → Fin 2) (Fin (d i+1)) ℂ)
    (hu : ∑ i, U i * (U i)ᴴ = 1) :
    ∑ i, spinGraft (U i) * (spinGraft (U i))ᴴ = 1 := by
  simp only [spinGraft, Matrix.conjTranspose_submatrix,spin_sub_product,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_one, Matrix.one_mul]
  let e := (spinCGWord n).symm
  have hh : ∀ x y, (∑ i, (U i * (U i)ᴴ) x y) =
      (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) x y := by
    intro x y
    rw [← Matrix.sum_apply, hu]
  ext x y
  rw [Matrix.sum_apply]
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, ← Finset.mul_sum, hh]
  exact congrArg (fun M : Matrix (Fin (n+1) → Fin 2) (Fin (n+1) → Fin 2) ℂ => M x y)
    (show ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
      (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)).submatrix e e = 1 by
      rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv])

theorem spin_graft_action {z : ℕ} (U : Matrix (Fin n → Fin 2) (Fin (h+1)) ℂ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (M : Matrix (Fin (h+1)) (Fin (h+1)) ℂ)
    (hu : tensorPowerMat A n * U = U * (A.det^z • M)) :
    tensorPowerMat A (n+1) * spinGraft U =
      spinGraft U * (A.det^z • (A ⊗ₖ M)) := by
  have ht : tensorPowerMat A (n+1) = (A ⊗ₖ tensorPowerMat A n).submatrix
      (spinCGWord n).symm (spinCGWord n).symm := by
    rw [← spin_cg_tensor]
    ext x y
    simp
  rw [ht,spinGraft,Matrix.submatrix_mul_equiv,← Matrix.mul_kronecker_mul,
    Matrix.mul_one,hu]
  have hk := spin_sub_product ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U)
    (A.det ^ z • (A ⊗ₖ M)) (spinCGWord n).symm id
  rw [Matrix.submatrix_id_id,← Matrix.kronecker_smul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul] at hk
  rw [← Matrix.kronecker_smul,hk]

end QuantumCommon
