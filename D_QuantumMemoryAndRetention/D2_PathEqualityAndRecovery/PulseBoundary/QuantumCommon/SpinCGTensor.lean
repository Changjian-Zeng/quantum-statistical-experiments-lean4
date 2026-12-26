import QuantumCommon.SpinAction

noncomputable section
namespace QuantumCommon

open Matrix BlockDiagMemory
open scoped Kronecker

def spinCGWord (n : ℕ) : Fin 2 × (Fin n → Fin 2) ≃ (Fin (n+1) → Fin 2) :=
  Fin.consEquiv (fun _ : Fin (n+1) => Fin 2)

theorem spin_cg_count (n : ℕ) (a : Fin 2) (x : Fin n → Fin 2) :
    spinCount (spinCGWord n (a,x)) = spinCount x + a.val := by
  unfold spinCount
  rw [← Nat.cast_id (Finset.card _), ← Finset.sum_boole, Fin.sum_univ_succ]
  simp only [spinCGWord, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, Finset.sum_boole,
    Nat.cast_id]
  fin_cases a <;> simp [add_comm]

theorem spin_cg_tensor (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (tensorPowerMat A (n+1)).submatrix (spinCGWord n) (spinCGWord n) =
      A ⊗ₖ tensorPowerMat A n := by
  ext x y
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, tensorPowerMat_apply,
    spinCGWord, Fin.consEquiv_apply]
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

def spinCGS (n : ℕ) : Matrix (Fin 2 × (Fin (n+1) → Fin 2)) (Fin (n+3)) ℂ :=
  (spinLift (n+2)).submatrix (spinCGWord (n+1)) id

def spinCGW (n : ℕ) : Matrix (Fin 2 × Fin (n+2)) (Fin 2 × (Fin (n+1) → Fin 2)) ℂ :=
  (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (spinLift (n+1))ᴴ

theorem spin_cg_s (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (N : Matrix (Fin (n+3)) (Fin (n+3)) ℂ)
    (hr : tensorPowerMat A (n+2) * spinLift (n+2) = spinLift (n+2) * N) :
    (A ⊗ₖ tensorPowerMat A (n+1)) * spinCGS n = spinCGS n * N := by
  unfold spinCGS
  rw [← spin_cg_tensor, Matrix.submatrix_mul_equiv, hr,
    Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_id_id]

theorem spin_cg_w (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (M : Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    (ha : Aᴴ = A) (hm : Mᴴ = M)
    (hl : tensorPowerMat A (n+1) * spinLift (n+1) = spinLift (n+1) * M) :
    (A ⊗ₖ M) * spinCGW n = spinCGW n * (A ⊗ₖ tensorPowerMat A (n+1)) := by
  have ht : (tensorPowerMat A (n+1))ᴴ = tensorPowerMat A (n+1) := by
    ext x y
    rw [Matrix.conjTranspose_apply, tensorPowerMat_apply, tensorPowerMat_apply,
      Complex.star_def, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    exact congrArg (fun B : Matrix (Fin 2) (Fin 2) ℂ => B (x i) (y i)) ha
  have he := congrArg Matrix.conjTranspose hl
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, ht, hm] at he
  unfold spinCGW
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, he]

end QuantumCommon
