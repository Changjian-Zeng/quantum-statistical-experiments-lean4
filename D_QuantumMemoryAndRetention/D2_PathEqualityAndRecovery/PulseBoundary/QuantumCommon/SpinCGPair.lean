import QuantumCommon.SpinCGTensor

noncomputable section
namespace QuantumCommon

open Matrix BlockDiagMemory
open scoped Kronecker

def spinCGSign (a b : Fin 2) : ℂ :=
  if a = 0 then (if b = 1 then 1 else 0) else (if b = 0 then -1 else 0)

def spinCGT (n : ℕ) : Matrix (Fin 2 × (Fin (n+1) → Fin 2)) (Fin (n+1)) ℂ :=
  Matrix.of fun r j =>
    spinCGSign r.1 ((spinCGWord n).symm r.2).1 * spinLift n ((spinCGWord n).symm r.2).2 j

theorem spin_cg_t_apply (n : ℕ) (a b : Fin 2) (x : Fin n → Fin 2) (j : Fin (n+1)) :
    spinCGT n (a, spinCGWord n (b,x)) j = spinCGSign a b * spinLift n x j := by
  simp [spinCGT]

private theorem spin_cg_det (A : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 2) :
    (∑ u, ∑ v, A a u * A b v * spinCGSign u v) = spinCGSign a b * A.det := by
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.det_fin_two, Fin.sum_univ_two, spinCGSign] <;> ring

theorem spin_cg_t (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (N : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (hr : tensorPowerMat A n * spinLift n = spinLift n * N) :
    (A ⊗ₖ tensorPowerMat A (n+1)) * spinCGT n = spinCGT n * (A.det • N) := by
  ext ⟨a,y⟩ j
  obtain ⟨⟨b,x⟩, rfl⟩ := (spinCGWord n).surjective y
  have ht (v : Fin 2) (z : Fin n → Fin 2) :
      tensorPowerMat A (n+1) (spinCGWord n (b,x)) (spinCGWord n (v,z)) =
        A b v * tensorPowerMat A n x z :=
    congrArg (fun M => M (b,x) (v,z)) (spin_cg_tensor n A)
  calc
    _ = (∑ u, ∑ v, A a u * A b v * spinCGSign u v) *
        (tensorPowerMat A n * spinLift n) x j := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      rw [← (spinCGWord n).sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v _
      rw [Matrix.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      rw [Matrix.kronecker_apply, ht, spin_cg_t_apply]
      ring
    _ = _ := by
      rw [spin_cg_det, hr, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [spin_cg_t_apply, Matrix.smul_apply, smul_eq_mul]
      ring

end QuantumCommon
