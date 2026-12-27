import NobResetFix

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D A : Type} [Fintype A] [DecidableEq A] [Fintype D]

def pureCol (x : D → ℂ) : Matrix (A → D) Unit ℂ :=
  Matrix.of fun z _ => ∏ j, x (z j)

theorem pure_gram (x : D → ℂ) (hx : star x ⬝ᵥ x = 1) :
    (pureCol (A := A) x)ᴴ * pureCol (A := A) x = 1 := by
  ext a b
  simp only [pureCol,Matrix.mul_apply,conjTranspose_apply,Matrix.of_apply,
    star_prod,← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : A => D) (fun _ i => star (x i)*x i)]
  change (∏ _j : A, star x ⬝ᵥ x) = _
  simp [hx]

theorem pure_fixed (x : D → ℂ) (P : Sq D) (hp : P *ᵥ x = x) :
    resetPow (A := A) P * pureCol (A := A) x = pureCol x := by
  ext a b
  simp only [resetPow,pureCol,Matrix.mul_apply,Matrix.of_apply,← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : A => D) (fun j i => P (a j) i * x i)]
  change (∏ j, (P *ᵥ x) (a j)) = _
  rw [hp]

end NonorthogonalBalancing
