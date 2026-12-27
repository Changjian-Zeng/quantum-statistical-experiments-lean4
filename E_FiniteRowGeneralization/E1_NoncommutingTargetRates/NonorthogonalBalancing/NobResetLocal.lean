import NobDegBase

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {L S C : Type} [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S] [Fintype C]

def resetBlock (K : Matrix L S ℂ) (u : L) : Matrix L (L × S) ℂ :=
  Matrix.of fun a b => if b.1 = u then K a b.2 else 0

omit [DecidableEq S] [Fintype S] in
theorem reset_block_cross (K : Matrix L S ℂ) (u v : L) (x y : L × S) :
    ((resetBlock K u)ᴴ * resetBlock K v) x y =
      if x.1 = u then if y.1 = v then (Kᴴ * K) x.2 y.2 else 0 else 0 := by
  by_cases hx : x.1 = u
  · by_cases hy : y.1 = v <;> simp [Matrix.mul_apply,resetBlock,hx,hy]
  simp [Matrix.mul_apply,resetBlock,hx]

omit [Fintype S] in
theorem reset_block_gram (K : C → Matrix L S ℂ) (hk : ∑ c, (K c)ᴴ * K c = 1)
    (A : Sq L) :
    (∑ c, ∑ u, ∑ v, A u v • ((resetBlock (K c) u)ᴴ * resetBlock (K c) v)) =
      A ⊗ₖ (1 : Sq S) := by
  ext x y
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,reset_block_cross,
    mul_ite,mul_zero,kroneckerMap_apply]
  simp only [← Finset.ite_sum_zero,mem_univ,Finset.sum_ite_eq,ite_true]
  rw [← Finset.mul_sum,← Matrix.sum_apply,hk]

omit [DecidableEq S] in
theorem reset_block_fix (K : Matrix L S ℂ) (u : L) (A : Sq L) (B : Sq S)
    (h : A * K * B = K * B) :
    A * resetBlock K u * (A ⊗ₖ B) = resetBlock K u * (A ⊗ₖ B) := by
  have e : A * resetBlock K u = resetBlock (A * K) u := by
    ext x y
    by_cases hy : y.1 = u <;> simp [resetBlock,Matrix.mul_apply,hy]
  rw [e]
  have law (D : Matrix L S ℂ) (x : L) (y : L × S) :
      (resetBlock D u * (A ⊗ₖ B)) x y = A u y.1 * (D * B) x y.2 := by
    simp only [Matrix.mul_apply,Fintype.sum_prod_type,resetBlock,Matrix.of_apply,
      kroneckerMap_apply,ite_mul,zero_mul,← Finset.ite_sum_zero,Finset.sum_ite_eq',
      mem_univ,ite_true,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  ext x y
  rw [law,law,h]

end NonorthogonalBalancing
