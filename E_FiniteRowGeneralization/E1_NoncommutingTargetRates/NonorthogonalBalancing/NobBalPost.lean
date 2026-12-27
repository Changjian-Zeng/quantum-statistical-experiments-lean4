import NobBalWire

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {X Y Z S J : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [Fintype S] [DecidableEq S] [Fintype J] {C L : J → Type}
  [∀ j, Fintype (C j)] [∀ j, Fintype (L j)]

omit [Fintype X] [DecidableEq X] [DecidableEq Y] in
theorem bal_pair_post {I : Type} [Fintype I] (R : I → Matrix Y Z ℂ) (W V : Matrix Z X ℂ)
    (B : Sq I) :
    balPair (fun i => R i * W) (fun i => R i * V) B = Wᴴ * balPair R R B * V := by
  simp only [balPair,conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_assoc]

omit [DecidableEq X] [DecidableEq Y] in
theorem bal_post_cross (R : ∀ j, C j → L j → Matrix Y (Y × S) ℂ)
    (W V : Matrix Y X ℂ) (B : ∀ j, Sq (L j))
    (h : (∑ j, ∑ c, balPair (R j c) (R j c) (B j)) = (W * Vᴴ) ⊗ₖ (1:Sq S)) :
    (∑ j, ∑ c, balPair (fun i => R j c i * (W ⊗ₖ (1:Sq S)))
      (fun i => R j c i * (V ⊗ₖ (1:Sq S))) (B j)) =
       ((Wᴴ * W) * (Vᴴ * V)) ⊗ₖ (1:Sq S) := by
  simp only [bal_pair_post,← Matrix.sum_mul,← Matrix.mul_sum,h,
    conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,Matrix.mul_one,
    Matrix.mul_assoc]

omit [Fintype X] [DecidableEq X] in
theorem bal_post_diag {I K : Type} [Fintype I] [Fintype K]
    (R : K → I → Matrix Y (Y × S) ℂ) (W : Matrix Y X ℂ)
    (h : (∑ c, ∑ i, (R c i)ᴴ * R c i) = 1) :
    (∑ c, ∑ i, (R c i * (W ⊗ₖ (1:Sq S)))ᴴ * (R c i * (W ⊗ₖ (1:Sq S)))) =
      (Wᴴ * W) ⊗ₖ (1:Sq S) := by
  have e := congrArg (fun A => (W ⊗ₖ (1:Sq S))ᴴ * A * (W ⊗ₖ (1:Sq S))) h
  rw [Matrix.mul_one,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
    Matrix.mul_one] at e
  simpa only [conjTranspose_mul,conjTranspose_kronecker,conjTranspose_one,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc] using e

end NonorthogonalBalancing
