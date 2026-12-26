import QuantumCommon.MeanBasic
import Diag

/-! Congruences and exact support identities for a positive block
matrix. In particular, no inverse or cutoff is needed on a null row. -/
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder
set_option maxHeartbeats 1200000
variable {I : Type} [Fintype I] [DecidableEq I] {A B X P : Sq I}

omit [DecidableEq I] in
theorem mean_block_congr (hp : (fromBlocks A X X B).PosSemidef) (G : Sq I) :
    (fromBlocks (G*A*Gᴴ) (G*X*Gᴴ) (G*X*Gᴴ) (G*B*Gᴴ)).PosSemidef := by
  simpa only [blk, fromBlocks_multiply, fromBlocks_conjTranspose, conjTranspose_zero,
    Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero] using
    hp.mul_mul_conjTranspose_same (blk G G)

omit [DecidableEq I] in
theorem mean_block_support_col (hp : (fromBlocks A X X B).PosSemidef)
    (i : I) (hi : A i i = 0) (j : I) : X j i = 0 := by
  classical
  let H := fromBlocks A X X B
  have h : H *ᵥ Pi.single (Sum.inl i) 1 = 0 := by
    apply hp.dotProduct_mulVec_zero_iff.mp
    rw [Matrix.mulVec_single_one]
    simp [dotProduct,Pi.single_apply,hi]
  rw [Matrix.mulVec_single_one] at h
  exact congrFun h (Sum.inr j)

theorem mean_block_schur (hx : X.IsHermitian) (hp : (fromBlocks P X X B).PosSemidef)
    (hxp : X * P = X) : (B - X*X).PosSemidef := by
  let G : Sq (I ⊕ I) := fromBlocks X (-1) 0 0
  have h := (hp.mul_mul_conjTranspose_same G).submatrix (Sum.inl : I → I ⊕ I)
  have e : (G * fromBlocks P X X B * Gᴴ).submatrix
      (Sum.inl : I → I ⊕ I) Sum.inl = B-X*X := by
    ext i j
    simp only [G,submatrix_apply,fromBlocks_multiply,fromBlocks_conjTranspose,
      fromBlocks_apply₁₁,hx.eq,conjTranspose_zero,conjTranspose_neg,conjTranspose_one,
      Matrix.neg_mul,Matrix.mul_neg, Matrix.mul_one,Matrix.one_mul, hxp,
      add_neg_cancel, Matrix.zero_mul, zero_add]
    simp [sub_eq_add_neg]
  rwa [e] at h

end QuantumCommon
