import FlagSlopes

noncomputable section
namespace FlagCompletion
open Matrix QuantumFlags FlagSlopes
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1350000

variable {I J O : Type} [Fintype I] [Fintype J] [Fintype O] [DecidableEq O]

def atom (B : Matrix O O ℂ) (K : Matrix O I ℂ) (z : O × O) : Matrix O I ℂ :=
  Matrix.of fun x y => B x z.2 * K z.1 y

omit [Fintype I] [DecidableEq O] in
theorem atom_gram (B : Matrix O O ℂ) (K : Matrix O I ℂ) :
    ∑ z, (atom B K z)ᴴ * atom B K z = (Bᴴ * B).trace • (Kᴴ * K) := by
  ext i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,trace,diag,Fintype.sum_prod_type,
    Matrix.mul_apply,Matrix.conjTranspose_apply,atom,Matrix.of_apply,star_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun o _ => by ring

omit [DecidableEq O] in
theorem atom_action (B : Matrix O O ℂ) (K : Matrix O I ℂ) (X : Matrix I I ℂ) :
    ∑ z, atom B K z * X * (atom B K z)ᴴ = (K * X * Kᴴ).trace • (B * Bᴴ) := by
  ext i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,trace,diag,Fintype.sum_prod_type,
    Matrix.mul_apply,Matrix.conjTranspose_apply,atom,Matrix.of_apply,star_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

omit [Fintype I] in
theorem prepare_gram (B : J → Matrix O O ℂ) (pos : ∀ j, (B j).PosSemidef)
    (mass : ∑ j, (B j).trace.re = 1) (K : Matrix O I ℂ) :
    ∑ j, ∑ z, (atom (CFC.sqrt (B j)) K z)ᴴ * atom (CFC.sqrt (B j)) K z = Kᴴ * K := by
  have a (j : J) : (CFC.sqrt (B j))ᴴ * CFC.sqrt (B j) = B j := by
    rw [(CFC.sqrt_nonneg _).posSemidef.isHermitian.eq,CFC.sqrt_mul_sqrt_self _ (pos j).nonneg]
  have b : ∑ j, (B j).trace = 1 := by
    apply Complex.ext
    · rwa [Complex.re_sum,Complex.one_re]
    rw [Complex.im_sum,Complex.one_im]
    exact Finset.sum_eq_zero fun j _ => (Complex.nonneg_iff.mp (pos j).trace_nonneg).2.symm
  simp only [atom_gram,a,← Finset.sum_smul,b,one_smul]

theorem prepare_action (B : Matrix O O ℂ) (pos : B.PosSemidef) (K : Matrix O I ℂ)
    (X : Matrix I I ℂ) (hx : X.PosSemidef) :
    ∑ z, atom (CFC.sqrt B) K z * X * (atom (CFC.sqrt B) K z)ᴴ =
      (K * X * Kᴴ).trace.re • B := by
  rw [atom_action,(CFC.sqrt_nonneg _).posSemidef.isHermitian.eq,
    CFC.sqrt_mul_sqrt_self _ pos.nonneg]
  have h := (Complex.nonneg_iff.mp (hx.mul_mul_conjTranspose_same K).trace_nonneg).2
  ext i j
  rw [Matrix.smul_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
  congr 1
  exact Complex.ext rfl h.symm

end FlagCompletion
