import QuantumSpectral.TensorTests
import ZeroInterDuality.SymmetricCompression
import Mathlib.Algebra.BigOperators.Fin

/-! Concatenating positive tests on two independent blocks. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped ComplexOrder MatrixOrder

variable {m n k : ℕ}

theorem tensor_positive {Z : Space m} (hz : Z.PosSemidef) (n : ℕ) :
    (matTensorPow Z n).PosSemidef := by
  obtain ⟨U, hu⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hz.nonneg
  rw [hu, Matrix.star_eq_conjTranspose, word_mul, ← word_adj]
  exact posSemidef_conjTranspose_mul_self _

theorem tensor_pair_positive {A : Space m} {B : Space k} (ha : A.PosSemidef)
    (hb : B.PosSemidef) : (matTensor A B).PosSemidef := by
  obtain ⟨U, hu⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  obtain ⟨V, hv⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb.nonneg
  rw [hu,hv, Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, ← matTensor_mul,
    ← matTensor_conjTranspose]
  exact posSemidef_conjTranspose_mul_self _

private def divideWord (m n k : ℕ) :
    (Fin (n+k) → Fin m) ≃ ((Fin n → Fin m) × (Fin k → Fin m)) where
  toFun f := (fun i => f (Fin.castAdd k i), fun j => f (Fin.natAdd n j))
  invFun x := Fin.append x.1 x.2
  left_inv _ := Fin.append_castAdd_natAdd
  right_inv x := by simp

def concatIndex (m n k : ℕ) : Fin (m^(n+k)) ≃ Fin (m^n * m^k) :=
  (tupleEquivPow m (n+k)).trans ((divideWord m n k).trans
    (((tupleEquivPow m n).symm.prodCongr (tupleEquivPow m k).symm).trans finProdFinEquiv))

theorem tensor_concat (Z : Space m) (n k : ℕ) :
    matTensorPow Z (n+k) =
      (matTensor (matTensorPow Z n) (matTensorPow Z k)).submatrix
        (concatIndex m n k) (concatIndex m n k) := by
  ext i j
  obtain ⟨x,rfl⟩ := (tupleEquivPow m (n+k)).symm.surjective i
  obtain ⟨y,rfl⟩ := (tupleEquivPow m (n+k)).symm.surjective j
  simp only [submatrix_apply, matTensor_apply, concatIndex, Equiv.trans_apply,
    Equiv.symm_apply_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply, divideWord,
    Equiv.coe_fn_mk, Prod.map, matTensorPow_apply_tuple]
  exact Fin.prod_univ_add (a := n) (b := k) (fun i => Z (x i) (y i))

theorem trace_expectation {A T : Space m} (ha : A.PosSemidef) (ht : T.PosSemidef) :
    (A*T).trace = (expectation A T : ℂ) := by
  obtain ⟨U, hu⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im, hu, Matrix.star_eq_conjTranspose, Matrix.mul_assoc,
      Matrix.trace_mul_comm]
    exact (Complex.nonneg_iff.mp (ht.mul_mul_conjTranspose_same U).trace_nonneg).2.symm

theorem trial_mul {f g : Space m → ℝ} (hf : Trial m n f) (hg : Trial m k g) :
    Trial m (n+k) (fun Z => f Z * g Z) := by
  obtain ⟨T,ht,et⟩ := hf
  obtain ⟨U,hu,eu⟩ := hg
  let e := concatIndex m n k
  refine ⟨_, (tensor_pair_positive ht hu).submatrix e, fun Z hz => ?_⟩
  have tr (A : Space (m^n * m^k)) : (A.submatrix e e).trace = A.trace :=
    Equiv.sum_comp e (fun i => A i i)
  change f Z * g Z = _
  rw [et Z hz, eu Z hz]
  conv_rhs => unfold expectation
  rw [tensor_concat, submatrix_mul_equiv, tr, matTensor_mul, matTensor_trace,
    trace_expectation (tensor_positive hz n) ht, trace_expectation (tensor_positive hz k) hu,
    ← Complex.ofReal_mul, Complex.ofReal_re]

end QuantumSpectral
