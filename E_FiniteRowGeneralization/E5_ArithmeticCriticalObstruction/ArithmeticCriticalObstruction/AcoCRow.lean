import AcoCAux

namespace ArithmeticCriticalObstruction
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

variable {p q : ℕ} {u v : ℝ}

def catShuffle (q : ℕ) : Carrier q × Bool ≃ Site × Fin q where
  toFun i := ((i.1.1,i.2),i.1.2)
  invFun i := ((i.1.1,i.2),i.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

scoped notation "catRow" => (fun (u v : ℝ) (k : ℕ) (d r : Bool) =>
  Matrix.submatrix (Matrix.kroneckerMap (fun a b : ℂ => a*b)
    (experiment u v d r) (catAux u k r)) (catShuffle k) (catShuffle k))

scoped notation "catFactor" => (fun {k : ℕ} (u v : ℝ) (r : Bool) (x : Carrier k) (a b : Bool) =>
  (ite (r = true) (catLevel u v x a * catLevel u v x b) 1) / (8 * catNorm u k r))

theorem cat_row_value (u v : ℝ) (r d : Bool) (x : Carrier q) (a b : Bool) :
    catRow u v q d r (x,a) (x,b) =
      chip (amp d x.1) a b * (catFactor u v r x a b : ℂ) := by
  cases r <;> simp only [catShuffle,Equiv.coe_fn_mk,
    submatrix_apply,kroneckerMap_apply,experiment,scaleDiag,Matrix.mul_diagonal,
    Matrix.diagonal_mul,Matrix.diagonal_apply_eq,basic,Matrix.of_apply,
    Bool.false_eq_true,ite_false,ite_true,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_one,Complex.ofReal_ofNat] <;> ring

theorem cat_row_zero (u v : ℝ) (r d : Bool) (i j : Carrier q × Bool) (h : i.1 ≠ j.1) :
    catRow u v q d r i j = 0 := by
  cases r <;> simp only [catShuffle,Equiv.coe_fn_mk,submatrix_apply,kroneckerMap_apply,
    experiment,scaleDiag,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.diagonal_apply,
    basic,Matrix.of_apply,Bool.false_eq_true,ite_false,ite_true] <;>
    by_cases he : i.1.1 = j.1.1
  · have hn : i.1.2 ≠ j.1.2 := fun e => h (Prod.ext he e)
    simp [hn]
  · simp [he]
  · have hn : i.1.2 ≠ j.1.2 := fun e => h (Prod.ext he e)
    simp [hn]
  · simp [he]

theorem cat_factor_swap (hu : 1 < u) (hv : 0 < v) (hp : p < q)
    (he : (p:ℝ)/q = Real.log v/Real.log u) (r : Bool) (x : Carrier q) (a b : Bool) :
    catFactor u v r (catSwap hp x) a b = catFactor u v r x a b := by
  have h1 := cat_level_swap hu hv hp he x a
  have h2 := cat_level_swap hu hv hp he x b
  dsimp only at h1 h2 ⊢
  rw [h1,h2]

end ArithmeticCriticalObstruction

