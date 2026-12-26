import QuantumCommon.GapWord

/-! Tensor powers of a weighted decomposition into rectangular outer products. -/
namespace QuantumCommon
open Matrix BlockDiagMemory

variable {I F : Type} [Fintype I] {w : I → ℝ} {x y : I → F → ℂ} {X : Matrix F F ℂ}

/-- Left and right vectors need not coincide, and the label set may be
larger or smaller than the coordinate set. -/
theorem gap_tensor_decomp (h : X = ∑ i, (w i : ℂ) • vecMulVec (x i) (star (y i))) (n : ℕ) :
    tensorPowerMat X n = ∑ i : Fin n → I, (gapWordWeight w i : ℂ) •
      vecMulVec (fun t : Fin n → F => ∏ a, x (i a) (t a))
        (star (fun t : Fin n → F => ∏ a, y (i a) (t a))) := by
  ext r t
  rw [h]
  simp only [tensorPowerMat_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, Pi.star_apply, gapWordWeight, RCLike.star_def, map_prod,
    Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum (fun j i => (w i : ℂ) * (x i (r j) * star (y i (t j))))

/-- The weighted sum of squared lengths is multiplicative for each side
of the decomposition separately. -/
theorem gap_tensor_square [Fintype F] (w : I → ℝ) (x : I → F → ℂ) (n : ℕ) :
    ∑ i : Fin n → I, gapWordWeight w i * (∑ t : Fin n → F, ‖∏ a, x (i a) (t a)‖ ^ 2) =
      (∑ i, w i * (∑ t, ‖x i t‖ ^ 2)) ^ n := by
  have he (i : Fin n → I) :
      (∑ t : Fin n → F, ‖∏ a, x (i a) (t a)‖ ^ 2) = ∏ a, ∑ t, ‖x (i a) t‖ ^ 2 := by
    simpa only [norm_prod, ← Finset.prod_pow] using
      (Fintype.prod_sum (fun a t => ‖x (i a) t‖ ^ 2)).symm
  simp_rw [he]
  have h := Fintype.prod_sum (fun (_ : Fin n) (i : I) => w i * ∑ t, ‖x i t‖ ^ 2)
  simpa only [gapWordWeight, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] using h.symm

end QuantumCommon
