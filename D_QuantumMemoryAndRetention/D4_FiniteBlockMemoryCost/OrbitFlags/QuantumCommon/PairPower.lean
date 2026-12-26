import QuantumCommon.ProductOverlap

namespace QuantumCommon
open QCert Matrix
open scoped Kronecker ComplexOrder
variable {I : Type}
private theorem power_adjoint (V : Sq I) (n : ℕ) :
    tpow Vᴴ n = (tpow V n)ᴴ := by
  induction n with
  | zero => exact (Matrix.conjTranspose_one : (1 : Sq Unit)ᴴ = 1).symm
  | succ n ih =>
    change Vᴴ ⊗ₖ tpow Vᴴ n = (V ⊗ₖ tpow V n)ᴴ
    rw [conjTranspose_kronecker, ih]

private theorem power_letter_diagonal [DecidableEq I] (d : I → ℝ) (n : ℕ) :
    tpow (diagonal (fun i => (d i : ℂ))) n =
      diagonal (fun i => (wordWeight d n i : ℂ)) := by
  induction n with
  | zero =>
    change (1 : Sq Unit) = diagonal (fun _ : Unit => ((1 : ℝ) : ℂ))
    rw [Complex.ofReal_one, diagonal_one]
  | succ n ih =>
    change diagonal (fun i => (d i : ℂ)) ⊗ₖ tpow (diagonal (fun i => (d i : ℂ))) n =
      diagonal (fun x : I × IxPow I n => ((d x.1 * wordWeight d n x.2 : ℝ) : ℂ))
    simp only [ih, diagonal_kronecker_diagonal, Complex.ofReal_mul]

theorem tensor_pair_coordinates [Fintype I] [DecidableEq I] {A B V : Sq I} {a d : I → ℝ}
    (hv : IsUnit V)
    (ha : A = V * diagonal (fun i => (a i : ℂ)) * Vᴴ) (hb : B = V * diagonal (fun i => (d i : ℂ)) * Vᴴ)
    (n : ℕ) :
    IsUnit (tpow V n) ∧
      tpow A n = tpow V n * diagonal (fun i => (wordWeight a n i : ℂ)) * (tpow V n)ᴴ ∧
      tpow B n = tpow V n * diagonal (fun i => (wordWeight d n i : ℂ)) * (tpow V n)ᴴ ∧
      ∀ i, (((tpow V n)ᴴ * tpow V n) i i).re = wordWeight (fun j => ((Vᴴ*V) j j).re) n i := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := V.isUnit_iff_isUnit_det.mp hv
    refine ⟨⟨tpow V n, tpow V⁻¹ n, ?_, ?_⟩, rfl⟩
    · rw [← tpow_mul, Matrix.mul_nonsing_inv _ h, tpow_one]
    · rw [← tpow_mul, Matrix.nonsing_inv_mul _ h, tpow_one]
  · rw [ha, tpow_mul, tpow_mul, power_adjoint, power_letter_diagonal]
  · rw [hb, tpow_mul, tpow_mul, power_adjoint, power_letter_diagonal]
  · exact (tensor_congruence hv (d := fun _ => 1) (fun _ => zero_lt_one) rfl rfl n).2.2.2.2

end QuantumCommon
