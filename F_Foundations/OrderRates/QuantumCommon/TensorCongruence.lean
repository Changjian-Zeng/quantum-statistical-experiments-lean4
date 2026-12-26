import QuantumCommon.Weight

/-! Simultaneous congruence coordinates on every tensor power, including
the empty word. The diagonal ratios and the column norm weights both
multiply letter by letter. -/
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

private theorem positive_letters {d : I → ℝ} (hd : ∀ i, 0 < d i) (n : ℕ) :
    ∀ i, 0 < wordWeight d n i := by
  induction n with
  | zero => exact fun _ => zero_lt_one
  | succ n ih =>
    intro i
    exact mul_pos (hd i.1) (ih i.2)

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

private theorem real_diagonal_power [Fintype I] {A : Sq I} (ha : A.PosSemidef) (n : ℕ) :
    ∀ i, ((tpow A n) i i).re = wordWeight (fun j => (A j j).re) n i := by
  induction n with
  | zero =>
    change ∀ i : Unit, ((1 : Matrix Unit Unit ℂ) i i).re = 1
    simp
  | succ n ih =>
    intro i
    have him : (A i.1 i.1).im = 0 := (Complex.nonneg_iff.mp ha.diag_nonneg).2.symm
    change (A i.1 i.1 * tpow A n i.2 i.2).re =
      (A i.1 i.1).re * wordWeight (fun j => (A j j).re) n i.2
    rw [Complex.mul_re, him, zero_mul, sub_zero]
    exact congrArg (fun z => (A i.1 i.1).re * z) (ih i.2)

theorem tensor_congruence [Fintype I] [DecidableEq I] {A B V : Sq I} {d : I → ℝ}
    (hv : IsUnit V) (hd : ∀ i, 0 < d i)
    (ha : A = V * Vᴴ) (hb : B = V * diagonal (fun i => (d i : ℂ)) * Vᴴ)
    (n : ℕ) :
    IsUnit (tpow V n) ∧ (∀ i, 0 < wordWeight d n i) ∧
      tpow A n = tpow V n * (tpow V n)ᴴ ∧
      tpow B n = tpow V n * diagonal (fun i => (wordWeight d n i : ℂ)) * (tpow V n)ᴴ ∧
      ∀ i, (((tpow V n)ᴴ * tpow V n) i i).re = wordWeight (fun j => ((Vᴴ*V) j j).re) n i := by
  refine ⟨?_, positive_letters hd n, ?_, ?_, ?_⟩
  · have h := V.isUnit_iff_isUnit_det.mp hv
    refine ⟨⟨tpow V n, tpow V⁻¹ n, ?_, ?_⟩, rfl⟩
    · rw [← tpow_mul, Matrix.mul_nonsing_inv _ h, tpow_one]
    · rw [← tpow_mul, Matrix.nonsing_inv_mul _ h, tpow_one]
  · rw [ha, tpow_mul, power_adjoint]
  · rw [hb, tpow_mul, tpow_mul, power_adjoint, power_letter_diagonal]
  · rw [← power_adjoint, ← tpow_mul]
    exact real_diagonal_power (Matrix.posSemidef_conjTranspose_mul_self V) n

end QuantumCommon
