import QuantumSpectral.ShearEnergy

/-! A finite list of coefficient bounds suffices for the shear obstruction at one length. -/
namespace QuantumSpectral
open Matrix Finset ZeroInterDuality
open scoped MatrixOrder ComplexOrder

theorem shear_rate_point {k n D : ℕ} (hk : 0 < k) (hd : D ≤ n)
    (p : Fin k → Circle) (w : Fin k → ℝ) (hw : Prior w)
    {t : ℝ} (ht : 0 ≤ t)
    (hdom : t^n • (1 : Space (2^n)) ≤ ∑ i, w i • matTensorPow (shearFamily (p i)) n)
    (q : ℕ → ℂ) (hq : q 0 = 1) :
    ∃ i, t^n ≤ ∑ l ∈ range (D+1), ‖rowJet D l q (p i)‖^2 / n.choose l := by
  let T := rowTest (shearRow n D q)
  have tp : T.PosSemidef := posSemidef_vecMulVec_self_star _
  have ps := sum_psd (fun i => w i • matTensorPow (shearFamily (p i)) n)
    (fun i => (tensor_positive (shear_positive (p i)).posSemidef n).smul (hw.1 i))
  have pn := pow_nonneg ht n
  have test := (test_order (PosSemidef.one.smul pn) ps).mp hdom T tp
  rw [expectation_weighted] at test
  let f (i : Fin k) := expectation (matTensorPow (shearFamily (p i)) n) T
  obtain ⟨i,_,hi⟩ := exists_max_image univ f ⟨⟨0,hk⟩,mem_univ _⟩
  refine ⟨i,?_⟩
  calc
    t^n ≤ t^n * expectation 1 T := le_mul_of_one_le_right pn (row_unit_lower n D hq)
    _ = expectation (t^n • (1 : Space (2^n))) T := by
      rw [expectation, expectation, Matrix.smul_mul, trace_smul, Complex.smul_re, smul_eq_mul]
    _ ≤ ∑ j, w j * f j := test
    _ ≤ ∑ j, w j * f i := sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hi j hj) (hw.1 j)
    _ = f i := by rw [← sum_mul, hw.2, one_mul]
    _ = _ := shear_row_energy hd q (p i)

theorem shear_rate_of_coeff {k : ℕ} (hk : 0 < k) (p : Fin k → Circle) (w : Fin k → ℝ)
    (hw : Prior w) {t : ℝ} (ht : 0 ≤ t)
    (hdom : t^(2^18*k^2) • (1 : Space (2^(2^18*k^2))) ≤
      ∑ i, w i • matTensorPow (shearFamily (p i)) (2^18*k^2))
    (q : ℕ → ℂ) (hq : q 0 = 1) (h0 : ∀ i, ‖rowJet (64*k) 0 q (p i)‖ ≤ 1/4)
    (hj : ∀ i l, 1 ≤ l → l ≤ 64*k →
      ‖rowJet (64*k) l q (p i)‖^2 ≤ 18 * (Nat.choose (64*k) l : ℝ)^2) :
    1/((2:ℝ)^19*k^2) ≤ 1-t := by
  have hd : 64*k ≤ 2^18*k^2 :=
    Nat.mul_le_mul (by decide) (show k ≤ k^2 by rw [pow_two]; exact Nat.le_mul_of_pos_left _ hk)
  obtain ⟨i,hi⟩ := shear_rate_point hk hd p w hw ht hdom q hq
  refine shear_rate_lower hk ht ⟨fun j => ‖rowJet (64*k) j q (p i)‖^2 /
    (Nat.choose (2^18*k^2) j : ℝ), ?_, ?_, hi⟩
  · simp only [Nat.choose_zero_right, Nat.cast_one, div_one]
    exact (pow_le_pow_left₀ (norm_nonneg _) (h0 i) 2).trans (by norm_num)
  · intro l hl hu
    exact div_le_div_of_nonneg_right (hj i l hl hu) (by positivity)

end QuantumSpectral
