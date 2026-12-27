import LpiLiftUnit

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms NonorthogonalBalancing SupportCompletion
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

open MvPolynomial

variable {D : Type} {n : ℕ}

variable [Fintype D] [DecidableEq D]

theorem row_orbit_bound (a : D × D →₀ ℕ) :
    ‖rowOrbit n a‖ ≤ ((wordRows n a).card:ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  simpa using Finset.sum_le_sum (s := wordRows n a)
    (fun p _ => slot_single_bound p.1 p.2)

theorem symbol_lift_one (a : D × D →₀ ℕ) (ha : a.degree = n) (z : ℂ) :
    ∃ A : Sq (Fin n → D), SlotSymm A ∧ Symbolic A = monomial a z ∧ ‖A‖ ≤ ‖z‖ := by
  have hc : 0 < (wordRows n a).card := Finset.card_pos.mpr (word_rows_nonempty ha)
  let c : ℂ := z / ((wordRows n a).card:ℂ)
  refine ⟨c • rowOrbit n a,?_,?_,?_⟩
  · intro x y e
    simp only [Matrix.smul_apply,row_orbit_symm a x y e]
  · rw [symbol_smul,row_orbit_symbol,← mul_assoc,← map_mul]
    unfold c
    rw [div_mul_cancel₀ _ (by positivity),C_mul_monomial,mul_one]
  rw [norm_smul]
  refine (mul_le_mul_of_nonneg_left (row_orbit_bound _) (norm_nonneg c)).trans ?_
  unfold c
  rw [norm_div,Complex.norm_natCast,div_mul_cancel₀ _ (by positivity)]

theorem symbol_lift_mass {f : MvPolynomial (D × D) ℂ} (hf : f.IsHomogeneous n) :
    ∃ A : Sq (Fin n → D), SlotSymm A ∧ Symbolic A = f ∧ ‖A‖ ≤ Mass (Scale 1) f := by
  classical
  have h (d : D × D →₀ ℕ) :
      ∃ A : Sq (Fin n → D), SlotSymm A ∧ Symbolic A = monomial d (f.coeff d) ∧
        ‖A‖ ≤ ‖f.coeff d‖ := by
    by_cases hd : d ∈ f.support
    · exact symbol_lift_one d (by simpa only [Finsupp.degree_eq_sum, Finsupp.weight_eq_sum,
        Pi.one_apply, smul_eq_mul,mul_one] using (hf (show f.coeff d ≠ 0 by simpa using hd))) _
    have hz : f.coeff d = 0 := by simpa using hd
    refine ⟨0,fun _ _ _ => rfl,?_,by simp⟩
    simp [hz]
  choose A hA he hn using h
  refine ⟨∑ d ∈ f.support, A d,?_,?_,?_⟩
  · intro x y e
    rw [Matrix.sum_apply,Matrix.sum_apply]
    exact Finset.sum_congr rfl fun d _ => hA d x y e
  · rw [symbol_sum]
    exact (Finset.sum_congr rfl (fun d _ => he d)).trans (MvPolynomial.as_sum f).symm
  refine (norm_sum_le _ _).trans ?_
  simpa only [one_pow,mul_one] using Finset.sum_le_sum (s := f.support) (fun d _ => hn d)

theorem symbol_lift {f : MvPolynomial (D × D) ℂ} (hf : f.IsHomogeneous n) :
    ∃ A : Sq (Fin n → D), SlotSymm A ∧ Symbolic A = f ∧
      ‖A‖ ≤ (Fintype.card D + 1:ℝ)^n * Mass (Scale 1) f := by
  obtain ⟨A,ha,he,hn⟩ := symbol_lift_mass hf
  refine ⟨A,ha,he,hn.trans ?_⟩
  exact le_mul_of_one_le_left ((norm_nonneg _).trans hn)
    (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)))

end LocalPolynomialInterpolation
