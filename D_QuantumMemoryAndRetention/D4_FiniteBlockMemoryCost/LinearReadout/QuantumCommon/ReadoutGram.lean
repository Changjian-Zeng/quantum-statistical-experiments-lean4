import QuantumCommon.Core

/-! Completing two subprobability vectors with disjoint extra outcomes. -/
namespace QuantumCommon

private theorem readout_sqrt_norm {x : ℝ} (hx : 0 ≤ x) :
    ‖(Real.sqrt x : ℂ)‖ ^ 2 = x := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hx]

/-- Each new coordinate is private to one vector, so normalization preserves
the inner product of the original square-root amplitudes. -/
theorem readout_gram {I : Type} [Fintype I] {a b : I → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ha' : ∑ i, a i ≤ 1) (hb' : ∑ i, b i ≤ 1) :
    ∃ v w : I ⊕ Fin 2 → ℂ, (∑ x, ‖v x‖ ^ 2) = 1 ∧ (∑ x, ‖w x‖ ^ 2) = 1 ∧
      (∑ x, star (v x) * w x) = ((∑ i, Real.sqrt (a i * b i) : ℝ) : ℂ) ∧
      (∀ i, ‖v (.inl i)‖ ^ 2 = a i ∧ ‖w (.inl i)‖ ^ 2 = b i) ∧
      (∀ j, v (.inr j) = 0 ∨ w (.inr j) = 0) := by
  let v : I ⊕ Fin 2 → ℂ := Sum.elim (fun i => (Real.sqrt (a i) : ℂ))
    ![(Real.sqrt (1 - ∑ i, a i) : ℂ), 0]
  let w : I ⊕ Fin 2 → ℂ := Sum.elim (fun i => (Real.sqrt (b i) : ℂ))
    ![0, (Real.sqrt (1 - ∑ i, b i) : ℂ)]
  have hv (i : I) : ‖v (.inl i)‖ ^ 2 = a i := readout_sqrt_norm (ha i)
  have hw (i : I) : ‖w (.inl i)‖ ^ 2 = b i := readout_sqrt_norm (hb i)
  refine ⟨v,w,?_,?_,?_,fun i => ⟨hv i,hw i⟩,?_⟩
  · rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    simp only [hv]
    change (∑ i, a i) + (‖(Real.sqrt (1 - ∑ i, a i) : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2) = 1
    rw [readout_sqrt_norm (sub_nonneg.mpr ha'), norm_zero]
    ring
  · rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    simp only [hw]
    change (∑ i, b i) + (‖(0 : ℂ)‖ ^ 2 + ‖(Real.sqrt (1 - ∑ i, b i) : ℂ)‖ ^ 2) = 1
    rw [readout_sqrt_norm (sub_nonneg.mpr hb'), norm_zero]
    ring
  · rw [Fintype.sum_sum_type, Fin.sum_univ_two, Complex.ofReal_sum]
    have h0 : w (.inr 0) = 0 := rfl
    have h1 : v (.inr 1) = 0 := rfl
    rw [h0, h1, star_zero, mul_zero, zero_mul, zero_add, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    change star (Real.sqrt (a i) : ℂ) * (Real.sqrt (b i) : ℂ) = _
    rw [Complex.star_def, Complex.conj_ofReal, Real.sqrt_mul (ha i), Complex.ofReal_mul]
  · intro j
    fin_cases j
    · exact Or.inr rfl
    · exact Or.inl rfl

end QuantumCommon
