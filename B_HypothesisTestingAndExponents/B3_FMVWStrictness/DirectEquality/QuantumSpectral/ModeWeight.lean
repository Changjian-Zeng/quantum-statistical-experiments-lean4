import QuantumSpectral.ModeMaximum

noncomputable section
namespace QuantumSpectral
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- Square roots of the empirical frequencies, with zero vector for the empty word. -/
theorem type_mass (q : ι → Fin (n+1)) (h : 0 < multiplicity n q) :
    ∃ z : ι → ℂ, (∑ i, ‖z i‖^2) ≤ 1 ∧
      1 ≤ ((n:ℝ)+1)^Fintype.card ι * (multiplicity n q : ℝ) * ‖monomialAt n q z‖^2 := by
  have ht : (∑ i, (q i).val) = n := by
    obtain ⟨w, rfl⟩ := mode_witness h
    exact tag_total w
  let z : ι → ℂ := fun i => Real.sqrt (((q i).val : ℝ) / n)
  have hz (i : ι) : ‖z i‖^2 = ((q i).val : ℝ) / n := by
    rw [show z i = (Real.sqrt (((q i).val : ℝ) / n) : ℂ) from rfl,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]
  refine ⟨z, ?_, ?_⟩
  · simp only [hz, ← sum_div, ← Nat.cast_sum, ht]
    by_cases hn : n = 0
    · simp [hn]
    · exact le_of_eq (div_self (by exact_mod_cast hn))
  · have he : ‖monomialAt n q z‖^2 =
        (∏ i, ((q i).val : ℝ) ^ (q i).val) / (n:ℝ)^n := by
      rw [monomialAt, norm_prod, ← prod_pow]
      simp only [norm_pow, pow_right_comm _ _ 2, hz, div_pow, prod_div_distrib,
        prod_pow_eq_pow_sum, ht]
    have hp : 0 < (n:ℝ)^n := by
      cases n with
      | zero => simp
      | succ n => positivity
    rw [he, ← mul_div_assoc, le_div_iff₀ hp, one_mul]
    exact_mod_cast empirical_bound q h

end QuantumSpectral
