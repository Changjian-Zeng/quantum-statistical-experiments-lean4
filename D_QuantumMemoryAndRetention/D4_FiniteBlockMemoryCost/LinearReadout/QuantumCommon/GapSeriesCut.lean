import QuantumCommon.GapDirichlet
import QuantumCommon.GapBand

/-! Finite exponential sums for powers of the squared phase average. -/
noncomputable section
namespace QuantumCommon

private theorem series_star (x : ℝ) : star (gapPhase x) = gapPhase (-x) := by
  apply mul_left_cancel₀ (show gapPhase x ≠ 0 from Complex.exp_ne_zero _)
  rw [phase_add, add_neg_cancel, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, phase_norm]
  simp [gapPhase]

theorem gap_series_square (N : ℕ) (x : ℝ) :
    (gapSmooth N 1 x : ℂ) = ∑ a : Fin N, ∑ b : Fin N,
      ((N : ℂ)^2)⁻¹ * gapPhase ((((a.val : ℤ) - b.val : ℤ) : ℝ) * x) := by
  rw [gapSmooth, mul_one, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def]
  rw [gapDirichlet, star_div₀, star_natCast, star_sum, div_mul_div_comm, ← sq,
    div_eq_inv_mul, Finset.sum_mul]
  simp only [Finset.mul_sum, series_star, phase_add, Int.cast_sub, Int.cast_natCast]
  simp only [sub_eq_add_neg, add_mul, neg_mul]
  simp_rw [← Fin.sum_univ_eq_sum_range]

theorem gap_series_terms (N p : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (a : I → ℂ) (r : I → ℤ),
      (∀ i, |r i| ≤ ((p*N : ℕ) : ℤ)) ∧
      ∀ x, (gapSmooth N p x : ℂ) = ∑ i, a i * gapPhase ((r i : ℝ) * x) := by
  induction p with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ => 1, fun _ => 0, by simp, ?_⟩
    simp [gapSmooth, gapPhase]
  | succ p ih =>
    obtain ⟨I, f, a, r, hr, h⟩ := ih
    refine ⟨I × Fin N × Fin N, inferInstance,
      fun i => a i.1 * ((N : ℂ)^2)⁻¹,
      fun i => r i.1 + ((i.2.1.val : ℤ) - i.2.2.val), ?_, ?_⟩
    · intro i
      rw [Nat.succ_mul, Nat.cast_add]
      exact (abs_add_le _ _).trans (add_le_add (hr _) (by rw [abs_le]; constructor <;> omega))
    · intro x
      have hx : gapSmooth N (p+1) x = gapSmooth N p x * gapSmooth N 1 x := by
        rw [gapSmooth,gapSmooth,gapSmooth,Nat.mul_add,pow_add]
      rw [hx,Complex.ofReal_mul,h,gap_series_square]
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro b _
      rw [Int.cast_add, add_mul, ← phase_add]
      ring

end QuantumCommon
