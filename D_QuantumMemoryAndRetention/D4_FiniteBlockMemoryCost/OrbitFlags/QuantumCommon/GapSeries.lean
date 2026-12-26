import QuantumCommon.GapSeriesCut
import QuantumCommon.GapGrid

/-! Exact reconstruction by a finite grid longer than twice the degree. -/
noncomputable section
namespace QuantumCommon

def gapMean (N p U : ℕ) : ℝ :=
  (∑ b ∈ Finset.range U, gapSmooth N p (gridArg U b)) / (U:ℝ)

variable {N p U : ℕ}

theorem gap_mean_floor (hn : 0 < N) (hp : 0 < p) (hu : 2*(p*N) < U) :
    1 ≤ (U:ℝ)*gapMean N p U := by
  have hu' := lt_trans (show 0 < 2*(p*N) by positivity) hu
  have huR : 0 < (U:ℝ) := by exact_mod_cast hu'
  have hN : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [gapMean, mul_div_cancel₀ _ huR.ne']
  refine le_trans ?_ (Finset.single_le_sum (f := fun b => gapSmooth N p (gridArg U b))
    (fun _ _ => by unfold gapSmooth; positivity) (Finset.mem_range.mpr hu'))
  simp [gridArg, gapSmooth, gapDirichlet, gapPhase, hN]

private theorem series_orth {i r : ℤ} (h : |i-r| < (U:ℤ)) :
    ∑ b ∈ Finset.range U, gapPhase ((i:ℝ)*gridArg U b) * gapPhase (-(r:ℝ)*gridArg U b) =
      if i = r then (U:ℂ) else 0 := by
  simp only [phase_add, ← add_mul, ← sub_eq_add_neg, ← Int.cast_sub]
  split
  · subst i
    simp [gapPhase]
  · exact grid_orthogonal (sub_ne_zero.mpr (by assumption)) h

private theorem series_shift {i : ℤ} (h : |i| < (U:ℤ)) (x : ℝ) :
    ∑ b ∈ Finset.range U, gapPhase ((i:ℝ)*(gridArg U b+x)) =
      ∑ b ∈ Finset.range U, gapPhase ((i:ℝ)*gridArg U b) := by
  by_cases hi : i = 0
  · simp [hi]
  simp only [mul_add, ← phase_add, ← Finset.sum_mul, grid_orthogonal hi h, zero_mul]

theorem gap_average (hn : 0 < N) (hp : 0 < p) (hu : 2*(p*N) < U) (x : ℝ) :
    ∑ b ∈ Finset.range U, gapSmooth N p (gridArg U b+x) = (U:ℝ)*gapMean N p U := by
  have hu' : 0 < (U:ℝ) := by exact_mod_cast lt_trans (show 0 < 2*(p*N) by positivity) hu
  rw [gapMean, mul_div_cancel₀ _ hu'.ne']
  obtain ⟨I,f,a,r,hr,h⟩ := gap_series_terms N p
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, h]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range U) (t := Finset.univ)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum, ← Finset.mul_sum, series_shift (i := r i) (by have := hr i; omega)]

theorem gap_mean_one (hn : 0 < N) (hu : 2*N < U) : gapMean N 1 U = 1/(N:ℝ) := by
  have hN : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hU : (U:ℂ) ≠ 0 := by exact_mod_cast (show U ≠ 0 by omega)
  have h (a b : Fin N) :
      ∑ j ∈ Finset.range U, gapPhase ((((a.val:ℤ) - b.val:ℤ):ℝ) * gridArg U j) =
      if a = b then (U:ℂ) else 0 := by
    split
    · subst b
      simp [gapPhase]
    · have hab : a.val ≠ b.val := Fin.val_ne_of_ne (by assumption)
      exact grid_orthogonal (by omega) (by rw [abs_lt]; omega)
  apply Complex.ofReal_injective
  simp only [gapMean, Complex.ofReal_div, Complex.ofReal_sum, gap_series_square,
    Complex.ofReal_natCast, Complex.ofReal_one]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.range U) (t := Finset.univ), ← Finset.mul_sum, h]
  simp
  field_simp

theorem gap_series (hn : 0 < N) (hp : 0 < p) (hu : 2*(p*N) < U) :
    ∃ c : ℤ → ℂ, c 0 = (gapMean N p U : ℂ) ∧ (∀ r, ‖c r‖ ≤ gapMean N p U) ∧
      ∀ x, (gapSmooth N p x : ℂ) =
        ∑ r ∈ Finset.Icc (-((p*N:ℕ):ℤ)) ((p*N:ℕ):ℤ), c r * gapPhase ((r:ℝ)*x) := by
  have hU : 0 < U := lt_trans (show 0 < 2*(p*N) by positivity) hu
  have hUc : (U:ℂ) ≠ 0 := by exact_mod_cast hU.ne'
  let c := fun (r : ℤ) => (∑ b ∈ Finset.range U, (gapSmooth N p (gridArg U b):ℂ) *
    gapPhase (-(r:ℝ)*gridArg U b)) / (U:ℂ)
  refine ⟨c, ?_, ?_, ?_⟩
  · simp [c,gapPhase,gapMean]
  · intro r
    unfold c gapMean
    rw [norm_div, Complex.norm_natCast]
    refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro b _
    rw [norm_mul, phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by unfold gapSmooth; positivity)]
  intro x
  obtain ⟨I,f,a,r,hr,h⟩ := gap_series_terms N p
  let S := Finset.Icc (-((p*N:ℕ):ℤ)) ((p*N:ℕ):ℤ)
  have hc (t : ℤ) (ht : t ∈ S) :
      c t = ∑ i, if r i = t then a i else 0 := by
    dsimp [c]
    simp only [h, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    have hh := abs_le.mp (hr i)
    have ht' := Finset.mem_Icc.mp ht
    have he : |r i - t| < (U:ℤ) := by rw [abs_lt]; omega
    simp only [mul_assoc, ← Finset.mul_sum, series_orth he]
    split <;> simp [hUc]
  rw [h]
  change _ = ∑ t ∈ S, c t * _
  rw [Finset.sum_congr rfl (fun (t : ℤ) (ht : t ∈ S) => congrArg (fun z => z * gapPhase ((t:ℝ)*x)) (hc t ht))]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have hi : r i ∈ S := Finset.mem_Icc.mpr (abs_le.mp (hr i))
  simp [ite_mul,hi]

end QuantumCommon
