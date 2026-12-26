import QuantumCommon.GapBand
import QuantumCommon.GapFilter

/-! Frequency bounds for products of phase differences and their binomial polynomials. -/
noncomputable section
namespace QuantumCommon

private theorem gap_residual_bands (u : ℝ) (S : Finset ℝ) :
    freqBand u 0 S.card ((2:ℝ)^S.card) (fun x => gapResidual u S x) ∧
    freqBand u 1 S.card ((2:ℝ)^S.card) (fun x => 1 - gapResidual u S x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    constructor
    · simpa [gapResidual] using band_const u 1
    · simpa [gapResidual] using ((band_zero u 1 0).mono le_rfl le_rfl zero_le_one)
  | @insert y S hy ih =>
    have h (x : ℝ) : gapResidual u (insert y S) x =
        gapResidual u S x * (1 - gapPhase (u * (x - y))) := by
      rw [gapResidual, gapResidual, Finset.prod_insert hy, mul_comm]
    have g (x : ℝ) : 1 - gapResidual u (insert y S) x =
        (1 - gapResidual u S x) + gapResidual u S x * gapPhase (u * (x - y)) := by
      rw [h]
      ring
    have hp := band_shift u y
    have hc : freqBand u 0 1 1 (fun _ => 1) :=
      (band_const u 1).mono le_rfl zero_le_one (by simp)
    have hd : freqBand u 0 1 2 (fun x => 1 - gapPhase (u * (x - y))) := by
      simpa only [one_add_one_eq_two] using hc.sub (hp.mono zero_le_one le_rfl le_rfl)
    rw [Finset.card_insert_of_notMem hy, pow_succ]
    constructor
    · simp_rw [h]
      exact ih.1.mul hd
    · simp_rw [g]
      have h₁ := ih.2.mono le_rfl (Nat.le_succ S.card) le_rfl
      exact (h₁.add (ih.1.mul hp)).mono le_rfl le_rfl (by linarith)

private theorem gap_choose_bound (m : ℕ) :
    (∑ r ∈ Finset.range m, (Nat.choose (2*m) r : ℝ)) ≤ (2:ℝ)^(2*m) := by
  calc
    _ ≤ ∑ r ∈ Finset.range (2*m+1), (Nat.choose (2*m) r : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun _ _ _ => Nat.cast_nonneg _)
    _ = _ := by simpa [one_add_one_eq_two] using (add_pow (1:ℝ) 1 (2*m)).symm

/-- The complementary product has no constant term, so every retained
binomial term starts at a positive multiple of the base frequency. -/
theorem gap_filter_band (u : ℝ) (S : Finset ℝ) {k m : ℕ} (hk : S.card ≤ k) (hm : 0 < m) :
    freqBand u m (2*m*k) ((2:ℝ)^((2*k+4)*m)) (fun x => gapMajor m (gapResidual u S x)) := by
  obtain ⟨h₀,h₁⟩ := gap_residual_bands u S
  have hA : (2:ℝ)^S.card ≤ (2:ℝ)^(k+1) :=
    pow_le_pow_right₀ (by norm_num) (hk.trans (Nat.le_succ _))
  have hw := h₀.mono le_rfl hk hA
  have hg := h₁.mono le_rfl hk hA
  let a := fun r => (Nat.choose (2*m) r : ℝ) * ((2:ℝ)^(k+1))^(2*m)
  let f := fun (r : ℕ) (x : ℝ) => (Nat.choose (2*m) r : ℂ) * gapResidual u S x ^ r *
    (1 - gapResidual u S x)^(2*m-r)
  have hf (r : ℕ) (hr : r ∈ Finset.range m) : freqBand u m (2*m*k) (a r) (f r) := by
    have hlt := Finset.mem_range.mp hr
    have hle : r ≤ 2*m := by omega
    apply (((band_const u (Nat.choose (2*m) r)).mul (hw.pow r)).mul (hg.pow (2*m-r))).mono
    · simp only [zero_mul, zero_add, one_mul]
      omega
    · rw [zero_add, ← Nat.mul_add, Nat.add_sub_of_le hle, Nat.mul_comm]
    · dsimp [a]
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hle]
      simp
  apply (freqBand.sum (Finset.range m) (a := a) (f := f) hf).mono le_rfl le_rfl
  dsimp [a]
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (gap_choose_bound m) (by positivity)).trans ?_
  rw [← pow_mul, ← pow_add, show 2*m + (k+1)*(2*m) = (2*k+4)*m by ring]

end QuantumCommon
