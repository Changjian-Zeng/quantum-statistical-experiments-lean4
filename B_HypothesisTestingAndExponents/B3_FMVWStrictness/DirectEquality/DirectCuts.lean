import QuantumSpectral.StrictWindow
import QuantumSpectral.SymCount

/-! Strict cuts of the direct exponent for two pairs of positive semidefinite matrices. -/
namespace QuantumSpectral

open Filter Matrix Set
open scoped MatrixOrder ComplexOrder

variable {m : ℕ}

private theorem decay_half {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 2 * scale (-ε) n ≤ Real.exp (-(n : ℝ) * (ε / 2)) := by
  have gt : 1 < Real.exp (ε / 2) := Real.one_lt_exp_iff.mpr (half_pos he)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt gt).eventually
    (eventually_ge_atTop (2 : ℝ))] with n hn
  calc
    _ ≤ (Real.exp (ε / 2)) ^ n * scale (-ε) n :=
      mul_le_mul_of_nonneg_right hn (scale_pos _ _).le
    _ = _ := by
      rw [← Real.exp_nat_mul, scale, ← Real.exp_add]
      congr 1
      ring

private theorem gain_rate {x d ε : ℝ} {n : ℕ}
    (h : scale d n * x ≤ Real.exp (-(n : ℝ) * ε)) :
    scale (ε + d) n * x ≤ 1 := by
  rw [scale_plus, mul_assoc]
  apply (mul_le_mul_of_nonneg_left h (scale_pos ε n).le).trans
  rw [scale, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]

private theorem direct_cut_occ (X Y : Fin 2 → Space m)
    (hx : ∀ i, (X i).PosSemidef) (hy : ∀ i, (Y i).PosSemidef)
    (o : Bool) (d r : ℝ) :
    (d : EReal) < direct (repeated X) (repeated Y) o r ↔
      ∃ ε : ℝ, 0 < ε ∧ Occ o (fun n =>
        Allows (blockRows (range X) d n) (blockRows (range Y) r n)
          (Real.exp (-(n : ℝ) * ε))) := by
  rw [direct_lt]
  constructor
  · intro h
    obtain ⟨ε, he, occ⟩ := scaled_rows X Y h
    refine ⟨ε / 2, half_pos he, (occ.and_eventually (decay_half he)).mono ?_⟩
    rintro n ⟨⟨T, ht, hT⟩, bound⟩
    exact ⟨T, ht, fun H hH G hG => (hT H hH G hG).trans bound⟩
  · rintro ⟨ε, he, occ⟩
    let good (n : ℕ) := Allows (blockRows (range X) d n) (blockRows (range Y) r n)
      (Real.exp (-(n : ℝ) * ε))
    have tests (n : ℕ) : ∃ T : Space (m^n), Eff T ∧
        (good n → ∀ i, scale (ε + d) n * (repeated X n i * (1 - T)).trace.re ≤ 1) ∧
        (∀ j, scale (ε + r) n * (repeated Y n j * T).trace.re ≤ 1) := by
      by_cases hn : good n
      · obtain ⟨T, ht, hT⟩ := hn
        have pair (i j : Fin 2) :
            scale d n * (repeated X n i * (1 - T)).trace.re +
            scale r n * (repeated Y n j * T).trace.re ≤ Real.exp (-(n : ℝ) * ε) := by
          have bound := hT _ ⟨X i, ⟨i, rfl⟩, rfl⟩ _ ⟨Y j, ⟨j, rfl⟩, rfl⟩
          simpa only [risk, repeated, Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using bound
        refine ⟨T, ht, fun _ i => gain_rate ?_, fun j => gain_rate ?_⟩
        · exact (le_add_of_nonneg_right (mul_nonneg (scale_pos r n).le
            (trace_pair (iid_positive (hy 0) n) ht.1))).trans (pair i 0)
        · exact (le_add_of_nonneg_left (mul_nonneg (scale_pos d n).le
            (trace_pair (iid_positive (hx 0) n) ht.2))).trans (pair 0 j)
      · exact ⟨0, ⟨PosSemidef.zero, by rw [sub_zero]; exact PosSemidef.one⟩,
          fun h => (hn h).elim, fun _ => by simp⟩
    choose T ht l b using tests
    exact ⟨T, ht, ε + d, lt_add_of_pos_left _ he, ε + r, lt_add_of_pos_left _ he,
      occ.mono l, Eventually.of_forall b⟩

theorem direct_cut (X Y : Fin 2 → Space m)
    (hx : ∀ i, (X i).PosSemidef) (hy : ∀ i, (Y i).PosSemidef) (d r : ℝ) :
    (d : EReal) < direct (repeated X) (repeated Y) true r ↔
      ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ n : ℕ in atTop,
        Allows (blockRows (range X) d n) (blockRows (range Y) r n)
          (Real.exp (-(n : ℝ) * ε)) :=
  direct_cut_occ X Y hx hy true d r

theorem direct_cut_eventually (X Y : Fin 2 → Space m)
    (hx : ∀ i, (X i).PosSemidef) (hy : ∀ i, (Y i).PosSemidef) (d r : ℝ) :
    (d : EReal) < direct (repeated X) (repeated Y) false r ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
        Allows (blockRows (range X) d n) (blockRows (range Y) r n)
          (Real.exp (-(n : ℝ) * ε)) :=
  direct_cut_occ X Y hx hy false d r

end QuantumSpectral

