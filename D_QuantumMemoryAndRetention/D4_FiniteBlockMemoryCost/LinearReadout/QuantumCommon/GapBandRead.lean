import QuantumCommon.GapBand

/-! Simultaneous weighted evaluation of functions on a common frequency band. -/
namespace QuantumCommon

variable {l r : ℕ} {u A M : ℝ}

/-- A point mass gives a uniform bound even when the band is empty. -/
theorem freqBand.bound {f : ℝ → ℂ} (h : freqBand u l r A f) (x : ℝ) : ‖f x‖ ≤ A := by
  have ht := h.2 (fun _ : Unit => x) (fun _ => 1) 1 zero_le_one
    (fun _ _ _ => by simp [phase_norm])
  simpa using ht

/-- Each outcome may use a different function. Summing responses over the
whole frequency interval avoids selecting a maximizing frequency. -/
theorem gap_band_read {I J : Type} [Fintype I] [Fintype J]
    {p : J → I → ℝ} {x : I → ℝ} {f : J → ℝ → ℂ}
    (hf : ∀ j, freqBand u l r A (f j)) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hb : ∀ a : ℕ, l ≤ a → a ≤ r → ∑ j, ‖probeChar p x ((a : ℝ) * u) j‖ ≤ M) :
    ∑ j, ‖∑ i, (p j i : ℂ) * f j (x i)‖ ≤ A * ((r + 1 : ℕ) : ℝ) * M := by
  let Z := fun j a => ‖probeChar p x ((a : ℕ) * u) j‖
  have hn (j : J) (a : ℕ) (_ : a ∈ Finset.Icc l r) : 0 ≤ Z j a := norm_nonneg _
  have hc : (Finset.Icc l r).card ≤ r + 1 := by
    calc
      _ ≤ (Finset.range (r + 1)).card := Finset.card_le_card (by
        intro a ha
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp ha).2))
      _ = r + 1 := Finset.card_range _
  calc
    _ ≤ ∑ j, A * ∑ a ∈ Finset.Icc l r, Z j a := by
      apply Finset.sum_le_sum
      intro j _
      exact (hf j).2 x (fun i => (p j i : ℂ)) _ (Finset.sum_nonneg (hn j))
        (fun _ hl hr => Finset.single_le_sum (hn j) (Finset.mem_Icc.mpr ⟨hl, hr⟩))
    _ = A * ∑ a ∈ Finset.Icc l r, ∑ j, Z j a := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ A * ∑ _a ∈ Finset.Icc l r, M := by
      apply mul_le_mul_of_nonneg_left _ hA
      exact Finset.sum_le_sum fun a ha => hb a (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hM) hA

end QuantumCommon
