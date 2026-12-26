import QuantumCommon.WaveGeometric

/-! A common truncation index for all nonnegative scales. -/
noncomputable section
namespace QuantumCommon

def waveRatio (α : ℝ) : ℝ := Real.exp (α - 1/2)

theorem wave_ratio {α : ℝ} (ha : α < 1/2) : 0 ≤ waveRatio α ∧ waveRatio α < 1 := by
  refine ⟨(Real.exp_pos _).le, ?_⟩
  simpa only [waveRatio, Real.exp_zero] using Real.exp_lt_exp.mpr (sub_neg.mpr ha)

theorem wave_decay (α A B L : ℝ) (l j : ℕ) :
    (L * Real.exp (α*((l:ℝ)+j))) * (A * Real.exp (-(l:ℝ)/2)) *
      (B * Real.exp (-(j:ℝ)/2)) = (L*A*B) * waveRatio α ^ l * waveRatio α ^ j := by
  have he : Real.exp (α*((l:ℝ)+j)) * Real.exp (-(l:ℝ)/2) * Real.exp (-(j:ℝ)/2) =
      waveRatio α ^ l * waveRatio α ^ j := by
    rw [waveRatio, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
      ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [mul_assoc (L*A*B), ← he]
  ring

theorem wave_decay_threshold (A B : ℝ) {α ε : ℝ}
    (ha : α < 1/2) (he : 0 < ε) :
    ∃ R : ℕ, ∀ L : ℝ, 0 ≤ L →
      2*(L*A*B)*waveRatio α^R/(1-waveRatio α)^2 ≤ L*ε := by
  obtain ⟨hr,hlt⟩ := wave_ratio ha
  obtain ⟨R,hR⟩ := wave_geometric_small (C := A*B) hr hlt he
  refine ⟨R, fun L hL => ?_⟩
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hR hL)

theorem wave_decay_cut {α A B ε : ℝ} (ha : α < 1/2) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (he : 0 < ε) :
    ∃ R : ℕ, ∀ L : ℝ, 0 ≤ L → ∀ N : ℕ, R ≤ N → ∀ f : ℕ → ℕ → ℝ,
      (∀ l < N, ∀ j < N, R ≤ l ∨ R ≤ j →
        f l j ≤ (L * Real.exp (α*((l:ℝ)+j))) * (A * Real.exp (-(l:ℝ)/2)) *
          (B * Real.exp (-(j:ℝ)/2))) →
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, f i j) -
        (∑ i ∈ Finset.range R, ∑ j ∈ Finset.range R, f i j) ≤ L * ε := by
  obtain ⟨hr,hlt⟩ := wave_ratio ha
  obtain ⟨R,hR⟩ := wave_decay_threshold A B ha he
  refine ⟨R,?_⟩
  intro L hL N hn f hf
  have h := wave_geometric f hn (mul_nonneg (mul_nonneg hL hA) hB) hr hlt
    (fun l hl j hj h => (hf l hl j hj h).trans_eq (wave_decay α A B L l j))
  exact h.trans (hR L hL)

end QuantumCommon
