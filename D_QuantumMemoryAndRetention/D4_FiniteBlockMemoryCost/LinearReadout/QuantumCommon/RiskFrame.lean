import QuantumCommon.RiskData

/-! The cross sum of risks of two families with pointwise frame bounds. -/
noncomputable section
namespace QuantumCommon

private theorem risk_frame_point {d : ℕ} (a b : Fin d → ℝ) (P Q u : ℝ)
    (ha : ∑ i, a i ≤ 2 * P) (hb : ∑ j, b j ≤ 2 * Q) (hu : 0 ≤ u) :
    ∑ i, ∑ j, min (a i) (u * b j) ≤ 2 * (d : ℝ) * min P (u * Q) := by
  rcases le_total P (u * Q) with h | h
  · rw [min_eq_left h]
    calc
      _ ≤ ∑ i, ∑ _j : Fin d, a i :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun _ _ => min_le_left _ _
      _ = (d : ℝ) * ∑ i, a i := by simp [Finset.mul_sum]
      _ ≤ (d : ℝ) * (2 * P) := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)
      _ = _ := by ring
  · rw [min_eq_right h, Finset.sum_comm]
    calc
      _ ≤ ∑ j, ∑ _i : Fin d, u * b j :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun _ _ => min_le_right _ _
      _ = (d : ℝ) * (u * ∑ j, b j) := by simp [Finset.mul_sum]
      _ ≤ (d : ℝ) * (u * (2 * Q)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hu) (Nat.cast_nonneg _)
      _ = _ := by ring

theorem risk_frame {I : Type} [Fintype I] {d : ℕ}
    {A B : Fin d → I → ℝ} {P Q : I → ℝ}
    (hA : ∀ l, ∑ i, A i l ≤ 2 * P l) (hB : ∀ l, ∑ j, B j l ≤ 2 * Q l)
    {u : ℝ} (hu : 0 ≤ u) :
    ∑ i, ∑ j, readoutRisk (A i) (B j) u ≤ 2 * (d : ℝ) * readoutRisk P Q u := by
  unfold readoutRisk
  calc
    _ = ∑ l, ∑ i, ∑ j, min (A i l) (u * B j l) := by
      exact Finset.sum_comm_cycle
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun l _ =>
        risk_frame_point (fun i => A i l) (fun j => B j l) (P l) (Q l) u (hA l) (hB l) hu

end QuantumCommon

