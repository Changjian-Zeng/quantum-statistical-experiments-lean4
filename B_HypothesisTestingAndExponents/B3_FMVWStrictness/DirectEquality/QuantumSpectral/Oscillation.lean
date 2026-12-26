import QuantumSpectral.PathSpace

/-! Separated values along a continuous scalar path. -/
namespace QuantumSpectral

theorem path_separated (F : unitInterval → ℂ) (hF : Continuous F) {b : ℝ} (hb : 0 ≤ b)
    (k : ℕ) (h : (k : ℝ) * b < ‖F 1 - F 0‖) :
    ∃ s : Fin (k+1) → unitInterval, ∀ i j, i ≠ j → b < ‖F (s i) - F (s j)‖ := by
  by_cases hk : k = 0
  · subst k
    exact ⟨fun _ => 0, fun i j ne => (ne (by omega)).elim⟩
  have pk : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  let δ := ‖F 1 - F 0‖ / (k : ℝ)
  have gap : b < δ := (lt_div_iff₀ pk).mpr (by rwa [mul_comm])
  have pos := hb.trans_lt gap
  have total : (k : ℝ) * δ = ‖F 1 - F 0‖ := by unfold δ; field_simp
  let g := fun t => ‖F t - F 0‖
  have cg : Continuous g := (hF.sub (show Continuous (fun _ : unitInterval => F 0) from continuous_const)).norm
  have hit (i : Fin (k+1)) : ∃ s, g s = (i.val : ℝ) * δ := by
    have hi : (i.val : ℝ) ≤ k := Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)
    have mem : (i.val : ℝ) * δ ∈ Set.Icc (g 0) (g 1) := by
      constructor
      · simpa [g] using mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) pos.le
      · exact (mul_le_mul_of_nonneg_right hi pos.le).trans_eq total
    obtain ⟨s, _, hs⟩ :=
      intermediate_value_Icc (show (0 : unitInterval) ≤ 1 from bot_le) cg.continuousOn mem
    exact ⟨s, hs⟩
  choose s hs using hit
  have sep (i j : Fin (k+1)) (lt : j < i) : b < ‖F (s i) - F (s j)‖ := by
    have step : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by
      exact_mod_cast (show j.val + 1 ≤ i.val from lt)
    have dist : g (s i) ≤ ‖F (s i) - F (s j)‖ + g (s j) := by
      simpa only [g, dist_eq_norm] using dist_triangle (F (s i)) (F (s j)) (F 0)
    rw [hs i, hs j] at dist
    linarith only [gap, dist, mul_le_mul_of_nonneg_right step pos.le]
  refine ⟨s, fun i j ne => ?_⟩
  rcases lt_or_gt_of_ne ne with lt | gt
  · rw [norm_sub_rev]
    exact sep j i lt
  · exact sep i j gt

end QuantumSpectral
