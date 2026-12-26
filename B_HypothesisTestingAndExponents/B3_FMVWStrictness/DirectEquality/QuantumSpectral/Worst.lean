import QuantumSpectral.OrderLevel

/-! Rowwise constraints and the exponent of the largest error at each index. -/
namespace QuantumSpectral
open Filter

theorem worst_iff {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (o : Bool) (d r : ℝ) (a : ℕ → I → ℝ) (b : ℕ → J → ℝ) :
    Rows o d r a b ↔ (d : EReal) < level o (fun n => expo n (worst (a n))) ∧
      (r : EReal) < level false (fun n => expo n (worst (b n))) := by
  have at_index {K : Type} [Fintype K] [Nonempty K] {n : ℕ} (hn : 0 < n)
      (u : ℝ) (v : K → ℝ) :
      (u : EReal) ≤ expo n (worst v) ↔ ∀ i, scale u n * v i ≤ 1 := by
    rw [expo_iff hn, ← le_div_iff₀' (scale_pos u n), worst, Finset.sup'_le_iff]
    simp only [Finset.mem_univ, forall_const, le_div_iff₀' (scale_pos u n)]
  have pos : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  have rows {K : Type} [Fintype K] [Nonempty K] (p : Bool) (t : ℝ) (f : ℕ → K → ℝ) :
      (t : EReal) < level p (fun n => expo n (worst (f n))) ↔
        ∃ u > t, Occ p (fun n => ∀ i, scale u n * f n i ≤ 1) := by
    rw [level_iff]
    constructor
    · rintro ⟨u, hu, h⟩
      exact ⟨u, hu, (h.and_eventually pos).mono fun n hn =>
        (at_index hn.2 u (f n)).mp hn.1⟩
    · rintro ⟨u, hu, h⟩
      exact ⟨u, hu, (h.and_eventually pos).mono fun n hn =>
        (at_index hn.2 u (f n)).mpr hn.1⟩
  rw [rows o d a, rows false r b]
  constructor
  · rintro ⟨u, hu, v, hv, ha, hb⟩
    exact ⟨⟨u, hu, ha⟩, v, hv, hb⟩
  · rintro ⟨⟨u, hu, ha⟩, v, hv, hb⟩
    exact ⟨u, hu, v, hv, ha, hb⟩

end QuantumSpectral
