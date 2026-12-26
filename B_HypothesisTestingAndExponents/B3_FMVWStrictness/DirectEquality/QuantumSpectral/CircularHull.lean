import QuantumSpectral.CircularHullBound
import QuantumSpectral.PolyParts

/-! On a circular set, homogeneous polynomial tests determine the entire hull. -/
namespace QuantumSpectral

theorem circular_hull {m : ℕ} {S : Set (Space m)} {X : Space m} (ne : S.Nonempty)
    (h : ∀ Z ∈ S, ∀ c : ℂ, ‖c‖ = 1 → c • Z ∈ S)
    (hs : ∀ (n : ℕ) (p : Space m → ℂ), Homogeneous n p → ∀ b : ℝ,
      (∀ Y ∈ S, ‖p Y‖ ≤ b) → ‖p X‖ ≤ b) : X ∈ hull S := by
  intro p hp b hb
  obtain ⟨Z, hz⟩ := ne
  have b0 := (norm_nonneg _).trans (hb Z hz)
  obtain ⟨N, split⟩ := poly_parts hp
  apply linear_power_bound b0 N
  intro k
  obtain ⟨parts, hom, eq⟩ := split k
  have bound (j) (hj : j ∈ Finset.range (N*k+1)) : ‖parts j X‖ ≤ b^k := by
    apply hs _ _ (hom j)
    intro Y hy
    apply circle_coefficient (fun i => parts i Y) (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    intro c hc
    rw [← eq c Y, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb _ (h Y hy c hc)) k
  have total := eq 1 X
  simp only [one_smul, one_pow, one_mul] at total
  rw [← norm_pow, total]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum bound).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end QuantumSpectral
