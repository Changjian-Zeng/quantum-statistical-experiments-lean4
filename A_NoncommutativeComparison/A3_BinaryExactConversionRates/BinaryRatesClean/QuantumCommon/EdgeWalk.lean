import QuantumCommon.EdgeWalkPeak

/-! Strict propagation from the last maximum in a nearest-neighbor
inequality. One strictly smaller reachable value already precludes
exact recovery after any positive number of steps. -/
namespace QuantumCommon

theorem walk_peak_lt (f : ℕ → ℤ → ℝ) {a : ℝ} (ha : 0 < a)
    (hs : ∀ n (j : ℤ), f (n+1) j ≤ a * (f n (j+1) + f n (j-1)))
    {J : ℤ} (hmax : ∀ j, f 0 j ≤ f 0 J)
    (hr : ∀ j, J < j → f 0 j < f 0 J) {m : ℕ} (hm : 0 < m) :
    f m J < (2*a)^m * f 0 J := by
  have hw (n : ℕ) : ∀ j : ℤ, f n j ≤ (2*a)^n * f 0 J ∧
      (J < j + (n:ℤ) → f n j < (2*a)^n * f 0 J) := by
    induction n with
    | zero =>
      intro j
      simpa using And.intro (hmax j) (hr j)
    | succ n ih =>
      intro j
      have he : (2*a)^(n+1) * f 0 J =
          a * ((2*a)^n * f 0 J + (2*a)^n * f 0 J) := by rw [pow_succ]; ring
      rw [he]
      constructor
      · exact (hs n j).trans (mul_le_mul_of_nonneg_left
          (add_le_add (ih (j+1)).1 (ih (j-1)).1) ha.le)
      · intro hj
        exact (hs n j).trans_lt (mul_lt_mul_of_pos_left
          (add_lt_add_of_lt_of_le ((ih (j+1)).2 (by omega)) (ih (j-1)).1) ha)
  exact (hw m J).2 (by omega)

theorem walk_impossible (f : ℕ → ℤ → ℝ) (hp : 0 < f 0 0)
    (hb : ∀ j : ℤ, f 0 j ≤ min ((2:ℝ)^j) ((2:ℝ)^(-j)))
    (hs : ∀ n (j : ℤ), f (n+1) j ≤ (2/5)*(f n (j+1)+ f n (j-1)))
    {m : ℕ} (hm : 0 < m) (hl : ∀ j : ℤ, (4/5:ℝ)^m * f 0 j ≤ f m j) : False := by
  obtain ⟨J,hmax,hr⟩ := edge_rightmost (f 0) hp hb
  have h := walk_peak_lt f (by norm_num : (0:ℝ) < 2/5) hs hmax hr hm
  rw [show (2:ℝ)*(2/5) = 4/5 by norm_num] at h
  exact h.not_ge (hl J)

end QuantumCommon
