import QuantumSpectral.Decay

namespace QuantumSpectral
open Filter

private theorem total_bound {I : Type} [Fintype I] (v : I → ℝ) (c : ℝ)
    (h : ∀ i, c * v i ≤ 1) : c * (∑ i, v i) ≤ (Fintype.card I : ℝ) := by
  rw [Finset.mul_sum]
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i)

private theorem each_bound {I : Type} [Fintype I] (v : I → ℝ) (hv : ∀ i, 0 ≤ v i)
    {x : ℝ} {n : ℕ} (h : scale x n * (∑ i, v i) ≤ 1) (i : I) : scale x n * v i ≤ 1 :=
  (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hv j) (Finset.mem_univ i))
    (scale_pos x n).le).trans h

/-- At each successful index all rows use the same test. The slack in both
exponents absorbs the two fixed cardinalities, including empty families. -/
theorem rows_iff {I J : Type} [Fintype I] [Fintype J] {o : Bool} {d r : ℝ}
    (a : ℕ → I → ℝ) (b : ℕ → J → ℝ)
    (ha : ∀ n i, 0 ≤ a n i) (hb : ∀ n j, 0 ≤ b n j) :
    Rows o d r a b ↔ Fits o d r (fun n => ∑ i, a n i) (fun n => ∑ j, b n j) := by
  constructor
  · rintro ⟨u, hu, v, hv, hA, hB⟩
    obtain ⟨x, dx, xu⟩ := exists_between hu
    obtain ⟨y, ry, yv⟩ := exists_between hv
    refine ⟨x, dx, y, ry, ?_, ?_⟩
    · exact (hA.and_eventually (absorb xu (Fintype.card I))).mono fun n hn =>
        hn.2 _ (total_bound (a n) _ hn.1)
    · exact (hB.and (absorb yv (Fintype.card J))).mono fun n hn =>
        hn.2 _ (total_bound (b n) _ hn.1)
  · rintro ⟨u, hu, v, hv, hA, hB⟩
    exact ⟨u, hu, v, hv, hA.mono fun n h => each_bound (a n) (ha n) h,
      hB.mono fun n h => each_bound (b n) (hb n) h⟩

end QuantumSpectral
