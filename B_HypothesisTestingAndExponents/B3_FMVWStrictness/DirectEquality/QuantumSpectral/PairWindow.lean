import QuantumSpectral.Families

/-! A common pair of exponents for a finite array of separate tests. -/
namespace QuantumSpectral
open Filter

private theorem common_bound {K : Type} [Fintype K] [Nonempty K]
    (a : ℕ → K → ℝ) (d : ℝ)
    (h : ∀ k, ∃ u > d, ∀ᶠ n in atTop, scale u n * a n k ≤ 1) :
    ∃ u > d, ∀ᶠ n in atTop, 16 * (∑ k, scale u n * a n k) ≤ 1 := by
  choose x dx hx using h
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
  obtain ⟨v, dv, vk⟩ := exists_between (dx k)
  obtain ⟨u, du, uv⟩ := exists_between dv
  have bounds : ∀ᶠ n in atTop, ∀ j, scale v n * a n j ≤ 1 := by
    refine eventually_all.mpr fun j => ?_
    have lt := vk.trans_le (hk j (Finset.mem_univ j))
    exact ((hx j).and (absorb lt 1)).mono fun n hn => hn.2 _ hn.1
  refine ⟨u, du, ?_⟩
  filter_upwards [bounds, absorb uv (16 * (Fintype.card K : ℝ))] with n bn en
  rw [← Finset.mul_sum, mul_left_comm]
  apply en
  rw [mul_left_comm, Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => bn j)

/-- Every pair has its own effect at each index. Only the two exponents
and the eventual threshold are shared by all label pairs. -/
theorem pair_window {D : ℕ → ℕ} {I J : Type} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J]
    (X : (n : ℕ) → I → Mat (Fin (D n))) (Y : (n : ℕ) → J → Mat (Fin (D n)))
    (d r : ℝ) (h : ∀ i j, Attains false d r (fun n => X n i) (fun n => Y n j)) :
    ∃ u > d, ∃ v > r, ∃ T : (n : ℕ) → I → J → Mat (Fin (D n)),
      (∀ n i j, Eff (T n i j)) ∧ ∀ᶠ n in atTop,
        8 * (∑ i, ∑ j, (scale u n * (X n i * (1-T n i j)).trace.re +
          scale v n * (Y n j * T n i j).trace.re)) ≤ 1 := by
  have pick (i : I) (j : J) :
      ∃ T : (n : ℕ) → Mat (Fin (D n)), (∀ n, Eff (T n)) ∧
        (∃ u > d, ∀ᶠ n in atTop, scale u n * (X n i * (1-T n)).trace.re ≤ 1) ∧
        (∃ v > r, ∀ᶠ n in atTop, scale v n * (Y n j * T n).trace.re ≤ 1) := by
    obtain ⟨T, ht, u, du, v, rv, ha, hb⟩ := h i j
    exact ⟨T, ht, ⟨u, du, ha⟩, v, rv, hb⟩
  choose T ht left right using pick
  obtain ⟨u, du, hu⟩ := common_bound
    (fun n (p : I × J) => (X n p.1 * (1-T p.1 p.2 n)).trace.re) d (fun p => left p.1 p.2)
  obtain ⟨v, rv, hv⟩ := common_bound
    (fun n (p : I × J) => (Y n p.2 * T p.1 p.2 n).trace.re) r (fun p => right p.1 p.2)
  refine ⟨u, du, v, rv, fun n i j => T i j n, fun n i j => ht i j n, ?_⟩
  filter_upwards [hu, hv] with n ha hb
  rw [Fintype.sum_prod_type] at ha hb
  simp only [Finset.sum_add_distrib]
  linarith

end QuantumSpectral
