import PowerReading

noncomputable section
namespace SingleSign
open Filter Topology Real
set_option maxHeartbeats 1500000

variable {D E : Type} [Fintype D] [Nonempty D] [Fintype E] [Nonempty E]
    {x : D → ℝ} {y : E → ℝ}

def peak (x : D → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty x

theorem peak_attained (x : D → ℝ) : ∃ i, peak x = x i := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  exact ⟨i,hi⟩

theorem le_peak (x : D → ℝ) (i : D) : x i ≤ peak x :=
  Finset.le_sup' x (Finset.mem_univ i)

theorem peak_le {a : ℝ} (h : ∀ i, x i ≤ a) : peak x ≤ a :=
  Finset.sup'_le _ _ (fun i _ => h i)

theorem peak_pos (hx : ∀ i, 0 < x i) : 0 < peak x := by
  obtain ⟨i,hi⟩ := peak_attained x
  exact (hx i).trans_eq hi.symm

theorem peak_bounds (hx : ∀ i, 0 < x i) :
    peak x ≤ ∑ i, x i ∧ (∑ i, x i) ≤ (Fintype.card D : ℝ) * peak x := by
  constructor
  · apply peak_le
    exact fun i => Finset.single_le_sum (fun j _ => (hx j).le) (Finset.mem_univ i)
  · have b := Finset.sum_le_sum (s := Finset.univ) (fun i _ => le_peak x i)
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using b

theorem peak_prod (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) :
    peak (fun p : D × E => x p.1 * y p.2) = peak x * peak y := by
  apply le_antisymm
  · apply peak_le
    intro p
    exact mul_le_mul (le_peak x p.1) (le_peak y p.2) (hy p.2).le (peak_pos hx).le
  · obtain ⟨i,hi⟩ := peak_attained x
    obtain ⟨j,hj⟩ := peak_attained y
    rw [hi,hj]
    exact le_peak (fun p : D × E => x p.1 * y p.2) (i,j)

theorem peak_sum (x : D → ℝ) (y : E → ℝ) :
    peak (Sum.elim x y) = max (peak x) (peak y) := by
  apply le_antisymm
  · apply peak_le
    rintro (i|j)
    · exact (le_peak x i).trans (le_max_left _ _)
    · exact (le_peak y j).trans (le_max_right _ _)
  · exact max_le (peak_le fun i => le_peak (Sum.elim x y) (.inl i))
      (peak_le fun j => le_peak (Sum.elim x y) (.inr j))

theorem peak_pow (hx : ∀ i, 0 < x i) (n : ℕ) :
    peak (fun i => x i ^ n) = peak x ^ n := by
  apply le_antisymm
  · exact peak_le fun i => pow_le_pow_left₀ (hx i).le (le_peak x i) n
  · obtain ⟨i,e⟩ := peak_attained x
    rw [e]
    exact le_peak (fun j => x j ^ n) i

theorem peak_tensor (hx : ∀ i, 0 < x i) (n : ℕ) :
    peak (fun u : Fin n → D => ∏ j, x (u j)) = peak x ^ n := by
  apply le_antisymm
  · apply peak_le
    intro u
    have h := Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => (hx (u i)).le)
      (fun i _ => le_peak x (u i))
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  · obtain ⟨i,e⟩ := peak_attained x
    rw [e]
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      le_peak (fun u : Fin n → D => ∏ j, x (u j)) (fun _ => i)

theorem peak_root_bounds (hx : ∀ i, 0 < x i) {n : ℕ} (hn : 0 < n) :
    peak x ≤ (∑ i, x i ^ n) ^ (1/(n:ℝ)) ∧
      (∑ i, x i ^ n) ^ (1/(n:ℝ)) ≤ (Fintype.card D : ℝ) ^ (1/(n:ℝ)) * peak x := by
  have a := peak_bounds (fun i => pow_pos (hx i) n)
  rw [peak_pow hx] at a
  have p := pow_nonneg (peak_pos hx).le n
  have q : 0 ≤ (n:ℝ)⁻¹ := by positivity
  have l := rpow_le_rpow p a.1 q
  have u := rpow_le_rpow (p.trans a.1) a.2 q
  rw [mul_rpow (Nat.cast_nonneg _) p] at u
  rw [pow_rpow_inv_natCast (peak_pos hx).le hn.ne'] at l u
  rw [one_div]
  exact ⟨l,u⟩

theorem peak_limit (hx : ∀ i, 0 < x i) :
    Tendsto (fun n : ℕ => (∑ i, x i ^ n) ^ (1/(n:ℝ))) atTop (𝓝 (peak x)) := by
  have p : 0 < (Fintype.card D : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have lim := ((tendsto_const_nhds (x := (Fintype.card D : ℝ))).rpow
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)) (Or.inl p.ne')).mul_const (peak x)
  rw [rpow_zero,one_mul] at lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · exact (eventually_gt_atTop 0).mono fun n hn => (peak_root_bounds hx hn).1
  · exact (eventually_gt_atTop 0).mono fun n hn => (peak_root_bounds hx hn).2

end SingleSign

#print axioms SingleSign.peak
#print axioms SingleSign.peak_attained
#print axioms SingleSign.le_peak
#print axioms SingleSign.peak_le
#print axioms SingleSign.peak_pos
#print axioms SingleSign.peak_bounds
#print axioms SingleSign.peak_prod
#print axioms SingleSign.peak_sum
#print axioms SingleSign.peak_pow
#print axioms SingleSign.peak_tensor
#print axioms SingleSign.peak_root_bounds
#print axioms SingleSign.peak_limit
