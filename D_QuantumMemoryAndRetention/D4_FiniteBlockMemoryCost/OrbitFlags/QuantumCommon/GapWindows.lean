import QuantumCommon.GapKernel

/-! A finite grid estimate for the mass outside a bounded list of windows. -/
namespace QuantumCommon
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {N k : ℕ}
  {p : J → I → ℝ} {x : I → ℝ} {H : ℝ}

/-- Removing the central site saves one unit in the row estimate. -/
theorem gap_window_row (a : ℕ) (ha : a ∈ Finset.range N) :
    ∑ b ∈ Finset.range N, Real.exp (-|(a : ℝ) - (b : ℝ)|) ≤ 3 := by
  let S := (Finset.range N).erase a
  have hd (r : ℤ) (hr : r ∈ S.image (fun b : ℕ => (b : ℤ))) : 1 ≤ |(a : ℝ) - (r : ℝ)| := by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hr
    have hn : b ≠ a := (Finset.mem_erase.mp hb).1
    rw [Int.cast_natCast]
    rcases lt_or_gt_of_ne hn with h | h
    · have h' : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast (show b + 1 ≤ a by omega)
      exact le_trans (by linarith) (le_abs_self _)
    · have h' : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (show a + 1 ≤ b by omega)
      exact le_trans (by linarith) (neg_le_abs _)
  have ht := gap_sum_le _ _ _ hd
  have hi : Set.InjOn (fun b : ℕ => (b : ℤ)) (S : Set ℕ) := by
    intro b _ c _ h
    change (b : ℤ) = (c : ℤ) at h
    exact_mod_cast h
  rw [Finset.sum_image hi] at ht
  simp only [Int.cast_natCast, S] at ht
  have hm : 2 * Real.exp (-1) ≤ 1 := by
    calc
      _ ≤ Real.exp 1 * Real.exp (-1) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [← Finset.add_sum_erase _ _ ha, sub_self, abs_zero, neg_zero, Real.exp_zero]
  linarith

private theorem gap_window_cover (T : Finset ℝ) (x w : I → ℝ) (H : ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    ∑ i, w i ≤ (∑ i ∈ missed H x (fun _ => T), w i) +
      ∑ y ∈ T, ∑ i ∈ Finset.univ.filter (fun i => |x i - y| < H), w i := by
  unfold missed
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hn (y : ℝ) (_ : y ∈ T) : 0 ≤ if |x i - y| < H then w i else 0 := by
    split
    · exact hw i
    · exact le_rfl
  by_cases h : ∀ y ∈ T, H ≤ |x i - y|
  · rw [ite_eq_left h]
    exact le_add_of_nonneg_right (Finset.sum_nonneg hn)
  · rw [ite_eq_right h, zero_add]
    push Not at h
    obtain ⟨y, hy, hlt⟩ := h
    have hs := Finset.single_le_sum hn hy
    rwa [ite_eq_left hlt] at hs

private theorem gap_window_grid (M : ℕ → ℕ → J → ℝ)
    (hd : ∀ a ∈ Finset.range N, ∀ b ∈ Finset.range N,
      ∑ j, M a b j ≤ Real.exp (-|(a : ℝ) - (b : ℝ)|)) :
    ∑ j, ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, M a b j ≤ 3 * (N : ℝ) := by
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _a ∈ Finset.range N, (3 : ℝ) := by
      apply Finset.sum_le_sum
      intro a ha
      rw [Finset.sum_comm]
      exact (Finset.sum_le_sum (hd a ha)).trans (gap_window_row a ha)
    _ = _ := by simp [mul_comm]

/-- The union estimate does not require disjoint windows. A boundary point
belongs to the missed set unless another open window contains it. -/
theorem gap_windows_bound (C : J → Finset ℝ) (hc : ∀ j, (C j).card ≤ k)
    (hp : ∀ j i, 0 ≤ p j i) (hs : ∑ j, ∑ i, p j i = 1)
    (hn : 0 < N) (hk : 24 * k ≤ N) (M : ℕ → ℕ → J → ℝ)
    (hm : ∀ a b j, 0 ≤ M a b j)
    (hd : ∀ a ∈ Finset.range N, ∀ b ∈ Finset.range N,
      ∑ j, M a b j ≤ Real.exp (-|(a : ℝ) - (b : ℝ)|))
    (hw : ∀ j y, ((N : ℝ)^2 / 4) *
      (∑ i ∈ Finset.univ.filter (fun i => |x i - y| < H), p j i) ≤
      ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, M a b j) :
    1 / 2 ≤ ∑ j, ∑ i ∈ missed H x (fun _ => C j), p j i := by
  let T := fun j => ∑ y ∈ C j,
    ∑ i ∈ Finset.univ.filter (fun i => |x i - y| < H), p j i
  let G := fun j => ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, M a b j
  have he : 1 ≤ (∑ j, ∑ i ∈ missed H x (fun _ => C j), p j i) + ∑ j, T j := by
    rw [← hs, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => gap_window_cover (C j) x (p j) H (hp j)
  have hb (j) : (N : ℝ)^2 / 4 * T j ≤ (k : ℝ) * G j := by
    unfold T
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _y ∈ C j, G j := Finset.sum_le_sum fun y _ => hw j y
      _ = ((C j).card : ℝ) * G j := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc j)
        (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hm a b j)
  have hN : (0 : ℝ) < N := by exact_mod_cast hn
  have hK : 24 * (k : ℝ) ≤ N := by exact_mod_cast hk
  have ht : (N : ℝ)^2 / 4 * (∑ j, T j) ≤ (N : ℝ)^2 / 4 * (1 / 2) := by
    calc
      _ ≤ (k : ℝ) * ∑ j, G j := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => hb j
      _ ≤ (k : ℝ) * (3 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (gap_window_grid M hd) (Nat.cast_nonneg _)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hK hN.le]
  have hsmall := le_of_mul_le_mul_left ht (by positivity)
  linarith

/-- A family of at most k centers per outcome misses at least half the
joint probability whenever the tested frequencies decay on this grid. -/
theorem gap_windows {u : ℝ}
    (C : J → Finset ℝ) (hc : ∀ j, (C j).card ≤ k)
    (hp : ∀ j i, 0 ≤ p j i) (hs : ∑ j, ∑ i, p j i = 1)
    (hH : 0 ≤ H) (hu : 0 ≤ u) (hw : (N : ℝ) * u * H ≤ 1)
    (hn : 0 < N) (hk : 24 * k ≤ N)
    (hd : ∀ a ∈ Finset.range N, ∀ b ∈ Finset.range N,
      ∑ j, ‖probeChar p x (((a : ℝ) - (b : ℝ)) * u) j‖ ≤
        Real.exp (-|(a : ℝ) - (b : ℝ)|)) :
    1 / 2 ≤ ∑ j, ∑ i ∈ missed H x (fun _ => C j), p j i :=
  gap_windows_bound C hc hp hs hn hk
    (fun a b j => ‖probeChar p x (((a : ℝ) - (b : ℝ)) * u) j‖)
    (fun _ _ _ => norm_nonneg _) hd (gap_kernel (x := x) hp hH hu hw)

end QuantumCommon
