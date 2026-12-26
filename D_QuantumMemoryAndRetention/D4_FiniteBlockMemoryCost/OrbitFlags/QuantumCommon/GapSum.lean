import QuantumCommon.CarryTrace

/-! Uniform exponential sums over separated sites on the real line. -/
namespace QuantumCommon

private theorem gap_one_side {α : Type} [DecidableEq α] (S : Finset α) (d : α → ℝ) (H : ℝ)
    (h : ∀ r ∈ S, H ≤ d r)
    (hs : ∀ r ∈ S, ∀ t ∈ S, r ≠ t → d r + 1 ≤ d t ∨ d t + 1 ≤ d r) :
    ∑ r ∈ S, Real.exp (-d r) ≤ 2 * Real.exp (-H) := by
  induction S using Finset.strongInductionOn generalizing H with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨a, ha, hm⟩ := Finset.exists_min_image S d hn
      have ht : ∀ r ∈ S.erase a, H + 1 ≤ d r := by
        intro r hr
        obtain ⟨hne, hr⟩ := Finset.mem_erase.mp hr
        rcases hs a ha r hr hne.symm with hh | hh
        · linarith [h a ha]
        · linarith [hm r hr]
      have hi := ih (S.erase a) (Finset.erase_ssubset ha) (H + 1) ht
        (fun r hr t ht => hs r (Finset.mem_of_mem_erase hr) t (Finset.mem_of_mem_erase ht))
      have hstep : 2 * Real.exp (-(H + 1)) ≤ Real.exp (-H) := by
        calc
          _ ≤ Real.exp 1 * Real.exp (-(H + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le
          _ = _ := by rw [← Real.exp_add]; congr 1; ring
      rw [← Finset.add_sum_erase _ _ ha]
      linarith [Real.exp_le_exp.mpr (neg_le_neg (h a ha))]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty]
      positivity

private theorem gap_integer_sep {r t : ℤ} (hne : r ≠ t) :
    (r : ℝ) + 1 ≤ (t : ℝ) ∨ (t : ℝ) + 1 ≤ (r : ℝ) := by
  rcases lt_or_gt_of_ne hne with h | h
  · left
    exact_mod_cast (show r + 1 ≤ t by omega)
  · right
    exact_mod_cast (show t + 1 ≤ r by omega)

/-- A finite set of integer sites has exponential tails independent of its
size. Equality at the boundary of the excluded interval is permitted. -/
theorem gap_sum_le (S : Finset ℤ) (x H : ℝ) (h : ∀ r ∈ S, H ≤ |x - (r : ℝ)|) :
    ∑ r ∈ S, Real.exp (-|x - (r : ℝ)|) ≤ 4 * Real.exp (-H) := by
  let d := fun r : ℤ => |x - (r : ℝ)|
  let p := fun r : ℤ => (r : ℝ) ≤ x
  let _ : DecidablePred p := fun r => inferInstanceAs (Decidable ((r : ℝ) ≤ x))
  have hl : ∑ r ∈ S.filter p, Real.exp (-d r) ≤ 2 * Real.exp (-H) := by
    apply gap_one_side _ _ _ (fun r hr => h r (Finset.mem_filter.mp hr).1)
    intro r hr t ht hne
    have hr' : (r : ℝ) ≤ x := (Finset.mem_filter.mp hr).2
    have ht' : (t : ℝ) ≤ x := (Finset.mem_filter.mp ht).2
    rw [abs_of_nonneg (sub_nonneg.mpr hr'), abs_of_nonneg (sub_nonneg.mpr ht')]
    rcases gap_integer_sep hne with hrt | htr
    · right; linarith
    · left; linarith
  have hr : ∑ r ∈ S.filter (fun r => ¬ p r), Real.exp (-d r) ≤ 2 * Real.exp (-H) := by
    apply gap_one_side _ _ _ (fun r hr => h r (Finset.mem_filter.mp hr).1)
    intro r hr t ht hne
    have hr' : x ≤ (r : ℝ) := le_of_not_ge (Finset.mem_filter.mp hr).2
    have ht' : x ≤ (t : ℝ) := le_of_not_ge (Finset.mem_filter.mp ht).2
    rw [abs_of_nonpos (sub_nonpos.mpr hr'), abs_of_nonpos (sub_nonpos.mpr ht')]
    rcases gap_integer_sep hne with hrt | htr
    · left; linarith
    · right; linarith
  have ht := add_le_add hl hr
  rw [Finset.sum_filter_add_sum_filter_not] at ht
  exact ht.trans_eq (by ring)

/-- Scaling the sites by the reciprocal of a positive parameter scales the
exclusion distance by the same parameter in the exponent. -/
theorem gap_sum_scaled (S : Finset ℤ) (z ε H : ℝ) (hε : 0 < ε)
    (h : ∀ r ∈ S, H ≤ |z - (r : ℝ) / ε|) :
    ∑ r ∈ S, Real.exp (-(ε * |z - (r : ℝ) / ε|)) ≤ 4 * Real.exp (-(ε * H)) := by
  have he (r : ℤ) : ε * |z - (r : ℝ) / ε| = |ε * z - (r : ℝ)| := by
    calc
      _ = |ε * (z - (r : ℝ) / ε)| := by rw [abs_mul, abs_of_pos hε]
      _ = _ := by rw [mul_sub, mul_div_cancel₀ _ hε.ne']
  simp_rw [he]
  apply gap_sum_le
  intro r hr
  rw [← he]
  exact mul_le_mul_of_nonneg_left (h r hr) hε.le

end QuantumCommon
