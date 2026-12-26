import QuantumCommon.AdaptiveDefs

/-! Finite threshold decomposition for a nonnegative family of real values. -/
noncomputable section
namespace QuantumCommon

theorem adaptive_levels (s : Finset ℝ) (hs : ∀ t ∈ s, 0 ≤ t) :
    ∃ w : ℝ → ℝ, (∀ t ∈ s, 0 ≤ w t) ∧
      ∀ x ∈ s, (∑ t ∈ s, if t ≤ x then w t else 0) = x := by
  induction s using Finset.induction_on_max with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert a s ha ih =>
    have hna : a ∉ s := fun h => (lt_irrefl a) (ha a h)
    obtain ⟨w,hw,he⟩ := ih fun t ht => hs t (Finset.mem_insert_of_mem ht)
    have hsum : ∑ t ∈ s, w t ≤ a := by
      rcases s.eq_empty_or_nonempty with h | h
      · rw [h, Finset.sum_empty]
        exact hs a (Finset.mem_insert_self _ _)
      · have hm := he (s.max' h) (s.max'_mem h)
        have hh : (∑ t ∈ s, w t) = s.max' h := by
          refine Eq.trans ?_ hm
          exact Finset.sum_congr rfl fun t ht => (ite_eq_left (s.le_max' t ht)).symm
        exact hh.trans_le (ha _ (s.max'_mem h)).le
    let v := fun t => if t = a then a - ∑ u ∈ s, w u else w t
    have hv (t : ℝ) (ht : t ∈ s) : v t = w t := ite_eq_right (ha t ht).ne
    have hva : v a = a - ∑ u ∈ s, w u := ite_eq_left rfl
    refine ⟨v, ?_, ?_⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · rw [hva]
        exact sub_nonneg.mpr hsum
      · rw [hv t ht]
        exact hw t ht
    intro x hx
    rw [Finset.sum_insert hna]
    rcases Finset.mem_insert.mp hx with rfl | hx
    · have hu : (∑ t ∈ s, if t ≤ x then v t else 0) = ∑ t ∈ s, w t :=
        Finset.sum_congr rfl fun t ht => (ite_eq_left (ha t ht).le).trans (hv t ht)
      rw [ite_eq_left le_rfl, hu, hva, sub_add_cancel]
    · rw [ite_eq_right (not_le.mpr (ha x hx)), zero_add]
      refine Eq.trans ?_ (he x hx)
      exact Finset.sum_congr rfl fun t ht => by rw [hv t ht]

end QuantumCommon
