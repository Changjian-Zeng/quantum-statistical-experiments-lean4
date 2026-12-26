import QuantumCommon.EdgeMedianCut

/-! A common observation incurs at least the larger load of some
two-way partition, even if individual peaks lie at unrelated locations. -/
namespace QuantumCommon
open Finset

theorem peak_partition {ι : Type} [Fintype ι] [DecidableEq ι] (a t : ι → ℝ)
    (f : ι → ℝ → ℝ) (ha : ∀ i, 0 ≤ a i) (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ i, f i (t i) = a i)
    (hl : ∀ i s, s ∈ Set.Icc (0:ℝ) 1 → t i ≤ s → (1-s)*a i ≤ f i s)
    (hr : ∀ i s, s ∈ Set.Icc (0:ℝ) 1 → s ≤ t i → s*a i ≤ f i s) :
    ∃ S : Finset ι, ∃ s ∈ Set.Icc (0:ℝ) 1,
      max (∑ i ∈ S, a i) (∑ i ∈ Sᶜ, a i) ≤ ∑ i, f i s := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    exact ⟨∅,0,⟨le_rfl,zero_le_one⟩,by simp⟩
  | inr h =>
    obtain ⟨k,hL,hR⟩ := edge_median a t ha
    let s := t k
    let L := univ.filter (fun i => t i < s)
    let R := univ.filter (fun i => s < t i)
    have hs : s ∈ Set.Icc (0:ℝ) 1 := ht k
    have hw : (∑ i, a i) ≤ (∑ i, f i s) + s * (∑ i ∈ L, a i) +
        (1-s) * (∑ i ∈ R, a i) := by
      unfold L R
      rw [sum_filter, sum_filter, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      rcases lt_trichotomy (t i) s with hi | hi | hi
      · rw [ite_eq_left hi,ite_eq_right hi.not_gt]
        linarith only [hl i s hs hi.le]
      · rw [hi]
        simp [show f i s = a i by rw [← hi]; exact he i]
      · rw [ite_eq_right hi.not_gt,ite_eq_left hi]
        linarith only [hr i s hs hi.le]
    change 2 * (∑ i ∈ L, a i) ≤ ∑ i, a i at hL
    change 2 * (∑ i ∈ R, a i) ≤ ∑ i, a i at hR
    rcases le_total (∑ i ∈ L, a i) (∑ i ∈ R, a i) with h | h
    · refine ⟨R,s,hs,?_⟩
      have cut := sum_add_sum_compl R a
      have hw' := mul_le_mul_of_nonneg_left h hs.1
      exact max_le (by linarith only [hw,hw',hR]) (by linarith only [hw,hw',cut])
    · refine ⟨L,s,hs,?_⟩
      have cut := sum_add_sum_compl L a
      have hw' := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hs.2)
      exact max_le (by linarith only [hw,hw',hL]) (by linarith only [hw,hw',cut])

end QuantumCommon
