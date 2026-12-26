import QuantumCommon.Weight

/-! A median of finitely many weighted locations. Masses at a common
peak may be tied. Only the groups strictly on either side are bounded. -/
namespace QuantumCommon
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem edge_median [Nonempty ι] (a t : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∃ i, 2 * (∑ j ∈ univ.filter (fun j => t j < t i), a j) ≤ ∑ j, a j ∧
      2 * (∑ j ∈ univ.filter (fun j => t i < t j), a j) ≤ ∑ j, a j := by
  let T := ∑ j, a j
  let through := fun s => univ.filter (fun j => t j ≤ s)
  let cross := univ.filter (fun i => T ≤ 2 * ∑ j ∈ through (t i), a j)
  have hn : cross.Nonempty := by
    obtain ⟨k,_,hk⟩ := exists_max_image univ t univ_nonempty
    have he : through (t k) = univ := by
      ext j
      exact ⟨fun _ => mem_univ _, fun h => mem_filter.mpr ⟨h,hk j h⟩⟩
    refine ⟨k,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rw [he]
    change T ≤ 2*T
    have ht : 0 ≤ T := sum_nonneg fun j _ => ha j
    linarith
  obtain ⟨i,hi,hm⟩ := exists_min_image cross t hn
  refine ⟨i,?_,?_⟩
  · let L := univ.filter fun j => t j < t i
    have hT : 0 ≤ T := sum_nonneg fun j _ => ha j
    change 2 * (∑ j ∈ L, a j) ≤ T
    by_cases h : L.Nonempty
    · obtain ⟨k,hk,hmax⟩ := exists_max_image L t h
      have hki : t k < t i := (mem_filter.mp hk).2
      have he : through (t k) = L := by
        ext j
        constructor
        · intro hj
          exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (mem_filter.mp hj).2 hki⟩
        · intro hj
          exact mem_filter.mpr ⟨mem_univ _,hmax j hj⟩
      by_contra! hg
      exact hki.not_ge (hm k (mem_filter.mpr ⟨mem_univ _,by rw [he]; exact hg.le⟩))
    · rw [not_nonempty_iff_eq_empty.mp h, sum_empty, mul_zero]
      exact hT
  · have hcut : T ≤ 2 * ∑ j ∈ through (t i), a j := (mem_filter.mp hi).2
    have he : univ.filter (fun j => t i < t j) = (through (t i))ᶜ := by
      ext j
      simp [through]
    rw [he]
    have ht := sum_add_sum_compl (through (t i)) a
    unfold T at hcut
    linarith

end QuantumCommon
