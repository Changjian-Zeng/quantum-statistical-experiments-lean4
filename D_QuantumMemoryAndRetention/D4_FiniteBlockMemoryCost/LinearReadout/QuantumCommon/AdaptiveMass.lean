import QuantumCommon.AdaptiveDefs

/-! Bounding the total weight of entries selected by a row witness. -/
namespace QuantumCommon

variable {d : ℕ}

private theorem adaptive_intervals (f : Fin d → ℝ) (C : ℝ)
    (h : ∀ i, ∃ r, i ≤ r ∧ C * ∑ k ∈ Finset.Icc i r, f k ≤ ((Finset.Icc i r).card:ℝ))
    (S : Finset (Fin d)) (hu : ∀ i ∈ S, ∀ j, i ≤ j → j ∈ S) :
    C * ∑ k ∈ S, f k ≤ (S.card:ℝ) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h0|hn
    · simp [h0]
    let i := S.min' hn
    have hi : i ∈ S := S.min'_mem hn
    obtain ⟨r,hr,hc⟩ := h i
    let B := Finset.Icc i r
    have hb : B ⊆ S := fun j hj => hu i hi j (Finset.mem_Icc.mp hj).1
    have hs : S \ B ⊂ S := by
      refine ⟨Finset.sdiff_subset,?_⟩
      intro hh
      exact (Finset.mem_sdiff.mp (hh hi)).2 (Finset.mem_Icc.mpr ⟨le_rfl,hr⟩)
    have ht : ∀ k ∈ S \ B, ∀ l, k ≤ l → l ∈ S \ B := by
      intro k hk l hkl
      obtain ⟨hk,hb'⟩ := Finset.mem_sdiff.mp hk
      refine Finset.mem_sdiff.mpr ⟨hu k hk l hkl,?_⟩
      intro hl
      exact hb' (Finset.mem_Icc.mpr ⟨S.min'_le k hk,hkl.trans (Finset.mem_Icc.mp hl).2⟩)
    have hh := ih (S \ B) hs ht
    rw [Finset.sum_sdiff_eq_sub hb, Finset.card_sdiff_of_subset hb,
      Nat.cast_sub (Finset.card_le_card hb), mul_sub] at hh
    unfold B at hh
    linarith only [hh,hc]

theorem adaptive_mass (m : Fin d → Fin d → ℝ) (C : ℝ) [DecidableRel (rowSparse m C)]
    (hm : ∀ i j, 0 ≤ m i j) (hc : 0 < C) :
    C * (∑ i, ∑ j, if rowSparse m C i j then m i j else 0) ≤ (d:ℝ) := by
  let S := fun i => Finset.univ.filter (rowSparse m C i)
  let f := fun i => ∑ j ∈ S i, m i j
  have h (i : Fin d) : ∃ r, i ≤ r ∧
      C * ∑ k ∈ Finset.Icc i r, f k ≤ ((Finset.Icc i r).card:ℝ) := by
    rcases (S i).eq_empty_or_nonempty with hs|hn
    · exact ⟨i,le_rfl,by simp [f,hs]⟩
    let j := (S i).max' hn
    have hj : rowSparse m C i j := (Finset.mem_filter.mp ((S i).max'_mem hn)).2
    obtain ⟨r,hr,hw⟩ := hj
    refine ⟨r,hr,le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) hw.le⟩
    unfold prefixMass
    refine le_trans (Finset.sum_le_sum (g := fun k => ∑ l ∈ Finset.Iic j, m k l) ?_) ?_
    · intro k hk
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun l _ _ => hm k l)
      intro l hl
      have hp := row_sparse_down m C hm hc i l k l (Finset.mem_Icc.mp hk).1
        le_rfl (Finset.mem_filter.mp hl).2
      exact Finset.mem_Iic.mpr ((S i).le_max' l (Finset.mem_filter.mpr ⟨Finset.mem_univ l,hp⟩))
    · exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk => Finset.mem_Iic.mpr (Finset.mem_Icc.mp hk).2)
        (fun k _ _ => Finset.sum_nonneg fun l _ => hm k l)
  simpa only [S,f,Finset.sum_filter,Finset.card_univ,Fintype.card_fin] using
    adaptive_intervals f C h Finset.univ (fun _ _ j _ => Finset.mem_univ j)

end QuantumCommon
