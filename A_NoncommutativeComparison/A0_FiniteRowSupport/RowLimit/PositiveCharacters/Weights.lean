import PositiveCharacters.Base

namespace PositiveCharacters

variable {T : Type*} [Fintype T] {w : T → ℝ}

theorem pivot (u : ∀ i j, 0 < w i → 0 < w j → i = j) (i : T) (q : ℝ)
    (hq : 0 < q) (hs : w i = (∑ j, w j) + q) (hi : 0 < w i) :
    ∃ v : T → ℝ, (∀ j, 0 ≤ v j) ∧ (∑ j, v j) = 1 ∧ v i = 0 ∧
      ∀ z : T → ℝ, ∑ j, w j * z j =
        (∑ j, w j) * z i + q * (z i - ∑ j, v j * z j) := by
  classical
  let v := fun j => if j = i then (0 : ℝ) else -w j / q
  have eq (j : T) : q * v j = (if j = i then w i else 0) - w j := by
    by_cases e : j = i
    · simp [e,v]
    simp [v,e,mul_div_cancel₀ _ hq.ne']
  refine ⟨v,fun j => ?_,?_,by simp [v],fun z => ?_⟩
  · by_cases e : j = i
    · simp [v,e]
    have hj : w j ≤ 0 := le_of_not_gt fun hj => e (u j i hj hi)
    simpa only [v,e,ite_false] using div_nonneg (neg_nonneg.mpr hj) hq.le
  · apply mul_left_cancel₀ hq.ne'
    rw [Finset.mul_sum]
    simp only [eq,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,mul_one]
    linarith
  have weighted : q * (∑ j, v j * z j) = w i * z i - ∑ j, w j * z j := by
    rw [Finset.mul_sum]
    simp only [← mul_assoc,eq,sub_mul,ite_mul,zero_mul,Finset.sum_sub_distrib]
    simp
  rw [mul_sub,weighted,hs]
  ring

theorem pivot_choice (u : ∀ i j, 0 < w i → 0 < w j → i = j)
    (hs : 0 ≤ ∑ j, w j) (hn : w ≠ 0)
    (ha : ¬ ∃ i, w i = (∑ j, w j) ∧ ∀ j, j ≠ i → w j = 0) :
    ∃ (i : T) (q : ℝ) (v : T → ℝ), 0 < q ∧ (∀ j, 0 ≤ v j) ∧
      (∑ j, v j) = 1 ∧ v i = 0 ∧ ∀ z : T → ℝ, ∑ j, w j * z j =
        (∑ j, w j) * z i + q * (z i - ∑ j, v j * z j) := by
  classical
  have hp : ∃ i, 0 < w i := by
    by_contra! h
    have np : ∀ i ∈ Finset.univ, w i ≤ 0 := fun i _ => h i
    have e := (Finset.sum_nonpos np).antisymm hs
    exact hn (funext fun i => (Finset.sum_eq_zero_iff_of_nonpos np).mp e i (Finset.mem_univ i))
  obtain ⟨i,hi⟩ := hp
  have hrest : (∑ j ∈ Finset.univ.erase i, w j) < 0 := by
    have np : ∀ j ∈ Finset.univ.erase i, w j ≤ 0 :=
      fun j hj => le_of_not_gt fun h => (Finset.mem_erase.mp hj).1 (u j i h hi)
    refine lt_of_le_of_ne (Finset.sum_nonpos np) fun e => ha ⟨i,?_,?_⟩
    · rw [← Finset.add_sum_erase _ w (Finset.mem_univ i),e,add_zero]
    exact fun j hj => (Finset.sum_eq_zero_iff_of_nonpos np).mp e j
      (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩)
  let q := -(∑ j ∈ Finset.univ.erase i, w j)
  have hq : 0 < q := neg_pos.mpr hrest
  have he : w i = (∑ j, w j) + q := by
    rw [← Finset.add_sum_erase _ w (Finset.mem_univ i)]
    exact (add_neg_cancel_right _ _).symm
  obtain ⟨v,hv⟩ := pivot u i q hq he hi
  exact ⟨i,q,v,hq,hv⟩

theorem pivot_one (u : ∀ i j, 0 < w i → 0 < w j → i = j)
    (hw : (∑ j, w j) = 1) (hn : ¬ ∃ i, w i = 1 ∧ ∀ j, j ≠ i → w j = 0) :
    ∃ (i : T) (q : ℝ) (v : T → ℝ), 0 < q ∧ (∀ j, 0 ≤ v j) ∧
      (∑ j, v j) = 1 ∧ v i = 0 ∧ ∀ z : T → ℝ, ∑ j, w j * z j =
        z i + q * (z i - ∑ j, v j * z j) := by
  have h : w ≠ 0 := by
    intro e
    simp [e] at hw
  simpa only [hw,one_mul] using pivot_choice u (by rw [hw]; exact zero_le_one) h (by rwa [hw])

theorem pivot_zero (u : ∀ i j, 0 < w i → 0 < w j → i = j)
    (hw : (∑ j, w j) = 0) (hn : w ≠ 0) :
    ∃ (i : T) (q : ℝ) (v : T → ℝ), 0 < q ∧ (∀ j, 0 ≤ v j) ∧
      (∑ j, v j) = 1 ∧ v i = 0 ∧ ∀ z : T → ℝ, ∑ j, w j * z j =
        q * (z i - ∑ j, v j * z j) := by
  have h : ¬ ∃ i, w i = (∑ j, w j) ∧ ∀ j, j ≠ i → w j = 0 := by
    rintro ⟨i,hi,hj⟩
    apply hn
    funext j
    by_cases e : j = i
    · exact e.symm ▸ hi.trans hw
    exact hj j e
  simpa only [hw,zero_mul,zero_add] using pivot_choice u hw.ge hn h

end PositiveCharacters
