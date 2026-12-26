import QuantumCommon.WinNet

/-! An explicit finite rational grid omitting zero and both endpoints. -/
noncomputable section
namespace QuantumCommon
open Finset
set_option maxHeartbeats 750000

def winNetNat (D : ℕ) : Finset ℚ :=
  ((Ico 1 D).image (fun j : ℕ => (j:ℚ) / D)) ∪
  ((Ico 1 D).image (fun j : ℕ => -((j:ℚ) / D)))

theorem winNetNat_good {D : ℕ} (hd : 2 ≤ D) : ∀ q ∈ winNetNat D, WinLabel q := by
  have hD : 0 < (D:ℝ) := by exact_mod_cast (by omega : 0 < D)
  have h (j : ℕ) (hj : j ∈ Ico 1 D) : 0 < (j:ℝ)/D ∧ (j:ℝ)/D < 1 := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp hj
    exact ⟨div_pos (by exact_mod_cast (by omega : 0 < j)) hD,
      (div_lt_one hD).mpr (by exact_mod_cast hu)⟩
  intro q hq
  rcases mem_union.mp hq with hq | hq
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
    obtain ⟨hl,hu⟩ := h j hj
    unfold WinLabel
    push_cast
    exact ⟨by linarith,hu,hl.ne'⟩
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
    obtain ⟨hl,hu⟩ := h j hj
    unfold WinLabel
    push_cast
    exact ⟨by linarith,by linarith,by linarith⟩

private theorem winNetNat_index {D : ℕ} (hd : 2 ≤ D) {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) :
    ∃ j ∈ Ico 1 D, |s - (j:ℝ)/D| ≤ (D:ℝ)⁻¹ := by
  have hD : 0 < (D:ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hh : ∃ j ∈ Ico 1 D, |s * D - (j:ℝ)| ≤ 1 := by
    rcases hu.eq_or_lt with he | he
    · refine ⟨D-1, mem_Ico.mpr (by omega), ?_⟩
      rw [he, one_mul, Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one, sub_sub_cancel, abs_one]
    by_cases h : s * D ≤ 1
    · refine ⟨1, mem_Ico.mpr (by omega), ?_⟩
      rw [Nat.cast_one,abs_le]
      constructor <;> linarith [mul_nonneg hs hD.le]
    let j := ⌊s * D⌋₊
    have h₁ : (j:ℝ) ≤ s * D := Nat.floor_le (mul_nonneg hs hD.le)
    have h₂ : s * D < (j:ℝ) + 1 := Nat.lt_floor_add_one _
    have h₃ : 0 < j := by exact_mod_cast (show 0 < (j:ℝ) by linarith)
    have h₄ : j < D := by
      have ht := h₁.trans_lt (mul_lt_mul_of_pos_right he hD)
      rw [one_mul] at ht
      exact_mod_cast ht
    exact ⟨j, mem_Ico.mpr ⟨h₃,h₄⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  obtain ⟨j,hj,h⟩ := hh
  refine ⟨j,hj,?_⟩
  have e : s - (j:ℝ)/D = (s*D-j)/D := by rw [sub_div,mul_div_cancel_right₀ _ hD.ne']
  rw [e,abs_div,abs_of_pos hD,← one_div]
  exact div_le_div_of_nonneg_right h hD.le

theorem winNetNat_signed {D : ℕ} (hd : 2 ≤ D) (s : ℝ) (hs : s ∈ Set.Icc (-1:ℝ) 1) :
    ∃ q ∈ winNetNat D, |s - (q:ℝ)| ≤ (D:ℝ)⁻¹ ∧
      (0 ≤ s ∧ 0 ≤ (q:ℝ) ∨ s ≤ 0 ∧ (q:ℝ) ≤ 0) := by
  rcases le_total 0 s with h | h
  · obtain ⟨j,hj,hc⟩ := winNetNat_index hd h hs.2
    refine ⟨(j:ℚ)/D,mem_union.mpr (Or.inl (mem_image.mpr ⟨j,hj,rfl⟩)),?_,Or.inl ⟨h,?_⟩⟩
    · push_cast
      exact hc
    · push_cast
      positivity
  · obtain ⟨j,hj,hc⟩ := winNetNat_index hd (neg_nonneg.mpr h) (by linarith [hs.1])
    refine ⟨-((j:ℚ)/D),mem_union.mpr (Or.inr (mem_image.mpr ⟨j,hj,rfl⟩)),?_,Or.inr ⟨h,?_⟩⟩
    · push_cast
      rw [show s - -((j:ℝ)/D) = -(-s - (j:ℝ)/D) by ring,abs_neg]
      exact hc
    · push_cast
      exact neg_nonpos.mpr (by positivity)

theorem winNetNat_close {D : ℕ} (hd : 2 ≤ D) (s : ℝ) (hs : s ∈ Set.Icc (-1:ℝ) 1) :
    ∃ q ∈ winNetNat D, |s - (q:ℝ)| ≤ (D:ℝ)⁻¹ := by
  obtain ⟨q,hq,hh,_⟩ := winNetNat_signed hd s hs
  exact ⟨q,hq,hh⟩

theorem winNetNat_card (D : ℕ) : (winNetNat D).card ≤ 2*(D-1) := by
  unfold winNetNat
  refine (Finset.card_union_le _ _).trans ?_
  rw [two_mul, ← Nat.card_Ico]
  exact Nat.add_le_add Finset.card_image_le Finset.card_image_le

end QuantumCommon
