import QuantumCommon.AdaptiveClip

/-! Simultaneous clipping and normalization over a finite outcome set. -/
namespace QuantumCommon

theorem adaptive_clip_sum {I : Type} [Fintype I] {h l m : ℝ} (a b r : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (he : ∀ i, a i * b i = (r i)^2)
    (hr : ∀ i, 0 ≤ r i) (hs : ∑ i, r i = h) (hl : 0 < l) (hm : 0 < m)
    (hw : h^2 ≤ l * m) :
    ∃ s t : I → ℝ, (∀ i, 0 ≤ s i) ∧ (∀ i, 0 ≤ t i) ∧
      (∑ i, s i) ≤ l ∧ (∑ i, t i) ≤ m ∧ (∑ i, Real.sqrt (s i * t i)) = h ∧
      (∀ i, s i ≤ a i + h * r i / m) ∧ (∀ i, t i ≤ b i + h * r i / l) := by
  have hh : 0 ≤ h := hs ▸ Finset.sum_nonneg (s := Finset.univ) (fun i _ => hr i)
  rcases hh.eq_or_lt with hz|hh'
  · subst hz
    refine ⟨fun _ => 0, fun _ => 0, fun _ => le_rfl, fun _ => le_rfl,
      by simpa using hl.le, by simpa using hm.le, by simp, ?_, ?_⟩
    · intro i
      simpa using ha i
    · intro i
      simpa using hb i
  choose s t ht using fun i => adaptive_clip (ha i) (hb i) (he i) hh' (hr i) hl hm hw
  refine ⟨s, t, ?_, ?_, ?_, ?_, ?_, fun i => (ht i).2.2.2.2.2.1, fun i => (ht i).2.2.2.2.2.2⟩
  · intro i
    exact (div_nonneg (mul_nonneg hh (hr i)) hm.le).trans (ht i).1
  · intro i
    exact (div_nonneg (mul_nonneg hh (hr i)) hl.le).trans (ht i).2.2.1
  · refine (Finset.sum_le_sum fun i _ => (ht i).2.1).trans_eq ?_
    rw [← Finset.sum_div, ← Finset.mul_sum, hs, mul_div_cancel_right₀ _ hh'.ne']
  · refine (Finset.sum_le_sum fun i _ => (ht i).2.2.2.1).trans_eq ?_
    rw [← Finset.sum_div, ← Finset.mul_sum, hs, mul_div_cancel_right₀ _ hh'.ne']
  · refine Eq.trans (Finset.sum_congr rfl ?_) hs
    intro i _
    rw [(ht i).2.2.2.2.1, Real.sqrt_sq (hr i)]

end QuantumCommon
