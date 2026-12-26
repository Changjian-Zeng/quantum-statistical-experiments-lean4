import FrequencyLaw

noncomputable section
namespace SlopeForms
open CongruentForms

variable {L : Type} [Fintype L] [DecidableEq L] {b : L} {w p : L → ℝ}

def singleOrder (b : L) (w p : L → ℝ) : ℝ :=
  (-w b + ∑ i ∈ Finset.univ.erase b, w i * p i)⁻¹

theorem single_order_pos (hb : w b < 0) (hw : ∀ i, i ≠ b → 0 < w i)
    (hp : ∀ i, 0 ≤ p i) : 0 < singleOrder b w p := by
  unfold singleOrder
  apply inv_pos.mpr
  exact add_pos_of_pos_of_nonneg (neg_pos.mpr hb) (Finset.sum_nonneg fun i hi =>
    mul_nonneg (hw i (Finset.ne_of_mem_erase hi)).le (hp i))

theorem single_of_frequency (hb : w b < 0) (hw : ∀ i, i ≠ b → 0 < w i)
    (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1) (strict : ∀ i, i ≠ b → 0 < p i) :
    ∃ c : L → ℝ, NegDegree b w c ∧ degreePart c = p ∧
      (∑ i, c i) = singleOrder b w p := by
  let c := fun i => p i * singleOrder b w p
  have hd := single_order_pos hb hw hp
  have e : (∑ i, c i) = singleOrder b w p := by
    unfold c
    rw [← Finset.sum_mul, total, one_mul]
  refine ⟨c, ⟨hb, hw, fun i hi => mul_pos (strict i hi) hd, mul_nonneg (hp b) hd.le, ?_⟩,
    ?_, e⟩
  · rw [e]
    simp only [c, ← mul_assoc, ← Finset.sum_mul, ← add_mul]
    have a := inv_pos.mp (show 0 < (-w b + ∑ i ∈ Finset.univ.erase b, w i * p i)⁻¹ from hd)
    exact mul_inv_cancel₀ a.ne'
  · funext i
    rw [degreePart, e]
    exact mul_div_cancel_right₀ _ hd.ne'

end SlopeForms
#print axioms SlopeForms.singleOrder
#print axioms SlopeForms.single_order_pos
#print axioms SlopeForms.single_of_frequency
