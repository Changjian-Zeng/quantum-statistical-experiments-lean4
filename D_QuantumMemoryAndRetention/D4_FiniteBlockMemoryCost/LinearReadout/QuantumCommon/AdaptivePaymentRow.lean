import QuantumCommon.AdaptivePayment

/-! The factors for all outcomes can be chosen before the threshold. -/
namespace QuantumCommon

theorem adaptive_payment_row {I : Type} (a b : I → ℝ) (c : I → ℂ) (p q : ℝ) (r : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hp : 0 < p) (hq : 0 < q)
    (hz : ∀ i, a i * b i = 0 → c i = 0)
    (hr : ∀ i, 0 ≤ r i) (hd : ∀ i, r i ≤ 2 * ‖c i‖) :
    ∃ A B : I → ℝ, (∀ i, 0 ≤ A i) ∧ (∀ i, 0 ≤ B i) ∧ (∀ i, A i * B i = r i ^ 2) ∧
      ∀ i, r i ≤ 2 * ‖c i‖ ∧ (a i*b i = 0 → A i = 0 ∧ B i = 0) ∧
        ∀ u : ℝ, 0 ≤ u → (if u*b i < a i then u*q*B i else p*A i) * Real.sqrt (a i*b i) =
          r i * Real.sqrt (p*q) * min (a i) (u*b i) := by
  have hr0 (i) (h : a i * b i = 0) : r i = 0 := by
    refine le_antisymm ?_ (hr i)
    simpa only [hz i h, norm_zero, mul_zero] using hd i
  choose A B hA hB hAB hZ hU using fun i =>
    adaptive_payment (ha i) (hb i) hp hq (hr i) (hr0 i)
  exact ⟨A, B, hA, hB, hAB, fun i => ⟨hd i, hZ i, hU i⟩⟩

end QuantumCommon
