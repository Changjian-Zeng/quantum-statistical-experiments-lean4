import QuantumCommon.AdaptiveOrderedPath
import QuantumCommon.AdaptivePaymentRow

/-! A single allocation and two factor tables serve all nonnegative thresholds. -/
namespace QuantumCommon

theorem adaptive_tables {I : Type} [Fintype I] (a b : I → ℝ) (c : I → ℂ) (p q : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hz : p*q ≠ 0 → ∀ i, a i*b i = 0 → c i = 0) :
    ∃ A B r : I → ℝ, (∀ l, 0 ≤ A l) ∧ (∀ l, 0 ≤ B l) ∧
      (∀ l, A l * B l = r l ^ 2) ∧ (∀ l, 0 ≤ r l) ∧
      (∑ l, r l) = ‖∑ l, c l‖ ∧
      (p*q ≠ 0 → ∀ l, r l ≤ 2 * ‖c l‖ ∧ (a l*b l = 0 → A l = 0 ∧ B l = 0) ∧
        ∀ u : ℝ, 0 ≤ u → (if u*b l < a l then u*q*B l else p*A l) * Real.sqrt (a l*b l) =
          r l * Real.sqrt (p*q) * min (a l) (u*b l)) ∧
      (p*q ≠ 0 → ∀ u : ℝ, 0 ≤ u →
        (p < u*q → ‖∑ i, c i‖ * (∑ i, if u*b i < a i then r i else 0) ≤
          2 * ‖∑ i, if u*b i < a i then c i else 0‖^2) ∧
        (u*q < p → ‖∑ i, c i‖ * (∑ i, if u*b i < a i then 0 else r i) ≤
          2 * ‖∑ i, if u*b i < a i then 0 else c i‖^2)) := by
  by_cases h : p*q = 0
  · obtain ⟨r,hr,_,hs,_⟩ := adaptive_ordered_path a b c 1 1 ha hb zero_lt_one zero_lt_one
    exact ⟨r,r,r,hr,hr,fun i => (sq (r i)).symm,hr,hs,
      fun hz' => (hz' h).elim, fun hz' => (hz' h).elim⟩
  have hp' := hp.lt_of_ne (fun e => h (by rw [← e, zero_mul]))
  have hq' := hq.lt_of_ne (fun e => h (by rw [← e, mul_zero]))
  obtain ⟨r,hr,hd,hs,ht⟩ := adaptive_ordered_path a b c p q ha hb hp' hq'
  obtain ⟨A,B,hA,hB,hAB,hU⟩ := adaptive_payment_row a b c p q r ha hb hp' hq' (hz h) hr hd
  exact ⟨A,B,r,hA,hB,hAB,hr,hs,fun _ => hU,fun _ => ht⟩

end QuantumCommon
