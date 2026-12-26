import QuantumCommon.ReadoutBalance
import QuantumCommon.ReadoutGram

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

open Real
open scoped Classical

variable {I : Type} [Fintype I] {x y : I → ℝ} {K c : ℝ}

/-- A single pair of amplitudes works for all nonnegative scalar weights. -/
theorem readout_prior (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hn : ∑ i, x i = 1) (hm : ∑ i, y i = 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1/2) (hk : 1/2 ≤ K)
    (h : c ≤ K * ∑ i, Real.sqrt (x i * y i)) :
    ∃ v w : I ⊕ Fin 2 → ℂ, (∑ t, ‖v t‖^2) = 1 ∧ (∑ t, ‖w t‖^2) = 1 ∧
      (∑ t, star (v t) * w t) = (c:ℂ) ∧
      ∀ p q : ℝ, 0 ≤ p → 0 ≤ q →
        (∑ t, min (p*‖v t‖^2) (q*‖w t‖^2)) ≤ 2*K^2 * ∑ i, min (p*x i) (q*y i) := by
  obtain ⟨a,b,ha,hb,ha',hb',hg,hx',hy'⟩ := readout_balance hx hy hn hm hc hc' hk h
  obtain ⟨v,w,hv,hw,hvw,he,hz⟩ := readout_gram ha hb ha' hb'
  rw [hg] at hvw
  refine ⟨v,w,hv,hw,hvw,?_⟩
  intro p q hp hq
  rw [Fintype.sum_sum_type,Finset.mul_sum]
  have h0 : ∑ j : Fin 2, min (p * ‖v (.inr j)‖^2) (q * ‖w (.inr j)‖^2) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rcases hz j with hv' | hw'
    · simp [hv',min_eq_left (show 0 ≤ q*‖w (.inr j)‖^2 by positivity)]
    · simp [hw',min_eq_right (show 0 ≤ p*‖v (.inr j)‖^2 by positivity)]
  rw [h0,add_zero]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [(he i).1,(he i).2,mul_min_of_nonneg _ _ (show 0 ≤ 2*K^2 by positivity)]
  apply min_le_min
  · exact (mul_le_mul_of_nonneg_left (hx' i) hp).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_left (hy' i) hq).trans_eq (by ring)

end QuantumCommon
