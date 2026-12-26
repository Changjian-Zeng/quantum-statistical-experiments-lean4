import QuantumCommon.AdaptiveClipped
import QuantumCommon.AdaptiveSplit

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable {I : Type} [Fintype I]

private theorem cap_scale {l z m : ℝ} (_hl : 0 < l) (hm : 1/l ≤ m) (hz : 0 ≤ z) :
    z/l ≤ m*z := by
  simpa only [one_div, div_eq_inv_mul, mul_one] using mul_le_mul_of_nonneg_right hm hz

theorem adaptive_pair_cap (a b A B r : I → ℝ) (D X Y : ℂ)
    {p q u s t m : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : 0 ≤ u) (hm : 0 < m)
    (hs : 1/m ≤ s) (ht : 1/m ≤ t) (hr : ∀ i, 0 ≤ r i) (hw : ∑ i, r i = ‖D‖)
    (hy : D-X = Y)
    (hl : p*q ≠ 0 → p < u*q → ‖D‖*(∑ i, if u*b i < a i then r i else 0) ≤ 2*‖X‖^2)
    (hh : p*q ≠ 0 → u*q < p → ‖D‖*(∑ i, if u*b i < a i then 0 else r i) ≤ 2*‖Y‖^2) :
    cappedRisk s t ‖D‖ p q A B r u ≤
      (∑ i, if p*q=0 then 0 else if u*b i < a i then u*q*B i else p*A i) +
      2*m*(u*q*‖X‖^2+p*‖Y‖^2) := by
  by_cases hw' : p*q=0
  · simp only [ite_eq_left hw',Finset.sum_const_zero,zero_add]
    refine le_trans ?_ (show 0 ≤ 2*m*(u*q*‖X‖^2+p*‖Y‖^2) by positivity)
    unfold cappedRisk readoutRisk
    apply Finset.sum_nonpos
    intro i _
    rcases mul_eq_zero.mp hw' with e|e
    · simpa only [e,zero_mul] using min_le_left (p*(A i+‖D‖*r i/t)) (u*(q*(B i+‖D‖*r i/s)))
    · simpa only [e,zero_mul,mul_zero] using min_le_right (p*(A i+‖D‖*r i/t)) (u*(q*(B i+‖D‖*r i/s)))
  let f i := if u*b i < a i then r i else 0
  let g i := if u*b i < a i then 0 else r i
  have hfg : (∑ i, f i) + (∑ i, g i) = ‖D‖ := by
    rw [← Finset.sum_add_distrib, ← hw]
    exact Finset.sum_congr rfl fun i _ => by unfold f g; split <;> simp
  have h0 := adaptive_split_complex D X hp (mul_nonneg hu hq) hfg (hl hw')
    (by rw [hy]; exact hh hw')
  rw [hy] at h0
  have h₁ : 0 < s := lt_of_lt_of_le (by positivity) hs
  have h₂ : 0 < t := lt_of_lt_of_le (by positivity) ht
  have us := (div_le_iff₀ h₁).mpr (by rw [mul_comm]; exact (div_le_iff₀ hm).mp hs : 1 ≤ m*s)
  have ut := (div_le_iff₀ h₂).mpr (by rw [mul_comm]; exact (div_le_iff₀ hm).mp ht : 1 ≤ m*t)
  simp only [ite_eq_right hw']
  refine le_trans ?_ (add_le_add le_rfl (show
    (∑ i, m*(u*q*(‖D‖*f i) + p*(‖D‖*g i))) ≤ 2*m*(u*q*‖X‖^2 + p*‖Y‖^2) from ?_))
  · rw [← Finset.sum_add_distrib]
    unfold cappedRisk readoutRisk
    refine Finset.sum_le_sum fun i _ => ?_
    have hr' := hr i
    by_cases h : u*b i < a i
    · apply le_trans (min_le_right _ _)
      simp only [f,g,ite_eq_left h,mul_zero,add_zero]
      linarith only [mul_le_mul_of_nonneg_left (cap_scale h₁ us
        (show 0 ≤ ‖D‖*r i by positivity)) (mul_nonneg hu hq)]
    · apply le_trans (min_le_left _ _)
      simp only [f,g,ite_eq_right h,mul_zero,zero_add]
      linarith only [mul_le_mul_of_nonneg_left (cap_scale h₂ ut
        (show 0 ≤ ‖D‖*r i by positivity)) hp]
  · simp only [← Finset.mul_sum,Finset.sum_add_distrib]
    linarith only [mul_le_mul_of_nonneg_left h0 hm.le]

end QuantumCommon
