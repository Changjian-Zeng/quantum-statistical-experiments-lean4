import Counter
import Rates30

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
noncomputable section
open Matrix
open scoped Kronecker ComplexOrder ComplexConjugate
namespace QCert
open Filter Set Topology

/-- Explicit 9 by 9 witness; it also returns the catalyst exactly. -/
theorem galke_witness :
    State XR ∧ State XS ∧ State YR ∧ State YS ∧
    (∀ α : ℝ, 1 < α → α < 2 →
      0 < (sandTrace XR XS α).re ∧ 0 < (sandTrace YR YS α).re ∧
        renyi XR XS α = renyi YR YS α) ∧
    ¬ Converts XR XS YR YS ∧
    Both (XR ⊗ₖ R) (XS ⊗ₖ S) (YR ⊗ₖ R) (YS ⊗ₖ S) := by
  obtain ⟨a,b,c,d,_,_,e,f⟩ := catalyst_no_cancel
  refine ⟨a,b,c,d,?_,f,e⟩
  intro α _ _
  obtain ⟨g,h,_,i⟩ := equality22 α
  exact ⟨g,h,i⟩

/-- Concrete trace-one experiments. At both removable orders, the values
    are actual limits of the ratio, not results of total division by zero. -/
theorem dichotomy_witness :
    State leftR ∧ State leftS ∧ State rightR ∧ State rightS ∧
    leftR * leftS ≠ leftS * leftR ∧ rightR * rightS ≠ rightS * rightR ∧
    Tendsto rawRatio (𝓝[≠] 0) (𝓝 (orderRatio 0)) ∧
    Tendsto rawRatio (𝓝[≠] 1) (𝓝 (orderRatio 1)) ∧
    (∀ t : ℝ, 1 < orderRatio t) ∧
    limsup (QRate.best (perfect leftR leftS rightR rightS)) atTop ≤ 1/265 ∧
    (1:ℝ)/265 < 1 ∧ 1 ≤ ⨅ t, orderRatio t :=
  ⟨leftR_valid,leftS_valid,rightR_valid,rightS_valid,left_ne,right_ne,
    ratio_zero,ratio_one,order_strict,zero_gap.1,zero_gap.2.1,order_lower⟩

/-- Normalized auxiliary functions exhibit consistency of the interface.
    No identification with the operational error-exponent functions is made. -/
theorem interface_example :
    Paper30 floor30 (fun x => -leftKL-x) (fun x => -rightKL-x) := by
  unfold Paper30
  rw [kl_reverse_left,kl_reverse_right,kl_forward_left,kl_forward_right]
  refine ⟨sub_self _,sub_self _,sub_zero _,sub_zero _,?_,?_⟩
  · intro μ hj u hu h
    rw [floor30,ite_eq_left hj]
    apply (le_div_iff₀ endpoints_strict.1).mpr
    rw [mul_sub,mul_div_cancel₀ _ hu.ne',mul_neg] at h
    linarith
  · intro μ h1 h2
    simp only [floor30,h1,h2,or_self,ite_false]

theorem positive_error_floor :
    0 < decay ∧
    limsup (QRate.best (imperfect (fun n => Real.exp (-decay*n)))) atTop ≤ 1/128 ∧
    (1:ℝ)/128 < 1 ∧ 1 ≤ ⨅ μ : Set.Icc (-decay) decay, floor30 μ :=
  ⟨decay_pos,exponential_output,by norm_num,paper30_lower interface_example⟩

theorem both_refutations : ¬ Sufficiency22 ∧ ¬ universal34 :=
  ⟨refute22,refute34⟩

end QCert

#print axioms QCert.galke_witness
#print axioms QCert.dichotomy_witness
#print axioms QCert.interface_example
#print axioms QCert.positive_error_floor
#print axioms QCert.both_refutations
