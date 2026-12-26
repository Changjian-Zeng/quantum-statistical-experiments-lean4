import MarkedCycle

noncomputable section
namespace TraceStates
open Equiv

variable {α : Type} [Fintype α] [DecidableEq α]

theorem parity_option (σ : Perm α) : parity (optionCongr σ) = parity σ := by
  let e : α ⊕ Unit ≃ Option α := (optionEquivSumPUnit α).symm
  have h : e.permCongr (σ.sumCongr 1) = optionCongr σ := by
    ext (a|a) <;> rfl
  rw [← h,parity,parity,Perm.sign_permCongr,Perm.sign_sumCongr,Perm.sign_one,mul_one]

theorem parity_insert (a : α) (σ : Perm α) :
    parity (swap none (some a) * optionCongr σ) = -parity σ := by
  have h : parity (swap none (some a)) = -1 := by
    simp [parity,Perm.sign_swap (show none ≠ some a by simp)]
  rw [parity_mul,parity_option,h,neg_one_mul]

theorem signed_split (f : Perm (Option α) → ℂ) :
    ∑ π, parity π * f π = (∑ σ : Perm α, parity σ * f (optionCongr σ)) -
      ∑ a : α, ∑ σ : Perm α, parity σ * f (swap none (some a) * optionCongr σ) := by
  rw [← Perm.decomposeOption.symm.sum_comp (fun π => parity π * f π),
    Fintype.sum_prod_type,Fintype.sum_option]
  have e : swap none none = (1 : Perm (Option α)) := swap_self _
  simp only [Perm.decomposeOption_symm_apply,e,one_mul,parity_option,
    parity_insert,neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg]

end TraceStates

#print axioms TraceStates.parity_option
#print axioms TraceStates.parity_insert
#print axioms TraceStates.signed_split
