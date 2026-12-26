import SlotCharacter

noncomputable section
namespace TraceStates

def expansion (χ : Character) (k n : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (n+1), (-1:ℂ)^i * moment χ (k+i+1) * altValue χ (n-i)

theorem expansion_zero (χ : Character) (k : ℕ) :
    expansion χ k 0 = moment χ (k+1) * altValue χ 0 := by
  simp [expansion]

theorem expansion_succ (χ : Character) (k n : ℕ) :
    expansion χ k (n+1) =
      moment χ (k+1) * altValue χ (n+1) - expansion χ (k+1) n := by
  rw [expansion,Finset.sum_range_succ',expansion,add_comm,sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  simp only [pow_zero,one_mul,Nat.add_zero,Nat.sub_zero,Nat.succ_sub_succ_eq_sub,
    pow_succ,mul_neg_one,neg_mul]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => by
    rw [show k+(i+1)+1 = k+1+i+1 by omega])

theorem scale_step (n : ℕ) (a b : ℂ) :
    ((n+1).factorial : ℂ)⁻¹ *
      (((n+1).factorial : ℂ) * a - ((n+1:ℕ):ℂ) * ((n.factorial : ℂ) * b)) = a - b := by
  have h : ((n+1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n+1)
  have e : ((n+1:ℕ):ℂ) * ((n.factorial : ℂ) * b) = ((n+1).factorial : ℂ) * b := by
    rw [Nat.factorial_succ,Nat.cast_mul,mul_assoc]
  rw [e,← mul_sub,inv_mul_cancel_left₀ h]

end TraceStates

#print axioms TraceStates.expansion
#print axioms TraceStates.expansion_zero
#print axioms TraceStates.expansion_succ
#print axioms TraceStates.scale_step
