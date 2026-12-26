import SlotCoefficients

noncomputable section
namespace ExteriorPowers
open TraceStates JointGrid QCert Matrix

variable {L α β : Type}

def innerPerm (σ : β → Equiv.Perm α) : Equiv.Perm (β × α) where
  toFun z := (z.1, σ z.1 z.2)
  invFun z := (z.1, (σ z.1).symm z.2)
  left_inv z := by simp
  right_inv z := by simp

theorem inner_slot [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (X : Packet L) (σ : β → Equiv.Perm α) :
    (Matrix.of (fun x y : β → α → X.D => ∏ b, slotRep X α (σ b) (x b) (y b))).submatrix
      (Equiv.curry β α X.D) (Equiv.curry β α X.D) =
      slotRep X (β × α) (innerPerm σ) := by
  ext x y : 1
  change (∏ b, (1 : Sq (α → X.D)) (fun a => x (b, σ b a)) (fun a => y (b, a))) =
    (1 : Sq (β × α → X.D)) (x ∘ innerPerm σ) y
  by_cases h : x ∘ innerPerm σ = y
  · subst y
    rw [Matrix.one_apply_eq]
    exact Finset.prod_eq_one fun _ _ => Matrix.one_apply_eq _
  · rw [Matrix.one_apply_ne h]
    obtain ⟨⟨b, a⟩, ha⟩ := Function.ne_iff.mp h
    refine Finset.prod_eq_zero (Finset.mem_univ b) (Matrix.one_apply_ne ?_)
    exact fun e => ha (congrFun e a)

end ExteriorPowers

#print axioms ExteriorPowers.innerPerm
#print axioms ExteriorPowers.inner_slot
