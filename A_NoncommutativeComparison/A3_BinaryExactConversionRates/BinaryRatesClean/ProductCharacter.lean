import SlotCharacter

noncomputable section
namespace TraceStates
open Equiv
open scoped Classical
set_option maxHeartbeats 1600000

variable {D α β : Type} [Fintype D] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

def fixedSum (p : D → ℂ) {α : Type} [Fintype α] [DecidableEq α] (π : Perm α) : ℂ :=
  ∑ x : α → D, if x ∘ π = x then ∏ i, p (x i) else 0

theorem fixed_move (p : D → ℂ) (e : α ≃ β) {π : Perm α} {σ : Perm β}
    (h : ∀ i, e (π i) = σ (e i)) : fixedSum p π = fixedSum p σ := by
  let t := Equiv.arrowCongr e (Equiv.refl D)
  apply Fintype.sum_equiv t
  intro x
  have move : t (x ∘ π) = t x ∘ σ := by
    funext j
    change x (π (e.symm j)) = x (e.symm (σ j))
    apply congrArg x
    apply e.injective
    rw [h, e.apply_symm_apply, e.apply_symm_apply]
  have fix : t x ∘ σ = t x ↔ x ∘ π = x := by rw [← move, t.apply_eq_iff_eq]
  have wt : ∏ j, p (t x j) = ∏ i, p (x i) := e.symm.prod_comp (fun i => p (x i))
  simp only [fix, wt]

theorem fixed_product (p : D → ℂ) (π : Perm α) (σ : Perm β) :
    fixedSum p (Perm.sumCongr π σ) = fixedSum p π * fixedSum p σ := by
  let t := Equiv.sumArrowEquivProdArrow α β D
  rw [fixedSum, fixedSum, fixedSum, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  apply Fintype.sum_equiv t
  intro x
  have fix : x ∘ Perm.sumCongr π σ = x ↔
      (t x).1 ∘ π = (t x).1 ∧ (t x).2 ∘ σ = (t x).2 := by
    rw [← t.apply_eq_iff_eq, Prod.ext_iff]
    rfl
  have wt : ∏ i, p (x i) = (∏ i, p ((t x).1 i)) * ∏ i, p ((t x).2 i) :=
    Fintype.prod_sum_type (fun i => p (x i))
  simp only [fix, wt, ite_and, ite_mul, zero_mul]
  simp only [mul_ite, mul_zero]

theorem fixed_unit (p : D → ℂ) (h : ∑ i, p i = 1)
    (α : Type) [Fintype α] [DecidableEq α] : fixedSum p (1 : Perm α) = 1 := by
  have fix (x : α → D) : x ∘ (1 : Perm α) = x := rfl
  simp only [fixedSum, fix, ite_true]
  rw [← Fintype.prod_sum (fun _ : α => p)]
  simp [h]

def productCharacter (p : D → ℂ) (h : ∑ i, p i = 1) : Character where
  val := fixedSum p
  move := fun e => fixed_move p e
  split := fixed_product p
  unit := fixed_unit p h

end TraceStates
#print axioms TraceStates.fixedSum
#print axioms TraceStates.fixed_move
#print axioms TraceStates.fixed_product
#print axioms TraceStates.fixed_unit
#print axioms TraceStates.productCharacter
