import SlotCoefficients

noncomputable section
namespace ExteriorPowers
open TraceStates JointGrid QCert Matrix
open scoped ComplexOrder MatrixOrder

variable {L α : Type} [Fintype α] [DecidableEq α]

theorem weight_slot (X : Packet L) (p : X.D → ℂ) (π : Equiv.Perm α) :
    diagPower X p α * slotRep X α π = slotRep X α π * diagPower X p α := by
  let d := fun x : α → X.D => ∏ i, p (x i)
  let U : Sq (α → X.D) := slotRep X α π
  change diagonal d * U = U * diagonal d
  ext x y : 1
  rw [diagonal_mul, mul_diagonal]
  have e : U x y = (1 : Sq (α → X.D)) (x ∘ π) y := rfl
  rw [e]
  by_cases h : x ∘ π = y
  · subst y
    rw [Matrix.one_apply_eq, mul_one, one_mul]
    exact (Equiv.prod_comp π (fun i => p (x i))).symm
  · rw [Matrix.one_apply_ne h, mul_zero, zero_mul]

theorem weight_commute (X : Packet L) (p : X.D → ℂ) {P : Sq (words X α).D}
    (s : P ∈ SlotSpan X α) : diagPower X p α * P = P * diagPower X p α := by
  obtain ⟨c, rfl⟩ := slot_coefficients s
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro π _
  rw [Matrix.mul_smul, Matrix.smul_mul, weight_slot]

theorem weight_positive (X : Packet L) {x : X.D → ℝ} (hx : ∀ i, 0 < x i)
    (α : Type) [Fintype α] [DecidableEq α] :
    (diagPower X (fun i => (x i : ℂ)) α).PosDef := by
  change (diagonal (fun y : α → X.D => ∏ i, (x (y i) : ℂ))).PosDef
  apply Matrix.PosDef.diagonal
  intro y
  rw [← Complex.ofReal_prod]
  exact Complex.pos_iff.mpr ⟨Finset.prod_pos (fun i _ => hx (y i)), rfl⟩

theorem weight_pow (X : Packet L) (p : X.D → ℂ) (α : Type)
    [Fintype α] [DecidableEq α] (n : ℕ) :
    diagPower X p α ^ n = diagPower X (fun i => p i ^ n) α := by
  change diagonal (fun y : α → X.D => ∏ i, p (y i)) ^ n =
    diagonal (fun y : α → X.D => ∏ i, p (y i) ^ n)
  rw [Matrix.diagonal_pow]
  simp only [Finset.prod_pow]
  rfl

end ExteriorPowers

#print axioms ExteriorPowers.weight_slot
#print axioms ExteriorPowers.weight_commute
#print axioms ExteriorPowers.weight_positive
#print axioms ExteriorPowers.weight_pow
