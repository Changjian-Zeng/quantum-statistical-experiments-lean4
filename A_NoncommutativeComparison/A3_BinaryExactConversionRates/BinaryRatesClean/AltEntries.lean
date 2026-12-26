import TraceConclusion

noncomputable section
namespace ExteriorPowers
open TraceStates JointGrid QCert Matrix
open scoped Classical

variable {L : Type}

theorem alt_repeat (X : Packet L) {α : Type} [Fintype α] [DecidableEq α]
    {x : α → X.D} (hx : ¬ Function.Injective x) (y : α → X.D) :
    altMean (slotRep X α) x y = 0 := by
  unfold Function.Injective at hx
  push Not at hx
  obtain ⟨i, j, eq, ne⟩ := hx
  have fix : slotPerm X (Equiv.swap i j) x = x := by
    funext k
    change x (Equiv.swap i j k) = x k
    by_cases a : k = i
    · rw [a, Equiv.swap_apply_left, eq]
    by_cases b : k = j
    · rw [b, Equiv.swap_apply_right, eq]
    rw [Equiv.swap_apply_of_ne_of_ne a b]
  have sign : parity (Equiv.swap i j) = -1 := by
    simp [parity, Equiv.Perm.sign_swap ne]
  let M : Sq (α → X.D) := altMean (slotRep X α)
  have p : permute (slotPerm X (Equiv.swap i j)) * M = parity (Equiv.swap i j) • M :=
    alt_left (slotRep X α) (Equiv.swap i j)
  rw [permute_mul, sign, neg_one_smul] at p
  have q := congrArg (fun A : Sq (α → X.D) => A x y) p
  rw [Matrix.submatrix_apply, fix, id_eq, Matrix.neg_apply] at q
  exact neg_eq_self.mp q.symm

theorem alt_entry (X : Packet L) {α : Type} [Fintype α] [DecidableEq α] (x : α → X.D) :
    altMean (slotRep X α) x x =
      if Function.Injective x then ((Fintype.card α).factorial : ℂ)⁻¹ else 0 := by
  by_cases hx : Function.Injective x
  · rw [ite_eq_left hx, alt_diag X hx, Fintype.card_perm]
  · rw [ite_eq_right hx, alt_repeat X hx x]

end ExteriorPowers
#print axioms ExteriorPowers.alt_repeat
#print axioms ExteriorPowers.alt_entry
