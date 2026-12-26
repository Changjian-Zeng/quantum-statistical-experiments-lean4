import AlternatingMean
import SlotAction

noncomputable section
namespace TraceStates
open JointGrid Matrix QCert

theorem alt_vanish {L : Type} (X : Packet L) (α : Type) [Fintype α] [DecidableEq α]
    (h : Fintype.card X.D < Fintype.card α) : altMean (slotRep X α) = 0 := by
  let M : Sq (α → X.D) := altMean (slotRep X α)
  change M = 0
  ext x y : 1
  obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt x h
  have fix : slotPerm X (Equiv.swap i j) x = x := by
    funext k
    change x (Equiv.swap i j k) = x k
    by_cases a : k = i
    · rw [a, Equiv.swap_apply_left, e]
    by_cases b : k = j
    · rw [b, Equiv.swap_apply_right, e]
    rw [Equiv.swap_apply_of_ne_of_ne a b]
  have sign : parity (Equiv.swap i j) = -1 := by
    simp [parity, Equiv.Perm.sign_swap ne]
  have p : permute (slotPerm X (Equiv.swap i j)) * M = parity (Equiv.swap i j) • M :=
    alt_left (slotRep X α) (Equiv.swap i j)
  rw [permute_mul, sign, neg_one_smul] at p
  have q := congrArg (fun A : Sq (α → X.D) => A x y) p
  rw [Matrix.submatrix_apply, fix, id_eq, Matrix.neg_apply] at q
  exact neg_eq_self.mp q.symm

end TraceStates

#print axioms TraceStates.alt_vanish
