import Difference

namespace GroupWidth

variable {m p : ℕ}

def segment (m : ℕ) (a : Fin p) (i : Fin m) : Fin (m+1) :=
  ⟨(i.val+a.val)/p, by
    have hp : 0 < p := Nat.zero_lt_of_lt a.isLt
    rw [Nat.div_lt_iff_lt_mul hp,Nat.succ_mul]
    exact (Nat.add_lt_add i.isLt a.isLt).trans_le
      (Nat.add_le_add_right (Nat.le_mul_of_pos_right m hp) p)⟩

theorem segment_eq_iff (a : Fin p) (i : Fin m) (k : Fin (m+1)) :
    segment m a i = k ↔ k.val*p ≤ i.val+a.val ∧ i.val+a.val < (k.val+1)*p := by
  have hp : 0 < p := Nat.zero_lt_of_lt a.isLt
  rw [← Nat.le_div_iff_mul_le hp,← Nat.div_lt_iff_lt_mul hp,← Fin.val_eq_val]
  dsimp [segment]
  omega

theorem segment_step (a : Fin p) (i j : Fin m) (e : segment m a i = j.succ) :
    j.val*p ≤ i.val := by
  have b := ((segment_eq_iff a i j.succ).mp e).1
  rw [Fin.val_succ,Nat.succ_mul] at b
  omega

theorem segment_near (a : Fin p) (i j : Fin m) (e : segment m a i = segment m a j) :
    i.val < j.val+p := by
  have hi := ((segment_eq_iff a i _).mp e).2
  have hj := ((segment_eq_iff a j _).mp rfl).1
  rw [Nat.succ_mul] at hi
  omega

end GroupWidth
