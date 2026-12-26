import AnchorBound

namespace AnchorRates

variable {A : Type*} [CommRing A] [Algebra ℝ A]
  {ν : A →ₐ[ℝ] ℝ} {K : Set ν.toLinearMap.ker} {S : Set A}
  {e : ν.toLinearMap.ker} {u : ℝ → A}

theorem bound_up (b : OrderSeed K e) (m : MultCone ν S K)
    (sh : ScalarShift ν K e u) (us : ∀ t, u t ∈ S)
    (pos : ∃ C : ℝ, C • e - act ν (u 1) e ∈ K) (t : ℝ) :
    ShiftBound K e (u t - 1) := by
  have aux (n : ℕ) : ShiftBound K e (u (n : ℝ) - 1) := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, sh.zero, sub_self]
      exact bound_zero b
    | succ n ih =>
      have ht := bound_add b (bound_act b m (us 1) pos ih) (bound_unit b)
      rw [sh.unit, mul_sub, mul_one, ← sh.add] at ht
      rw [Nat.cast_succ, add_comm (n : ℝ)]
      convert ht using 1
      abel
  obtain ⟨n, hn⟩ := exists_nat_gt t
  refine bound_trans b (aux n) ?_
  rw [sub_sub_sub_cancel_right]
  exact anchor_shift_mono m sh us hn.le

theorem bound_down (b : OrderSeed K e) (m : MultCone ν S K)
    (sh : ScalarShift ν K e u) (us : ∀ t, u t ∈ S)
    (neg : ∃ C : ℝ, C • e - act ν (u (-1)) e ∈ K) (t : ℝ) :
    ShiftBound K e (1 - u t) := by
  have first : ShiftBound K e (1 - u (-1)) := by
    have g := bound_act b m (us _) neg (bound_unit b)
    rwa [sh.unit, mul_sub, mul_one, ← sh.add, neg_add_cancel, sh.zero] at g
  have aux (n : ℕ) : ShiftBound K e (1 - u (-(n : ℝ))) := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, neg_zero, sh.zero, sub_self]
      exact bound_zero b
    | succ n ih =>
      have ht := bound_add b first (bound_act b m (us _) neg ih)
      rw [mul_sub, mul_one, ← sh.add] at ht
      rw [Nat.cast_succ, neg_add_rev]
      convert ht using 1
      abel
  obtain ⟨n, hn⟩ := exists_nat_gt (-t)
  refine bound_trans b (aux n) ?_
  rw [sub_sub_sub_cancel_left]
  exact anchor_shift_mono m sh us (by linarith)

theorem bound_shifts (sh : ScalarShift ν K e u)
    (up : ∃ C : ℝ, ∃ v ∈ K, v.val = (1 + C • u 1) - (u 2 + C • (1 : A)))
    (lo : ∃ C : ℝ, ∃ v ∈ K, v.val = (u (-1) + C • u 1) - (1 + C • (1 : A))) :
    (∃ C : ℝ, C • e - act ν (u 1) e ∈ K) ∧
    (∃ C : ℝ, C • e - act ν (u (-1)) e ∈ K) := by
  obtain ⟨C, v, hv, ev⟩ := up
  obtain ⟨D, w, hw, ew⟩ := lo
  constructor
  · refine ⟨C - 1, ?_⟩
    have eq : (C - 1) • e - act ν (u 1) e = v := by
      apply Subtype.ext
      change (C - 1) • e.val - u 1 * e.val = v.val
      rw [sh.unit, ev, sub_smul, one_smul, smul_sub, mul_sub, mul_one, ← sh.add, one_add_one_eq_two]
      abel
    rwa [eq]
  · refine ⟨D, ?_⟩
    have eq : D • e - act ν (u (-1)) e = w := by
      apply Subtype.ext
      change D • e.val - u (-1) * e.val = w.val
      rw [sh.unit, ew, smul_sub, mul_sub, mul_one, ← sh.add, neg_add_cancel, sh.zero]
      abel
    rwa [eq]

end AnchorRates

#print axioms AnchorRates.bound_up
#print axioms AnchorRates.bound_down
#print axioms AnchorRates.bound_shifts
