import AnchorFixedCancelSource

noncomputable section

open scoped NNReal

namespace AnchorRates

variable {B : Type*} [CommSemiring B] [Algebra ℝ≥0 B]
  {R : B → B → Prop} {u : ℝ → B} {x y z : B}

theorem SourceOrder.reuse (h : SourceOrder R u)
    (p : R (x + z) (y + z)) {c : ℝ≥0} (hc : 0 < c) (C : ℝ≥0) :
    R (C • x + c • z) (C • y + c • z) := by
  have iter (n : ℕ) : R ((n:ℝ≥0) • x + z) ((n:ℝ≥0) • y + z) := by
    induction n with
    | zero => simpa using h.refl z
    | succ n ih =>
      rw [Nat.cast_succ, add_smul, add_smul, one_smul, one_smul, add_assoc]
      refine h.trans (h.add (h.refl _) p) ?_
      rw [add_left_comm, add_comm _ y, add_assoc]
      exact h.add (h.refl y) ih
  obtain ⟨n, hn⟩ := exists_nat_gt (C / c)
  have np : 0 < (n : ℝ≥0) := lt_of_le_of_lt zero_le hn
  have cl : C / n ≤ c := by
    rw [div_le_iff₀ np, mul_comm]
    exact ((div_lt_iff₀ hc).mp hn).le
  obtain ⟨d, hd⟩ := exists_add_of_le cl
  have t := h.add (h.scale (iter n) (C/n)) (h.refl (d • z))
  simpa only [smul_add, smul_smul, div_mul_cancel₀ _ np.ne', add_assoc, ← add_smul,
    ← hd] using t

theorem SourceOrder.bound (h : SourceOrder R u) (hx : SourceBox R u x)
    (hy : SourceBox R u y) (hz : SourceBox R u z) :
    ∃ k : ℝ, 0 < k ∧ R (u (-k) * x) z ∧ R z (u k * y) := by
  obtain ⟨_, b, _, xb⟩ := hx
  obtain ⟨a, _, ay, _⟩ := hy
  obtain ⟨l, r, lz, zr⟩ := hz
  let k := max 1 (max (b-l) (r-a))
  have pk : 0 < k := one_pos.trans_le (le_max_left _ _)
  have bk : b - l ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have ak : r - a ≤ k := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨k, pk, ?_, ?_⟩
  · have p := h.mul xb (u (-k))
    rw [mul_comm x, ← h.shift] at p
    exact h.trans p (h.trans (h.mono (by linarith)) lz)
  · have p := h.mul ay (u k)
    rw [mul_comm y, ← h.shift] at p
    exact h.trans zr (h.trans (h.mono (by linarith)) p)

theorem SourceOrder.enter (h : SourceOrder R u) {k r : ℝ} {C : ℝ≥0} (hr : 0 < r)
    (lo : R (u (-k) * x) z) (a : R (1 + C • (1:B)) (u (-k) + C • u r)) :
    R ((1+C) • x) (u r * (C • x + z)) := by
  have step := h.mul a x
  rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul] at step
  have sh := h.mul (h.mono hr.le) z
  rw [h.zero, one_mul] at sh
  rw [add_smul, one_smul, mul_add, mul_smul_comm, add_comm (C • (u r * x))]
  exact h.trans step (h.add (h.trans lo sh) (h.refl _))

theorem SourceOrder.leave (h : SourceOrder R u) {k r : ℝ} {C : ℝ≥0} (hr : 0 < r)
    (hi : R z (u k * y)) (a : R (u k + C • (1:B)) (1 + C • u r)) :
    R (C • y + z) ((1+C) • (u r * y)) := by
  have step := h.mul a y
  rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul] at step
  have sh := h.mul (h.mono hr.le) y
  rw [h.zero, one_mul] at sh
  rw [add_comm (C • y), add_smul, one_smul]
  exact h.trans (h.add hi (h.refl _)) (h.trans step (h.add sh (h.refl _)))

theorem SourceOrder.cancel (h : SourceOrder R u)
    (hx : SourceBox R u x) (hy : SourceBox R u y)
    (norm : ∀ a : B, a ≠ 0 → ∃ c : ℝ≥0, 0 < c ∧ SourceBox R u (c • a))
    (p : R (x + z) (y + z)) {t : ℝ} (ht : 0 < t) : R x (u t * y) := by
  by_cases ez : z = 0
  · rw [ez, add_zero, add_zero] at p
    have q := h.mul (h.mono ht.le) y
    rw [h.zero, one_mul] at q
    exact h.trans p q
  obtain ⟨c, pc, sc⟩ := norm z ez
  obtain ⟨k, pk, lo, hi⟩ := h.bound hx hy sc
  have hr := half_pos ht
  obtain ⟨C, up, dn⟩ := h.reserve k (t/2) pk hr
  have first := h.enter hr lo dn
  have last := h.leave hr hi up
  have mid := h.trans (h.reuse p pc C) last
  have link := h.mul mid (u (t/2))
  rw [mul_comm (C • x + c • z), mul_comm ((1+C) • (u (t/2) * y)), mul_smul_comm,
    ← mul_assoc, ← h.shift, add_halves] at link
  have pp : 0 < 1+C := by positivity
  have zt := h.scale (h.trans first link) (1+C)⁻¹
  rw [inv_smul_smul₀ pp.ne', inv_smul_smul₀ pp.ne'] at zt
  exact zt

end AnchorRates

#print axioms AnchorRates.SourceOrder.reuse
#print axioms AnchorRates.SourceOrder.bound
#print axioms AnchorRates.SourceOrder.enter
#print axioms AnchorRates.SourceOrder.leave
#print axioms AnchorRates.SourceOrder.cancel

