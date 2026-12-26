import OrderImage

noncomputable section
namespace JointGrid
universe u
open scoped NNReal

variable {A : Type u} [CommSemiring A] [Algebra ℝ≥0 A] {P : A → A → Prop}

theorem absorb_sum (h : Compatible P) {x y z : A} (hy : y ≠ 0)
    (a : P (x+z) (y+z)) {c : ℝ≥0} (hc : 1 < c) : P x (c • y) := by
  obtain ⟨u,hu⟩ := h.upper z
  obtain ⟨v,hv⟩ := h.lower y hy
  have zy : P z ((u*v) • y) := by
    rw [← smul_smul]
    exact h.trans hu (h.scale hv u)
  have iter (n : ℕ) : P ((n:ℝ≥0) • x + z) ((n:ℝ≥0) • y + z) := by
    induction n with
    | zero => simpa using h.refl z
    | succ n ih =>
      rw [Nat.cast_succ,add_smul,add_smul,one_smul,one_smul,add_assoc]
      refine h.trans (h.add (h.refl _) a) ?_
      rw [add_left_comm,add_comm _ y,add_assoc]
      exact h.add (h.refl y) ih
  obtain ⟨δ,rfl⟩ := exists_add_of_le hc.le
  have hd : 0 < δ := by simpa using hc
  obtain ⟨n,hn⟩ := exists_nat_gt (u*v/δ)
  have hn0 : (n:ℝ≥0) ≠ 0 := (lt_of_le_of_lt zero_le hn).ne'
  obtain ⟨b,hb⟩ := exists_add_of_le ((div_lt_iff₀ hd).mp hn).le
  have extra : P z (((n:ℝ≥0)*δ) • y) := by
    rw [hb,add_smul]
    simpa using h.add zy (h.zero (b • y))
  have cmp : P ((n:ℝ≥0) • x) ((n:ℝ≥0) • ((1+δ) • y)) := by
    rw [add_smul,one_smul,smul_add,smul_smul]
    refine h.trans ?_ (h.trans (iter n) (h.add (h.refl _) extra))
    simpa using h.add (h.refl ((n:ℝ≥0) • x)) (h.zero z)
  simpa only [inv_smul_smul₀ hn0] using h.scale cmp (n:ℝ≥0)⁻¹

theorem prod_ne (h : Compatible P) {x y : A} (hx : x ≠ 0) (hy : y ≠ 0) :
    x*y ≠ 0 := by
  intro e
  obtain ⟨u,hu⟩ := h.lower x hx
  obtain ⟨v,hv⟩ := h.lower y hy
  have bad : P x 0 := by
    simpa only [one_mul,smul_mul_assoc,mul_comm y x,e,smul_zero] using h.mul hv x
  apply h.finite 0
  simpa only [add_zero,smul_zero] using h.trans hu (h.scale bad u)

end JointGrid
#print axioms JointGrid.absorb_sum
#print axioms JointGrid.prod_ne
