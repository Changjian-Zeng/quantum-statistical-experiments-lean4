import QuantumCommon.Core

/-! Splitting a prescribed overlap under two pairs of upper bounds. -/
namespace QuantumCommon

variable {x y z T : ℝ}

/-- The two multiplicative caps supply the only additional condition
once the mixed upper bounds are given. -/
theorem readout_split_iff (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ht : 0 < T) (h : 2*z^2 ≤ T*x*y) :
    (∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a*b = z^2 ∧ a ≤ T*x ∧ b ≤ T*y ∧
      a ≤ z+x/2 ∧ b ≤ z+y/2) ↔ z^2 ≤ T*x*(T*y) := by
  constructor
  · rintro ⟨a,b,_,hb,hab,ha',hb',_⟩
    rw [← hab]
    exact mul_le_mul ha' hb' hb (mul_nonneg ht.le hx)
  intro hh
  rcases hz.eq_or_lt with h0 | hpos
  · subst z
    exact ⟨0,0,le_rfl,le_rfl,by ring,by positivity,by positivity,by positivity,by positivity⟩
  have hx' : 0 < x := by
    by_contra! h0
    have := le_antisymm h0 hx
    rw [this, mul_zero, zero_mul] at h
    nlinarith
  let a := min (T*x) (z+x/2)
  have ha : 0 < a := by unfold a; positivity
  have hb : z^2 ≤ a * (T*y) := by
    unfold a
    rcases le_total (T*x) (z+x/2) with hle | hle
    · rwa [min_eq_left hle]
    · rw [min_eq_right hle]
      nlinarith [mul_nonneg hz (mul_nonneg ht.le hy)]
  have hc : z^2 ≤ a * (z+y/2) := by
    unfold a
    rcases le_total (T*x) (z+x/2) with hle | hle
    · rw [min_eq_left hle]
      nlinarith [mul_nonneg (mul_nonneg ht.le hx) hz]
    · rw [min_eq_right hle, sq]
      gcongr <;> linarith
  refine ⟨a,z^2/a,ha.le,by positivity,?_,min_le_left _ _,?_,min_le_right _ _,?_⟩
  · exact mul_div_cancel₀ _ ha.ne'
  · rw [div_le_iff₀ ha, mul_comm (T*y)]
    exact hb
  · rw [div_le_iff₀ ha, mul_comm (z+y/2)]
    exact hc

theorem readout_split (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ht : 1/2 ≤ T) (h : 2*z^2 ≤ T*x*y) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a*b = z^2 ∧ a ≤ T*x ∧ b ≤ T*y ∧
      a ≤ z+x/2 ∧ b ≤ z+y/2 := by
  have ht' : 0 < T := by linarith
  apply (readout_split_iff hx hy hz ht' h).mpr
  calc
    _ ≤ 1/2 * (T*x*y) := by linarith
    _ ≤ T * (T*x*y) := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by ring

/-- Strict positivity alone does not suffice, even for equal unit weights. -/
theorem readout_split_counterexample :
    let x : ℝ := 1
    let y : ℝ := 1
    let z : ℝ := 1/4
    let T : ℝ := 1/8
    0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 < T ∧ 2*z^2 ≤ T*x*y ∧
    ¬ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a*b = z^2 ∧ a ≤ T*x ∧ b ≤ T*y ∧
      a ≤ z+x/2 ∧ b ≤ z+y/2 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [readout_split_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end QuantumCommon
