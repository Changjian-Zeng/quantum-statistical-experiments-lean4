import PositiveCharacters.Base

namespace PositiveCharacters

variable {T : Type*} {F : (T → ℝ) → ℝ}

theorem bound_scale {a : ℝ} {x : T → ℝ} (ha : 0 < a) (hx : Strict x) : Strict (a • x) :=
  fun j => mul_pos ha (hx j)

theorem bound_axis_split (i : T) (x : ℝ) :
    axis i x = ((3-x)/2) • (1 : T → ℝ) + ((x-1)/2) • axis i 3 := by
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
  by_cases e : j = i
  · rw [e, axis_same, axis_same]
    ring
  rw [axis_ne e, axis_ne e]
  ring

theorem axis_bound (h : Character F)
    (law : (DegreeOne F ∧ (Super F ∨ Sub F)) ∨ (DegreeZero F ∧ Tropical F)) (i : T) :
    ∃ M : ℝ, ∀ x ∈ Set.Icc (1:ℝ) 2, F (axis i x) ≤ M := by
  let M := max 3 (F (axis i 3))
  have hm : 1 ≤ M := (show (1:ℝ) ≤ 3 by norm_num).trans (le_max_left _ _)
  have hn : F (axis i 3) ≤ M := le_max_right _ _
  refine ⟨M, ?_⟩
  rintro x ⟨hx,hy⟩
  rcases hx.eq_or_lt with rfl | hx
  · rw [axis_one, h.one]
    exact hm
  have ha : 0 < (3-x)/2 := by linarith
  have hb : 0 < (x-1)/2 := by linarith
  have hr := axis_pos i (show (0:ℝ) < 3 by norm_num)
  have hp := bound_scale ha (strict_one (T := T))
  have hq := bound_scale hb hr
  rcases law with ⟨hd,hs|hs⟩ | ⟨hd,hs⟩
  · let y := (3:ℝ) • (1 : T → ℝ) - axis i x
    have py : Strict y := by
      intro j
      simp only [y, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      by_cases e : j = i
      · rw [e, axis_same]
        linarith
      rw [axis_ne e]
      norm_num
    have hv := hs _ (axis_pos i (show 0 < x by linarith)) _ py
    rw [show axis i x + y = (3:ℝ) • (1 : T → ℝ) from add_sub_cancel _ _,
      hd _ (by norm_num) _ strict_one, h.one] at hv
    exact le_trans (by linarith [h.pos y py] : F (axis i x) ≤ 3) (le_max_left _ _)
  · rw [bound_axis_split]
    refine (hs _ hp _ hq).trans ?_
    rw [hd _ ha _ strict_one, hd _ hb _ hr, h.one]
    calc
      _ ≤ (3-x)/2 * M + (x-1)/2 * M :=
        add_le_add (mul_le_mul_of_nonneg_left hm ha.le) (mul_le_mul_of_nonneg_left hn hb.le)
      _ = M := by ring
  rw [bound_axis_split]
  refine (hs _ hp _ hq).trans ?_
  rw [hd _ ha _ strict_one, hd _ hb _ hr, h.one]
  exact max_le hm hn

end PositiveCharacters
