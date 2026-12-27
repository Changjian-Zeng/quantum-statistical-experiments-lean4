import PositiveCharacters.Base

namespace PositiveCharacters
open Real Filter Topology

variable {T : Type*} {F : (T → ℝ) → ℝ} {w : T → ℝ}

theorem sign_scale {a b r : ℝ} (ha : 0 < a) (hr : 1 < r) (h : (2:ℝ)^a < r^b) :
    (2*r-1)^a < r^a * r^b := by
  have hp : 0 < r := zero_lt_one.trans hr
  refine (Real.rpow_lt_rpow (by linarith : 0 ≤ 2*r-1) (by linarith : 2*r-1 < 2*r) ha).trans ?_
  rw [Real.mul_rpow (by norm_num) hp.le,mul_comm]
  exact mul_lt_mul_of_pos_left h (Real.rpow_pos_of_pos hp _)

theorem sign_sum {i j : T} (ne : i ≠ j) (r : ℝ) :
    axis i (2*r-1) + axis j (2*r-1) = (2:ℝ) • (axis i r * axis j r) := by
  funext k
  simp only [Pi.add_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
  by_cases h : k = i
  · rw [h,axis_same,axis_same,axis_ne ne,axis_ne ne]
    ring
  by_cases g : k = j
  · rw [g,axis_same,axis_same,axis_ne ne.symm,axis_ne ne.symm]
    ring
  rw [axis_ne h,axis_ne h,axis_ne g,axis_ne g]
  ring

theorem unique_pos (h : Character F) (law : (DegreeOne F ∧ Sub F) ∨
    (DegreeZero F ∧ Tropical F))
    (coord : ∀ i, ∀ a : ℝ, 0 < a → F (axis i a) = a ^ w i)
    (i j : T) (hi : 0 < w i) (hj : 0 < w j) : i = j := by
  by_contra ne
  obtain ⟨r,hr,si,sj⟩ := ((eventually_gt_atTop (1:ℝ)).and
    (((tendsto_rpow_atTop hj).eventually (eventually_gt_atTop ((2:ℝ)^w i))).and
      ((tendsto_rpow_atTop hi).eventually (eventually_gt_atTop ((2:ℝ)^w j))))).exists
  have hp : 0 < r := zero_lt_one.trans hr
  have ht : 0 < 2*r-1 := by linarith
  have hi' := sign_scale hi hr si
  have hj' := sign_scale hj hr sj
  rw [mul_comm (r^w j)] at hj'
  have pos : Strict (axis i r * axis j r) :=
    fun k => mul_pos (axis_pos i hp k) (axis_pos j hp k)
  have val := h.mul (axis i r) (axis_pos i hp) (axis j r) (axis_pos j hp)
  rw [coord i r hp,coord j r hp] at val
  rcases law with ⟨deg,sub⟩|⟨deg,trop⟩
  · have hle := sub _ (axis_pos i ht) _ (axis_pos j ht)
    rw [sign_sum ne,deg 2 (by norm_num) _ pos,val,coord i _ ht,coord j _ ht] at hle
    linarith only [hle,hi',hj']
  have hle := trop _ (axis_pos i ht) _ (axis_pos j ht)
  rw [sign_sum ne,deg 2 (by norm_num) _ pos,val,coord i _ ht,coord j _ ht] at hle
  exact (max_lt hi' hj').not_ge hle

end PositiveCharacters
