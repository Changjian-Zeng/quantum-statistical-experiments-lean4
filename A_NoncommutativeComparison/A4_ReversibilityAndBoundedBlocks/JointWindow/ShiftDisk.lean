import TraceFamily

noncomputable section
namespace LieMemory
open Complex
open scoped ComplexConjugate

def shiftDisk (T : ℝ) (w : ℂ) :=
  (w + stripCoordinate (-I*T)) / (1 - stripCoordinate (-I*T)*w)

variable (T : ℝ) {w z : ℂ}

theorem shiftDisk_parameter : ‖stripCoordinate (-I*T)‖ < 1 :=
  stripCoordinate_norm (by simp)

theorem shiftDisk_conj : conj (stripCoordinate (-I*T)) = -stripCoordinate (-I*T) := by
  have h : stripCoordinate (-conj (-I*T)) = -conj (stripCoordinate (-I*T)) :=
    mirror_strip _
  rw [show -conj (-I*T) = -I*T by simp] at h
  exact (neg_eq_iff_eq_neg.mp h.symm)

theorem shiftDisk_ne (hw : ‖w‖ ≤ 1) : 1 - stripCoordinate (-I*T)*w ≠ 0 := by
  have h : ‖stripCoordinate (-I*T)*w‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hw).trans_lt (shiftDisk_parameter T)
  intro e
  rw [← sub_eq_zero.mp e,norm_one] at h
  exact lt_irrefl _ h

theorem shiftDisk_analytic (hw : ‖w‖ ≤ 1) : AnalyticAt ℂ (shiftDisk T) w := by
  have f : AnalyticAt ℂ (fun u : ℂ => u + stripCoordinate (-I*T)) w := by fun_prop
  have g : AnalyticAt ℂ (fun u : ℂ => 1 - stripCoordinate (-I*T)*u) w := by fun_prop
  exact f.div g (shiftDisk_ne T hw)

theorem shiftDisk_identity (hw : ‖w‖ ≤ 1) :
    (1 - ‖shiftDisk T w‖ ^ 2) * ‖1 - stripCoordinate (-I*T)*w‖ ^ 2 =
      (1 - ‖stripCoordinate (-I*T)‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
  rw [shiftDisk,norm_div,div_pow,sub_mul,one_mul,
    div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (shiftDisk_ne T hw)))]
  apply Complex.ofReal_injective
  simp only [ofReal_sub,ofReal_mul,ofReal_one,← normSq_eq_norm_sq,← mul_conj,
    map_sub,map_one,map_mul,map_add,shiftDisk_conj]
  ring

theorem shiftDisk_norm (hw : ‖w‖ < 1) : ‖shiftDisk T w‖ < 1 := by
  have h := shiftDisk_parameter T
  have p : 0 < 1 - ‖stripCoordinate (-I*T)‖ ^ 2 := by nlinarith [norm_nonneg (stripCoordinate (-I*T))]
  have q : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have e := (shiftDisk_identity T hw.le).symm ▸ mul_pos p q
  have f := pos_of_mul_pos_left e (sq_nonneg _)
  nlinarith

theorem shiftDisk_gap :
    ∃ c : ℝ, 0 < c ∧ ∀ w : ℂ, ‖w‖ < 1 → c * (1 - ‖w‖) ≤ 1 - ‖shiftDisk T w‖ := by
  have h := shiftDisk_parameter T
  have p : 0 < 1 - ‖stripCoordinate (-I*T)‖ ^ 2 := by nlinarith [norm_nonneg (stripCoordinate (-I*T))]
  refine ⟨(1 - ‖stripCoordinate (-I*T)‖ ^ 2) / 8, by positivity, ?_⟩
  intro w hw
  have n := shiftDisk_norm T hw
  have b : ‖1 - stripCoordinate (-I*T)*w‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one,norm_mul]
    linarith [(mul_le_of_le_one_right (norm_nonneg (stripCoordinate (-I*T))) hw.le)]
  have s : ‖1 - stripCoordinate (-I*T)*w‖ ^ 2 ≤ 4 := by
    nlinarith [norm_nonneg (1 - stripCoordinate (-I*T)*w)]
  have q : 0 ≤ 1 - ‖shiftDisk T w‖ ^ 2 := by nlinarith [norm_nonneg (shiftDisk T w)]
  have m : 1 - ‖w‖ ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have r := mul_le_mul_of_nonneg_left m p.le
  rw [← shiftDisk_identity T hw.le] at r
  have u := r.trans (mul_le_mul_of_nonneg_left s q)
  nlinarith [sq_nonneg (1 - ‖shiftDisk T w‖)]

theorem shiftDisk_cos_ne (hz : |z.re| ≤ 1) : cos (Real.pi * z / 4) ≠ 0 := by
  rcases hz.eq_or_lt with h | h
  · intro e
    have g := stripCoordinate_edge h
    simp [stripCoordinate,tan_eq_sin_div_cos,e] at g
  exact norm_pos_iff.mp ((norm_nonneg _).trans_lt (strip_sin_lt_cos h))

theorem shiftDisk_strip (hz : |z.re| ≤ 1) :
    shiftDisk T (stripCoordinate z) = stripCoordinate (z - I*T) := by
  have h := Complex.tan_add' ⟨cos_ne_zero_iff.mp (shiftDisk_cos_ne hz),
    cos_ne_zero_iff.mp (shiftDisk_cos_ne (z := -I*T) (by simp))⟩
  unfold shiftDisk stripCoordinate
  rw [show Real.pi * (z - I*T) / 4 = Real.pi * z / 4 + Real.pi * (-I*T) / 4 by ring,
    h,mul_comm (tan (Real.pi * z / 4))]

theorem shiftDisk_I : shiftDisk T I = I := by
  rw [shiftDisk,div_eq_iff (shiftDisk_ne T (w := I) (by simp))]
  linear_combination stripCoordinate (-I*T) * I_sq

theorem shiftDisk_neg_I : shiftDisk T (-I) = -I := by
  rw [shiftDisk,div_eq_iff (shiftDisk_ne T (w := -I) (by simp))]
  linear_combination stripCoordinate (-I*T) * I_sq

end LieMemory
