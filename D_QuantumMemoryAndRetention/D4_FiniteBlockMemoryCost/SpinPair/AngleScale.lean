import ScaleCurvature

noncomputable section
namespace AngleScale
open Real AngleContact AngleSaddle

variable {c s r y : ℝ}

theorem z_eq (h : Interior c s r) (y : ℝ) :
    z c s r y = √(B c s r*(Y c s r-y)/q c s r) := by
  have b := B_pos h
  have p := k_pos h
  rw [z,show q c s r = k c s r * B c s r from rfl]
  congr 1
  field_simp

theorem leading (h : Interior c s r) (hy : y < Y c s r) :
    k c s r*B c s r*z c s r y = √(q c s r*B c s r*(Y c s r-y)) := by
  have p := k_pos h
  have t := mul_pos (mul_pos p (B_pos h)) (z_pos h hy)
  symm
  apply (sqrt_eq_iff_eq_sq ?_ t.le).mpr
  · rw [mul_pow,z_sq h hy,show q c s r = k c s r * B c s r from rfl]
    field_simp
  exact (mul_pos (mul_pos (q_pos h) (B_pos h)) (sub_pos.mpr hy)).le

theorem saddle_estimates (h : Interior c s r) (hy : y < Y c s r) :
    |step c s r y - √(B c s r*(Y c s r-y)/q c s r)| ≤ (Y c s r-y)/(4*k c s r) ∧
    |D c s r (scale c s r y) - 2*√(q c s r*B c s r*(Y c s r-y))| ≤
      2*(1+beta c s r)*B c s r*(Y c s r-y) := by
  have p := k_pos h
  constructor
  · rw [← z_eq h]
    apply (step_error c s r y).trans_eq
    rw [z_sq h hy]
    field_simp
  rw [← leading h hy,← mul_assoc,← mul_assoc]
  apply (D_error h hy).trans_eq
  rw [z_sq h hy]
  field_simp

theorem small (h : Interior c s r) (hy : y < Y c s r)
    (hδ : Y c s r-y ≤ k c s r/(4*(1+beta c s r)^2)) :
    2*(1+beta c s r)*z c s r y ≤ 1 := by
  have a := beta_pos h
  have b := k_pos h
  rw [le_div_iff₀ (by positivity)] at hδ
  apply le_of_sq_le_sq _ zero_le_one
  rw [mul_pow,z_sq h hy,one_pow,← mul_div_assoc,div_le_iff₀ b]
  linarith only [hδ]

theorem saddle_bounds (h : Interior c s r) (hy : y < Y c s r)
    (hδ : Y c s r-y ≤ k c s r/(4*(1+beta c s r)^2)) :
    z c s r y/2 ≤ step c s r y ∧ step c s r y ≤ 2*z c s r y ∧
    √(q c s r*B c s r*(Y c s r-y)) ≤ D c s r (scale c s r y) ∧
    D c s r (scale c s r y) ≤ 3*√(q c s r*B c s r*(Y c s r-y)) := by
  have t := small h hy hδ
  have p := z_pos h hy
  have a : z c s r y ≤ 1 := by linarith only [t,p,mul_pos (beta_pos h) p]
  have e := mul_le_mul_of_nonneg_right a p.le
  obtain ⟨l,u⟩ := abs_le.mp (step_error c s r y)
  rw [← leading h hy,← mul_assoc,← mul_assoc]
  exact ⟨by linarith only [l,e,p],by linarith only [u,e,p],D_lower h hy t,D_upper h hy a⟩

end AngleScale