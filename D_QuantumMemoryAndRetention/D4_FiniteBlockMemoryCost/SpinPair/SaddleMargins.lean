import SaddleGrid

noncomputable section
namespace SaddleResponse
open Real AngleContact Set
set_option maxHeartbeats 1700000

variable {p : Data} {δ B d ε gap : ℝ}

theorem margins (hδ : 0 < δ) (hb : 0 < B) (hd : 1 ≤ d) (hs : ε ≤ δ^2)
    (unit : 1 ≤ p.H*p.loss^2) (step : 4*d/(p.H*p.loss) ≤ δ)
    (tail : 32*B*p.loss^3 < min 1 (min (δ^2/2) δ)*p.H)
    (sep : gap ≤ δ*d*p.loss/2) : Margins δ d ε gap (B/p.H^3) p := by
  let m := min (δ^2/2) δ
  have hm : 0 < m := by unfold m; positivity
  let c := min 1 m
  have hc : 0 < c := lt_min one_pos hm
  have hc' : c ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  have u := p.large
  have v := p.loss_pos
  have t : p.loss ≤ 1 := p.le_one
  have j := zero_lt_one.trans_le hd
  have k : 1 ≤ p.H*p.loss := unit.trans (mul_le_mul_of_nonneg_left
    (pow_le_of_le_one v.le t (by decide)) u.le)
  have w : p.H*p.loss ≤ p.H^2*p.loss^3 := by
    calc
      _ ≤ p.H*p.loss*(p.H*p.loss^2) := le_mul_of_one_le_right (by positivity) unit
      _ = _ := by ring
  have h₀ : 0 < B/p.H^3 := by positivity
  have h₁ : 32*(B/p.H^3) < c/(p.H^2*p.loss^3) := by
    rw [← mul_div_assoc,div_lt_div_iff₀ (by positivity) (by positivity)]
    convert! mul_lt_mul_of_pos_right tail (pow_pos u 2) using 1
    · ring
    · unfold c m
      ring
  have h₂ : 32*(B/p.H^3) < 1 := h₁.trans_le
    ((div_le_one (by positivity)).mpr ((min_le_left _ _).trans (k.trans w)))
  have h₃ : 32*(B/p.H^3) < c*d/(p.H^2*p.loss^3) := h₁.trans_le
    (div_le_div_of_nonneg_right (le_mul_of_one_le_right hc.le hd) (by positivity))
  have h₄ : c*d/(p.H^2*p.loss^3) ≤ δ*d/(p.H*p.loss) := by gcongr
  have h₅ : δ*d/(p.H*p.loss) ≤ δ*d*p.loss := by
    rw [div_le_iff₀ (by positivity)]
    convert! le_mul_of_one_le_right (show 0 ≤ δ*d by positivity) unit using 1
    ring
  refine ⟨hs,h₀.le,by linarith only [h₂],?_,by linarith only [h₃,h₄,h₀],?_,
    by linarith only [h₃,h₄,h₅,h₀,sep]⟩
  · rw [mul_div_assoc,inv_mul_le_iff₀ hδ]
    rw [mul_div_assoc] at step
    linarith only [step]
  apply h₃.trans_le
  rw [mul_div_assoc]
  exact mul_le_mul (min_le_right _ _) (le_add_of_nonneg_left (by positivity))
    (by positivity) hm.le

theorem square_near {h a b x y : ℝ} (ht : 0 < p.t) (h0 : ‖p.loc h a b‖ + p.t < δ)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    ‖p.loc h (a+x) (b+y)‖ < δ := by
  have e : p.loc h (a+x) (b+y) = p.loc h a b + ((0:ℝ),x*p.t,y*p.t) := by
    ext <;> simp [Data.loc] <;> ring
  rw [e]
  apply lt_of_le_of_lt (norm_add_le _ _) (lt_of_le_of_lt _ h0)
  apply add_le_add_right
  rw [Prod.norm_def,Prod.norm_def,norm_zero,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hx.1 ht.le),abs_of_nonneg (mul_nonneg hy.1 ht.le)]
  exact max_le ht.le (max_le (mul_le_of_le_one_left ht.le hx.2) (mul_le_of_le_one_left ht.le hy.2))

end SaddleResponse
