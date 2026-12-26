import ArcGrid

noncomputable section
namespace ArcDifferential
open Real AngleContact Set
set_option maxHeartbeats 1750000

variable {p : Node} {δ θ B d ε gap : ℝ} {K T : Set Parameters}

theorem scaled_cross (e : Active p θ) (hp : near δ p) (hδ : 0 < δ) (hd : 0 < d) :
    min (δ^2/2) δ * d * p.t^3 ≤
    min ((δ/p.q)^2/2) (δ/p.q^2) * (d^2/(p.H^2*p.t^2)+d/(p.H^2*p.t^3)) := by
  have hq : 0 < p.q := q_pos e.inside
  have ht := hp.1
  have hh := e.size
  have a : min ((δ/p.q)^2/2) (δ/p.q^2) = min (δ^2/2) δ / p.q^2 := by
    rw [div_pow,div_right_comm, min_div_div_right (sq_nonneg _)]
  rw [a]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (show 0 ≤ d^2/(p.H^2*p.t^2) by positivity))
    (show 0 ≤ min (δ^2/2) δ / p.q^2 by positivity))
  rw [← mul_div_assoc, mul_div_right_comm,scale₃ e hp,mul_comm (p.t^3),mul_right_comm]

theorem scaled_edge (e : Active p θ) (hp : near δ p) (x d : ℝ) :
    (x/p.q)*d/(p.H*p.t) = x*d*p.t^2 := by
  rw [mul_div_right_comm,scale₂ e hp,mul_comm (p.t^2),mul_right_comm]

theorem margins (e : Active p θ) (hp : near δ p) (hδ : 0 < δ)
    (hb : 0 < B) (hd : 1 ≤ d) (hs : ε ≤ δ^2)
    (ht : p.t ≤ 1) (step : 4*(d*p.t)*p.t ≤ δ)
    (rem : 32*B*p.q^3*p.t < min 1 (min (δ^2/2) δ))
    (sep : gap ≤ δ*d*p.t/2) :
    Margins δ d ε gap (B/p.H^3) p := by
  have hq : 0 < p.q := q_pos e.inside
  have hh := e.size
  have hu := hp.1
  let m := min (δ^2/2) δ
  have hm : 0 < m := by unfold m; positivity
  have eq : B/p.H^3 = B*p.q^3*p.t^9 := by
    have hz : p.H*p.q*p.t^3 = 1 := hp.2.2.2
    have j : (p.H*p.q*p.t^3)^3 = 1 := by rw [hz,one_pow]
    rw [div_eq_iff (by positivity)]
    linear_combination -B*j
  have h₀ : 0 < B/p.H^3 := by positivity
  have h₁ : 32*(B/p.H^3) < 1 := by
    rw [eq]
    have t := pow_le_of_le_one hu.le ht (show 9 ≠ 0 by decide)
    exact lt_of_le_of_lt (by
      rw [← mul_assoc,mul_assoc 32 B]
      exact mul_le_mul_of_nonneg_left t (by positivity)) (rem.trans_le (min_le_left _ _))
  have h₂ : 32*(B/p.H^3) < m*d*p.t^3 := by
    rw [eq]
    calc
      _ = (32*B*p.q^3*p.t)*p.t^8 := by ring
      _ < m * p.t^8 := mul_lt_mul_of_pos_right (rem.trans_le (min_le_right _ _)) (by positivity)
      _ ≤ m*d*p.t^3 := mul_le_mul (le_mul_of_one_le_right hm.le hd)
        (pow_le_pow_of_le_one hu.le ht (by decide)) (by positivity) (by positivity)
  have h₃ : m*d*p.t^3 ≤ δ*d*p.t^2 :=
    mul_le_mul (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith))
      (pow_le_pow_of_le_one hu.le ht (by decide)) (by positivity) (by positivity)
  have h₄ : δ*d*p.t^2 ≤ δ*d*p.t :=
    mul_le_mul_of_nonneg_left (pow_le_of_le_one hu.le ht (by decide)) (by positivity)
  refine ⟨hs,h₀.le,by linarith only [h₁],?_,?_,
    h₂.trans_le (scaled_cross e hp hδ (zero_lt_one.trans_le hd)),?_⟩
  · rw [scaled_edge e hp, mul_assoc,inv_mul_le_iff₀ hδ]
    linarith only [step]
  · rw [scaled_edge e hp]
    linarith only [h₂,h₃,h₀]
  linarith only [h₂,h₃,h₄,h₀,sep]

theorem square_near {h a b x y : ℝ} (ht : 0 < p.t) (h0 : ‖p.loc h a b‖ + p.t < δ)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    ‖p.loc h (a+x) (b+y)‖ < δ := by
  have e : p.loc h (a+x) (b+y) = p.loc h a b + ((0:ℝ),x*p.t,y*p.t) := by
    ext <;> simp [Node.loc] <;> ring
  rw [e]
  apply lt_of_le_of_lt (norm_add_le _ _) (lt_of_le_of_lt _ h0)
  apply add_le_add_right
  rw [Prod.norm_def,Prod.norm_def,norm_zero,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hx.1 ht.le),abs_of_nonneg (mul_nonneg hy.1 ht.le)]
  exact max_le ht.le (max_le (mul_le_of_le_one_left ht.le hx.2) (mul_le_of_le_one_left ht.le hy.2))

end ArcDifferential

