import AngleModel
noncomputable section
namespace AngleTail
open AngleModel
open AngleCircle AngleArc Real
set_option maxHeartbeats 1000000
variable {c s r a d N ε : ℝ} {h i j : ℕ}

def scale (C b : ℝ) := 6^6 * C^2 * b

theorem decay {C X : ℝ} (hc : 0 < C) (hn : 0 < N) (hx : N^2 ≤ C * X^3) :
    exp (-X) * N^4 ≤ 6^6 * C^2 := by
  have p : 0 < X := by
    by_contra! h
    have q : C * X^3 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le
      (by rw [pow_succ]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h)
    exact (pow_pos hn 2).not_ge (hx.trans q)
  have q : X ≤ 6 * exp (X / 6) := by linarith [Real.add_one_le_exp (X / 6)]
  have r : X^6 ≤ 6^6 * exp X := by
    have m := pow_le_pow_left₀ p.le q 6
    rwa [mul_pow, ← Real.exp_nat_mul, show (↑(6:ℕ):ℝ) * (X/6) = X by ring] at m
  rw [exp_neg, inv_mul_eq_div, div_le_iff₀ (exp_pos _)]
  calc
    _ = (N^2)^2 := by ring
    _ ≤ (C*X^3)^2 := pow_le_pow_left₀ (sq_nonneg _) hx _
    _ = C^2 * X^6 := by ring
    _ ≤ C^2 * (6^6 * exp X) := mul_le_mul_of_nonneg_left r (sq_nonneg _)
    _ = _ := by ring

theorem arc_control {C b X A T : ℝ} (hc : 0 < C) (hb : 0 < b) (hn : 0 < N)
    (hx : N^2 ≤ C * X^3) (ha : 0 < A) (hm : A ≤ b * N * T) :
    0 < T ∧ A * exp (-X) ≤ (scale C b / N^3) * T := by
  have ht := pos_of_mul_pos_right (ha.trans_le hm) (mul_pos hb hn).le
  refine ⟨ht, ?_⟩
  calc
    _ ≤ (b * N * T) * exp (-X) := mul_le_mul_of_nonneg_right hm (exp_pos _).le
    _ = b * T / N^3 * (exp (-X) * N^4) := by field_simp
    _ ≤ b * T / N^3 * (6^6 * C^2) := mul_le_mul_of_nonneg_left (decay hc hn hx) (by positivity)
    _ = _ := by unfold scale; ring

theorem cubic {C b : ℝ} (hr : 0 < r) (u : 0 < c+s*r) (v : 0 < s-c*r)
    (ha : 0 ≤ a) (hp : a ≤ π) (hD : 0 ≤ curve c s r h j)
    (hd : 0 < d) (hn : 0 < N) (li : d*N ≤ (i:ℝ)) (hi : d*N ≤ (h:ℝ)-i)
    (lj : d*N ≤ (j:ℝ)) (hj : d*N ≤ (h:ℝ)-j)
    (hc : 0 < C) (hb : 0 < b) (hs : 2*scale C b ≤ N^3)
    (hx : N^2 ≤ C * (curve c s r h j * loss a)^3)
    (hm : center c s r h j ≤ b * N * arc c s r h i j a) :
    0 < entry c s h i j ∧ 0 < model c s r h i j a ∧
    |log (entry c s h i j) - log (model c s r h i j a)| ≤
      (1/(8*d^3)+2*scale C b)/N^3 := by
  obtain ⟨p,q⟩ := arc_control hc hb hn hx (center_pos u v h j) hm
  have he : 0 ≤ scale C b / N^3 := by unfold scale; positivity
  have le : scale C b / N^3 ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  rw [add_div, mul_div_assoc]
  exact entry_estimate hr u v ha hp hD hd hn li hi lj hj he le p q

end AngleTail

