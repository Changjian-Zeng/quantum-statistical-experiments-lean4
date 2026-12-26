import QuantumCommon.StripTargetGate

noncomputable section
namespace QuantumCommon
open Real
variable {x y ℓ ε μ : ℝ}

/-- The sharp linear energy controls the entire real plane. -/
theorem strip_gate_energy (hx : 0 < x) (hy : 0 < y) (hu : x^2+y^2=1)
    (hℓ : 0 < ℓ) (u v : ℝ) :
    targetRoot y ℓ * (u^2+v^2) ≤ ℓ*(y*u-x*v)^2 + v^2 := by
  obtain ⟨_,he,_,hd⟩ := target_root hx hy hu hℓ
  let e := targetRoot y ℓ
  have hB : 0 < 1+ℓ*x^2-e := by
    unfold e
    linarith only [he,hu,sq_pos_of_pos hx,mul_pos hℓ (sq_pos_of_pos hx)]
  have hdet : (ℓ*y^2-e)*(1+ℓ*x^2-e) = (ℓ*x*y)^2 := by
    unfold e
    linear_combination hd - ℓ*(targetRoot y ℓ)*hu
  change e * _ ≤ _
  apply le_of_mul_le_mul_left _ hB
  linear_combination sq_nonneg ((1+ℓ*x^2-e)*v-ℓ*x*y*u) - u^2*hdet

private theorem strip_exp_quadratic {z : ℝ} (hz : 0 ≤ z) :
    exp (-z) ≤ 1-z+z^2 := by
  rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
  have hh : 0 ≤ 1-z+z^2 := by nlinarith only [sq_nonneg (z-1/2)]
  linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp z) hh,pow_nonneg hz 3]

theorem strip_gate_discount (hx : 0 < x) (hy : 0 < y) (hu : x^2+y^2=1)
    (hℓ : 0 < ℓ) (hμ : 0 < μ) (hε : 2*μ*ℓ^2 ≤ ε) (u v : ℝ) :
    (x*u+y*v)^2 + exp (-2*(μ*ℓ))*(y*u-x*v)^2 ≤
      exp (-2*(μ*(targetRoot y ℓ-ε)))*(u^2 + exp (2*μ)*v^2) := by
  have hn : (x*u+y*v)^2 + (y*u-x*v)^2 = u^2+v^2 := by
    linear_combination (u^2+v^2)*hu
  have h₁ := mul_le_mul_of_nonneg_left (strip_gate_energy hx hy hu hℓ u v)
    (show 0 ≤ 2*μ by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (strip_exp_quadratic
    (show 0 ≤ 2*(μ*ℓ) by positivity)) (sq_nonneg (y*u-x*v))
  have h₃ := mul_le_mul hε (show (y*u-x*v)^2 ≤ u^2+v^2 by
    linarith only [hn,sq_nonneg (x*u+y*v)]) (sq_nonneg _) (le_trans (by positivity) hε)
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 2*μ by positivity)
  let z := -2*(μ*(targetRoot y ℓ-ε))
  have h₅ := mul_le_mul_of_nonneg_right (add_one_le_exp z) (sq_nonneg u)
  have h₆ := mul_le_mul_of_nonneg_right (add_one_le_exp (z+2*μ)) (sq_nonneg v)
  rw [mul_add,← mul_assoc _ _ (v^2),← exp_add]
  rw [← neg_mul] at h₂
  unfold z at h₅ h₆
  linarith only [hn,h₁,h₂,h₄,h₅,h₆]

theorem strip_gate_real (hx : 0 < x) (hy : 0 < y) (hu : x^2+y^2=1)
    (hℓ : 0 < ℓ) (hμ : 0 < μ) (hε : 2*μ*ℓ^2 ≤ ε) (u v : ℝ) :
    (x*u+y*(exp (-μ)*v))^2 + (exp (-(μ*ℓ))*(y*u-x*(exp (-μ)*v)))^2 ≤
      exp (-2*(μ*(targetRoot y ℓ-ε)))*(u^2+v^2) := by
  have h := strip_gate_discount hx hy hu hℓ hμ hε u (exp (-μ)*v)
  rw [mul_pow (exp _),← mul_assoc (exp _) _ (v^2),sq (exp _),← exp_add,← exp_add,
    show 2*μ + (-μ + -μ) = 0 by ring,exp_zero,one_mul] at h
  rw [mul_pow (exp (-(μ*ℓ))),sq (exp _),← exp_add,
    show -(μ*ℓ) + -(μ*ℓ) = -2*(μ*ℓ) by ring]
  exact h

end QuantumCommon

