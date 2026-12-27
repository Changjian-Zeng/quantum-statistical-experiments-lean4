import NxAlphaEntropy

namespace NoncommutingTargetRates
open Real Finset Filter ChebyshevSelector NonorthogonalBalancing
variable {d h m K l g b s n t B : ℕ} {μ α C ρ r δ τ η : ℝ}

scoped notation "AlphaSmall" => (fun (d h n s g B : ℕ) (μ η : ℝ) =>
  2*(η+Real.exp (-μ * s/8))*(h:ℝ)*B * NonorthogonalBalancing.slotCount n g d *
    (NonorthogonalBalancing.maskCount n g:ℝ)^2 * (d:ℝ)^(2*g) ≤ 1/2)

theorem alpha_eventual (h : ℕ) (hu : 0 < μ) (ha : 0 < α) :
    ∀ᶠ m : ℕ in atTop, 8*(h:ℝ) ≤ exp (m*(μ*α/128)) := by
  have he : 0 < μ*α/128 := by positivity
  filter_upwards [eventually_ge_atTop ⌈8*(h:ℝ)/(μ*α/128)⌉₊] with m hm
  have hs := (div_le_iff₀ he).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hm))
  exact hs.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))

theorem alpha_small (hd : 0 < d) (hn : n ≤ m) (hu : 0 < μ)
    (hr : 0 ≤ r) (hr' : r ≤ 1/4) (hx : AlphaGrowth d r ≤ μ*α/128)
    (hm : 8*(h:ℝ) ≤ exp (m*(μ*α/128))) (hs : α*m/8 ≤ (s:ℝ))
    (hg : (g:ℝ) ≤ r*m) (hb : (b:ℝ) ≤ r*m) (hB : B ≤ d^b)
    (he : η ≤ exp (-μ * s/8)) : AlphaSmall d h n s g B μ η := by
  have hq := (alpha_entropy hd hn hr hr' hg hb hB).trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)))
  have hv : 2*(η+exp (-μ * s/8)) ≤ 4*exp (-μ * s/8) := by linarith only [he]
  let f := (B:ℝ) * slotCount n g d * (maskCount n g:ℝ)^2 * (d:ℝ)^(2*g)
  have hf : 0 ≤ f := by unfold f; positivity
  calc
    _ = 2*(η+exp (-μ * s/8))*h*f := by unfold f; ring
    _ ≤ 4*exp (-μ * s/8)*h*f := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _)) hf
    _ = exp (-μ * s/8)*(8*h*f)/2 := by ring
    _ ≤ exp (-μ * s/8)*(exp (m*(μ*α/128))*exp (m*(μ*α/128)))/2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul hm hq hf (exp_pos _).le) (exp_pos _).le) (by norm_num)
    _ ≤ 1/2 := by
      rw [← exp_add,← exp_add]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      rw [exp_le_one_iff]
      linarith only [mul_le_mul_of_nonneg_left hs hu.le]

end NoncommutingTargetRates
