import VerticalScale

noncomputable section
namespace AngleVertical
open Real Filter Topology AngleArc

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {p : ι → Row} {a Λ : ℝ}

theorem arc_limit (ha : 0 < a) (hb : a ≤ π)
    (hl : Tendsto (fun n => (p n).lam) l (𝓝 0))
    (hc : ∀ᶠ n in l, 1 ≤ curve (p n).c (p n).s (p n).R (p n).N (p n).j * (p n).lam^2)
    (hp : ∀ v : ℝ, Tendsto (fun n => (p n).profile v) l
      (𝓝 (exp (-(v^2))*cos ((Λ-1)*v + v^3/3)))) :
    Tendsto (fun n => (p n).value a/((p n).lam*(p n).M)) l
      (𝓝 (exp (Λ-1/3)*AiryEquation.value Λ)) := by
  rw [← line_integral]
  apply ((clipped_integral_limit (Λ := Λ) ha hb hl hc hp).const_mul ((2*π)⁻¹)).congr'
  exact Eventually.of_forall fun n => (p n).change_variable ha.le

theorem arc_lower (ha : 0 < a) (hb : a ≤ π)
    (hl : Tendsto (fun n => (p n).lam) l (𝓝 0))
    (hc : ∀ᶠ n in l, 1 ≤ curve (p n).c (p n).s (p n).R (p n).N (p n).j * (p n).lam^2)
    (hp : ∀ v : ℝ, Tendsto (fun n => (p n).profile v) l
      (𝓝 (exp (-(v^2))*cos ((Λ-1)*v + v^3/3)))) (hΛ : 0 < AiryEquation.value Λ) :
    ∀ᶠ n in l, 0 < (p n).value a ∧
      (exp (Λ-1/3)*AiryEquation.value Λ/2)*((p n).lam*(p n).M) < (p n).value a := by
  have h := mul_pos (exp_pos (Λ-1/3)) hΛ
  filter_upwards [(arc_limit ha hb hl hc hp).eventually_const_lt (half_lt_self h)] with n hn
  have b := mul_pos (p n).positive (p n).M_pos
  have t := (lt_div_iff₀ b).mp hn
  exact ⟨(mul_pos (half_pos h) b).trans t,t⟩

theorem arc_positive (ha : 0 < a) (hb : a ≤ π)
    (hl : Tendsto (fun n => (p n).lam) l (𝓝 0))
    (hc : ∀ᶠ n in l, 1 ≤ curve (p n).c (p n).s (p n).R (p n).N (p n).j * (p n).lam^2)
    (hp : ∀ v : ℝ, Tendsto (fun n => (p n).profile v) l
      (𝓝 (exp (-(v^2))*cos ((Λ-1)*v + v^3/3)))) (hΛ : 0 ≤ Λ) :
    ∀ᶠ n in l, 0 < (p n).value a := by
  filter_upwards [arc_lower ha hb hl hc hp (AiryEquation.solution.positive Λ hΛ)] with n hn
  exact hn.1

end AngleVertical