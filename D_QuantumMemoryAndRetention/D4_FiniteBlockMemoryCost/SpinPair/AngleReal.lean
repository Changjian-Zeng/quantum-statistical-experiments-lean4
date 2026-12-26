import RealArcClip

noncomputable section
namespace AngleReal
open Real Set Filter Topology MeasureTheory AngleContact AngleCubic

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {c s R x y H lam : ι → ℝ} {θ L Λ : ℝ}

theorem arc_limit (ha : 0 < θ) (small : θ < π/2) (positive : ∀ n, 0 < lam n)
    (interior : ∀ n, Interior (c n) (s n) (R n))
    (size : ∀ n, 0 < H n) (lo : ∀ n, 0 ≤ y n) (up : ∀ n, y n ≤ 1)
    (left : ∀ᶠ n in l, s n*R n/c n ≤ L)
    (right : ∀ᶠ n in l, c n*R n/(s n-c n*R n) ≤ L)
    (zero : Tendsto lam l (𝓝 0)) (four : Tendsto (fun n => H n*lam n^4) l (𝓝 0))
    (one : Tendsto (fun n => H n*d₁ (c n) (s n) (x n) (y n) (R n)*lam n) l (𝓝 (Λ-1)))
    (two : Tendsto (fun n => H n*d₂ (c n) (s n) (y n) (R n)*lam n^2) l (𝓝 2))
    (three : Tendsto (fun n => H n*d₃ (c n) (s n) (y n) (R n)*lam n^3) l (𝓝 (-2))) :
    Tendsto (fun n => integral (c n) (s n) (R n) (H n) (x n) (y n) (lam n) θ) l
      (𝓝 (Real.exp (Λ-1/3) * AiryEquation.value Λ)) := by
  let F := fun n => clipped (c n) (s n) (R n) (H n) (x n) (y n) (lam n) θ
  have clip (v : ℝ) : Tendsto (fun n => F n v) l (𝓝 (AngleVertical.density Λ v)) := by
    have h := zero.mul_const v
    rw [zero_mul] at h
    apply (real_limit interior size lo up left right zero four one two three v).congr'
    filter_upwards [h.eventually_const_lt (neg_neg_of_pos ha),h.eventually_lt_const ha]
      with n hn hm
    have e : lam n*v ∈ Ioc (-θ) θ := ⟨hn,hm.le⟩
    unfold F clipped truncated
    rw [indicator_of_mem e]
    rfl
  have result : Tendsto (fun n => ∫ v, F n v) l (𝓝 (∫ v, AngleVertical.density Λ v)) := by
    refine tendsto_integral_filter_of_dominated_convergence (F := F)
      AngleVertical.majorant ?_ ?_ AngleVertical.majorant_integrable ?_
    · exact Eventually.of_forall fun n =>
        (clipped_measurable (c n) (s n) (R n) (H n) (x n) (y n) (lam n) θ).aestronglyMeasurable
    · filter_upwards [two.eventually_const_lt (show (1:ℝ) < 2 by norm_num)] with n hn
      exact Eventually.of_forall (clipped_bound (interior n) (size n) (lo n) (up n)
        small hn.le (x n))
    · exact Eventually.of_forall clip
  rw [← AngleVertical.line_integral]
  apply (result.const_mul ((2*π)⁻¹)).congr'
  exact Eventually.of_forall fun n =>
    change_variable (positive n) ha.le (c n) (s n) (R n) (H n) (x n) (y n)

end AngleReal