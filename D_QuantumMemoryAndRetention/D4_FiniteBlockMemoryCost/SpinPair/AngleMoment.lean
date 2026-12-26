import MomentClip

noncomputable section
namespace AngleMoment
open Real Set Filter Topology MeasureTheory AngleContact AngleCubic
open Complex (I)

def vertical (k : ℕ) (Λ : ℝ) :=
  (2*π)⁻¹ * ∫ v : ℝ, (((-1+v*I:ℂ)^k) * AiryContour.kernel 1 Λ v).re

theorem target_kernel (Λ v : ℝ) :
    Complex.exp (target Λ v) = (Real.exp (Λ-1/3):ℂ) * AiryContour.kernel 1 Λ v := by
  rw [AiryContour.kernel,AiryContour.exponent,Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  unfold target
  push_cast
  ring

theorem vertical_identity (k : ℕ) (Λ : ℝ) :
    (2*π)⁻¹ * (∫ v : ℝ, (((-1+v*I:ℂ)^k) * Complex.exp (target Λ v)).re) =
      Real.exp (Λ-1/3) * vertical k Λ := by
  have eq (v : ℝ) :
      (((-1+v*I:ℂ)^k) * Complex.exp (target Λ v)).re =
      Real.exp (Λ-1/3) * (((-1+v*I:ℂ)^k) * AiryContour.kernel 1 Λ v).re := by
    rw [target_kernel,mul_left_comm,Complex.re_ofReal_mul]
  simp_rw [eq]
  rw [integral_const_mul,vertical]
  ring

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {c s R x y H lam : ι → ℝ} {θ L Λ C : ℝ}
  {A : ι → ℝ → ℂ} {A₀ : ℝ → ℂ} {d k : ℕ}

theorem general_limit (ha : 0 < θ) (small : θ < π/2) (positive : ∀ n, 0 < lam n)
    (interior : ∀ n, Interior (c n) (s n) (R n))
    (size : ∀ n, 0 < H n) (lo : ∀ n, 0 ≤ y n) (up : ∀ n, y n ≤ 1)
    (left : ∀ᶠ n in l, s n*R n/c n ≤ L)
    (right : ∀ᶠ n in l, c n*R n/(s n-c n*R n) ≤ L)
    (zero : Tendsto lam l (𝓝 0)) (four : Tendsto (fun n => H n*lam n^4) l (𝓝 0))
    (one : Tendsto (fun n => H n*d₁ (c n) (s n) (x n) (y n) (R n)*lam n) l (𝓝 (Λ-1)))
    (two : Tendsto (fun n => H n*d₂ (c n) (s n) (y n) (R n)*lam n^2) l (𝓝 2))
    (three : Tendsto (fun n => H n*d₃ (c n) (s n) (y n) (R n)*lam n^3) l (𝓝 (-2)))
    (meas : ∀ n, Measurable (A n))
    (bound : ∀ᶠ n in l, ∀ v : ℝ, |lam n*v| ≤ θ → ‖A n v‖ ≤ C*(1+|v|)^d)
    (lim : ∀ v : ℝ, Tendsto (fun n => A n v) l (𝓝 (A₀ v))) :
    Tendsto (fun n => integral (c n) (s n) (R n) (H n) (x n) (y n) (lam n) θ (A n)) l
      (𝓝 ((2*π)⁻¹ * ∫ v : ℝ, (A₀ v * Complex.exp (target Λ v)).re)) := by
  let F := fun n => clipped (c n) (s n) (R n) (H n) (x n) (y n) (lam n) θ (A n)
  let g := fun v => (A₀ v * Complex.exp (target Λ v)).re
  have clip (v : ℝ) : Tendsto (fun n => F n v) l (𝓝 (g v)) := by
    have h := zero.mul_const v
    rw [zero_mul] at h
    have p := exp_limit interior size lo up left right zero four one two three v
    have r := Complex.continuous_re.continuousAt.tendsto.comp ((lim v).mul p)
    apply r.congr'
    filter_upwards [h.eventually_const_lt (neg_neg_of_pos ha),h.eventually_lt_const ha]
      with n hn hm
    exact (clipped_eq (positive n) (show lam n*v ∈ Ioc (-θ) θ from ⟨hn,hm.le⟩)).symm
  have result : Tendsto (fun n => ∫ v, F n v) l (𝓝 (∫ v, g v)) := by
    refine tendsto_integral_filter_of_dominated_convergence (F := F)
      (majorant C d) ?_ ?_ (majorant_integrable C d) ?_
    · exact Eventually.of_forall fun n =>
        (clipped_measurable (meas n)).aestronglyMeasurable
    · filter_upwards [two.eventually_const_lt (show (1:ℝ) < 2 by norm_num),bound] with n hn b
      exact Eventually.of_forall (clipped_bound (interior n) (size n) (lo n) (up n)
        (positive n) small hn.le b (x n))
    · exact Eventually.of_forall clip
  apply (result.const_mul ((2*π)⁻¹)).congr'
  exact Eventually.of_forall fun n =>
    change_variable (positive n) ha.le (c n) (s n) (R n) (H n) (x n) (y n) (A n)

theorem moment_limit (ha : 0 < θ) (small : θ < π/2) (positive : ∀ n, 0 < lam n)
    (interior : ∀ n, Interior (c n) (s n) (R n))
    (size : ∀ n, 0 < H n) (lo : ∀ n, 0 ≤ y n) (up : ∀ n, y n ≤ 1)
    (left : ∀ᶠ n in l, s n*R n/c n ≤ L)
    (right : ∀ᶠ n in l, c n*R n/(s n-c n*R n) ≤ L)
    (zero : Tendsto lam l (𝓝 0)) (four : Tendsto (fun n => H n*lam n^4) l (𝓝 0))
    (one : Tendsto (fun n => H n*d₁ (c n) (s n) (x n) (y n) (R n)*lam n) l (𝓝 (Λ-1)))
    (two : Tendsto (fun n => H n*d₂ (c n) (s n) (y n) (R n)*lam n^2) l (𝓝 2))
    (three : Tendsto (fun n => H n*d₃ (c n) (s n) (y n) (R n)*lam n^3) l (𝓝 (-2)))
    (meas : ∀ n, Measurable (A n))
    (bound : ∀ᶠ n in l, ∀ v : ℝ, |lam n*v| ≤ θ → ‖A n v‖ ≤ C*(1+|v|)^d)
    (lim : ∀ v : ℝ, Tendsto (fun n => A n v) l (𝓝 ((-1+v*I:ℂ)^k))) :
    Tendsto (fun n => integral (c n) (s n) (R n) (H n) (x n) (y n) (lam n) θ (A n)) l
      (𝓝 (Real.exp (Λ-1/3) * vertical k Λ)) := by
  rw [← vertical_identity]
  exact general_limit (A₀ := fun v => (-1+v*I:ℂ)^k) ha small positive interior size
    lo up left right zero four one two three meas bound lim

end AngleMoment