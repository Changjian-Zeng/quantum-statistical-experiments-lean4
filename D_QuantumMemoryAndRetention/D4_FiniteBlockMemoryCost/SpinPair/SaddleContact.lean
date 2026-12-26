import SaddleCumulant

noncomputable section
namespace SaddleResponse
open Real Filter Topology AngleContact AngleSaddle
set_option maxHeartbeats 1550000

variable {ι : Type*} {l : Filter ι} {p : ι → Data} {C S R θ : ℝ}

theorem contact (ha : 0 < θ) (hb : θ ≤ π/4)
    (h : Interior C S R)
    (hc : Tendsto (fun n => (p n).c) l (𝓝 C)) (hs : Tendsto (fun n => (p n).s) l (𝓝 S))
    (hr : Tendsto (fun n => (p n).R) l (𝓝 R))
    (hy : Tendsto (fun n => (p n).y) l (𝓝 (Y C S R)))
    (hm : Tendsto (fun n => (p n).mass) l (𝓝 0))
    (hd : Tendsto (fun n => (p n).drift) l (𝓝 0)) :
    ∃ L, Regime l p L (-2*q C S R) θ := by
  obtain ⟨L,f,k⟩ := AngleTransition.bounded h hc hs hr
  have t := squeeze_zero (fun n => (p n).pos.le)
    (fun n => (div_le_one (p n).mass_pos).mp (p n).le_one) hm
  refine ⟨max 1 L,ha,hb,zero_lt_one.trans_le (le_max_left _ _),?_,t,hm,hd,?_⟩
  · filter_upwards [f,k] with n g b
    exact ⟨g.trans (le_max_right _ _),b.trans (le_max_right _ _)⟩
  rw [← contact_cubic h]
  have a := (hs.mul hr).div (hc.add (hs.mul hr)) h.plus.ne'
  have b := (hc.mul hr).div (hs.sub (hc.mul hr)) h.minus.ne'
  exact (((hy.const_sub 1).mul (a.mul (a.const_sub 1))).mul ((a.const_mul 2).const_sub 1)).sub
    ((hy.mul (b.mul (b.const_add 1))).mul ((b.const_mul 2).const_add 1))

theorem Data.exact_bound (p : Data) {r : ℝ} (h : Interior p.c p.s r) (hy : p.y < Y p.c p.s r)
    (small : Y p.c p.s r - p.y ≤ k p.c p.s r / (4*(1+beta p.c p.s r)^2))
    (hr : p.R = r*AngleSaddle.scale p.c p.s r p.y) :
    p.mass^2 ≤ 1 / ((√(q p.c p.s r * B p.c p.s r))^3 *
      (p.H * (√(Y p.c p.s r - p.y))^3)) := by
  have step := stationary h hy
  have eq := moved_curvature h (scale_pos _ _ _ _) (scale_lt_one h hy) step
  have low := (AngleScale.saddle_bounds h hy small).2.2.1
  rw [sqrt_mul (mul_pos (q_pos h) (B_pos h)).le] at low
  change d₂ p.c p.s p.y (r*AngleSaddle.scale p.c p.s r p.y) =
    D p.c p.s r (AngleSaddle.scale p.c p.s r p.y) at eq
  rw [← eq,← hr] at low
  have b := mul_pos (q_pos h) (B_pos h)
  have u := sub_pos.mpr hy
  have hh := p.large
  have ht := p.pos
  rw [le_div_iff₀ (by positivity),Data.mass]
  calc
    _ = (p.H * (√(q p.c p.s r * B p.c p.s r) * √(Y p.c p.s r - p.y)) * p.t^2)^3 := by ring
    _ ≤ (p.H * d₂ p.c p.s p.y p.R * p.t^2)^3 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left low hh.le) (sq_nonneg _)) _
    _ = 1 := by rw [p.scale,one_pow]

theorem saddle [l.IsCountablyGenerated] {r : ι → ℝ} (ha : 0 < θ) (hb : θ ≤ π/4)
    (h : Interior C S R)
    (hc : Tendsto (fun n => (p n).c) l (𝓝 C)) (hs : Tendsto (fun n => (p n).s) l (𝓝 S))
    (hr : Tendsto r l (𝓝 R))
    (e : ∀ n, Interior (p n).c (p n).s (r n))
    (hx : ∀ n, (p n).x = X (r n))
    (hy : Tendsto (fun n => (p n).y) l (𝓝 (Y C S R)))
    (gap : ∀ n, (p n).y < Y (p n).c (p n).s (r n))
    (radius : ∀ n, (p n).R = r n * scale (p n).c (p n).s (r n) (p n).y)
    (grow : Tendsto (fun n => (p n).H * (√(Y (p n).c (p n).s (r n)-(p n).y))^3) l atTop) :
    Tendsto (fun n => (p n).thirdLog θ / ((p n).mass:ℂ)) l (𝓝 ((2*q C S R:ℝ):ℂ)) ∧
    ∀ᶠ n in l, ((p n).second θ).re < -1/2 ∧
      q C S R * (p n).mass < ((p n).thirdLog θ).re := by
  have hd : Tendsto (fun n => (p n).drift) l (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    rw [Data.drift,hx,radius,AngleSaddle.scale,stationary (e n) (gap n),mul_zero,zero_mul]
  have k₁ := k_pos h
  have j : Tendsto (fun n => k (p n).c (p n).s (r n)) l (𝓝 (k C S R)) :=
    (hs.mul hc).mul (hr.div ((hr.pow 2).const_add 1) (den_pos _).ne')
  have y := (AngleCenter.Y_limit hc hs hr).sub hy
  rw [sub_self] at y
  have b := (hc.mul hr).div (hs.sub (hc.mul hr)) h.minus.ne'
  have w : 0 < 1+beta C S R := add_pos one_pos (div_pos (mul_pos h.left h.radius) h.minus)
  have u := j.div (((b.const_add 1).pow 2).const_mul 4)
    (show 4*(1+beta C S R)^2 ≠ 0 by positivity)
  have small := div_pos k₁ (show 0 < 4*(1+beta C S R)^2 by positivity)
  have f := ((AngleCenter.q_limit h hc hs hr).mul (AngleCenter.B_limit h hc hs hr)).sqrt.pow 3
  have m := pow_pos (sqrt_pos.mpr (mul_pos (q_pos h) (B_pos h))) 3
  have a := (f.pos_mul_atTop m grow).inv_tendsto_atTop
  have hm : Tendsto (fun n => (p n).mass) l (𝓝 0) := by
    have u₀ : Tendsto (fun n => (p n).mass^2) l (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ a
      filter_upwards [u.eventually_const_lt (half_lt_self small),
        y.eventually_lt_const (half_pos small)] with n a₁ a₂
      rw [← one_div]
      exact (p n).exact_bound (e n) (gap n) (a₂.trans a₁).le (radius n)
    have t := u₀.sqrt
    rw [sqrt_zero] at t
    exact t.congr' (Eventually.of_forall fun n => sqrt_sq (p n).mass_pos.le)
  have s : Tendsto (fun n => scale (p n).c (p n).s (r n) (p n).y) l (𝓝 1) := by
    have j₀ := (y.div j k₁.ne').sqrt
    rw [zero_div,sqrt_zero] at j₀
    have j₁ := (((j₀.pow 2).const_add 4).sqrt.sub j₀).div_const 2
    norm_num [show Real.sqrt 4 = 2 by norm_num] at j₁
    simpa only [one_pow] using! j₁.pow 2
  have v := hr.mul s
  rw [mul_one] at v
  obtain ⟨L,t⟩ := contact ha hb h hc hs
    (v.congr' (Eventually.of_forall fun n => (radius n).symm)) hy hm hd
  have b₀ := q_pos h
  have res := t.strict (show -2*q C S R < 0 by linarith)
  rw [show -(-2*q C S R)/2=q C S R by ring] at res
  exact ⟨by simpa using t.skew,res⟩

end SaddleResponse

