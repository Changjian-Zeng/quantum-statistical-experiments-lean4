import SaddleTransport
import ArcSegment

noncomputable section
namespace SaddleResponse
open Real Filter Topology AngleContact AngleSaddle
open ArcDifferential (Parameters Coord Path controls)
set_option maxHeartbeats 1700000

variable {ι : Type*} {l : Filter ι} {p : ι → Data} {C S R θ : ℝ}

theorem approach {r : ι → ℝ} (ha : 0 < θ) (hb : θ ≤ π/4)
    (h : Interior C S R)
    (hc : Tendsto (fun n => (p n).c) l (𝓝 C)) (hs : Tendsto (fun n => (p n).s) l (𝓝 S))
    (hr : Tendsto r l (𝓝 R))
    (e : ∀ n, Interior (p n).c (p n).s (r n))
    (hx : ∀ n, (p n).x = X (r n))
    (hy : Tendsto (fun n => (p n).y) l (𝓝 (Y C S R)))
    (gap : ∀ n, (p n).y < Y (p n).c (p n).s (r n))
    (radius : ∀ n, (p n).R = r n * scale (p n).c (p n).s (r n) (p n).y)
    (grow : Tendsto (fun n => (p n).H * (√(Y (p n).c (p n).s (r n)-(p n).y))^3) l atTop) :
    ∃ L, Contact l p C S R θ L := by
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
  exact ⟨L,h,hc,hs,v.congr' (Eventually.of_forall fun n => (radius n).symm),hy,t⟩

def Data.gap (p : Data) (r : ℝ) := Y p.c p.s r-p.y

structure Near (δ : ℝ) (p : Data) (r : ℝ) : Prop where
  inside : Interior p.c p.s r
  horizontal : p.x = X r
  below : p.y < Y p.c p.s r
  radius : p.R = r * scale p.c p.s r p.y
  close : p.gap r < δ
  growth : 1 < δ * (p.H * (√(p.gap r))^3)

theorem origin {r u : ι → ℝ} (ha : 0 < θ) (hb : θ ≤ π/4) (h : Interior C S R)
    (hc : Tendsto (fun n => (p n).c) l (𝓝 C)) (hs : Tendsto (fun n => (p n).s) l (𝓝 S))
    (hr : Tendsto r l (𝓝 R)) (h₀ : Tendsto u l (𝓝 0)) (h₁ : ∀ n, 0 < u n)
    (f : ∀ n, Near (u n) (p n) (r n)) : ∃ L, Contact l p C S R θ L := by
  have y := squeeze_zero (fun n => (sub_pos.mpr (f n).below).le) (fun n => (f n).close.le) h₀
  have d := (AngleCenter.Y_limit hc hs hr).sub y
  simp only [sub_sub_cancel,sub_zero] at d
  refine approach ha hb h hc hs hr (fun n => (f n).inside) (fun n => (f n).horizontal)
    d (fun n => (f n).below) (fun n => (f n).radius) ?_
  have a : Tendsto u l (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨h₀,Eventually.of_forall h₁⟩
  apply tendsto_atTop_mono _ (tendsto_inv_nhdsGT_zero.comp a)
  intro n
  rw [Function.comp_apply,← one_div,div_le_iff₀ (h₁ n),mul_comm]
  exact (f n).growth.le

end SaddleResponse

