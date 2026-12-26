import NormalizeIntegral

noncomputable section
namespace AngleNormalize
open Real AngleContact AngleCenter AngleEntropy AngleLocal Filter Topology

variable {ι : Type*} {l : Filter ι} {c s r y t H : ι → ℝ} {c₀ s₀ r₀ a b θ : ℝ}

theorem coordinate_limit (h : Interior c₀ s₀ r₀)
    (hi : ∀ᶠ n in l, Interior (c n) (s n) (r n))
    (hc : Tendsto c l (𝓝 c₀)) (hs : Tendsto s l (𝓝 s₀)) (hr : Tendsto r l (𝓝 r₀))
    (ht : Tendsto t l (𝓝 0))
    (hn : ∀ᶠ n in l, H n*q (c n) (s n) (r n)*t n^3 = 1)
    (ha : Tendsto (fun n => H n*t n*B (c n) (s n) (r n)*(Y (c n) (s n) (r n)-y n))
      l (𝓝 a)) : Tendsto y l (𝓝 (Y c₀ s₀ r₀)) := by
  have hm := (ha.mul ((q_limit h hc hs hr).div (B_limit h hc hs hr) (B_pos h).ne')).mul
    (ht.pow 2)
  norm_num at hm
  have f := (Y_limit hc hs hr).sub hm
  rw [sub_zero] at f
  apply f.congr'
  filter_upwards [hi,hn] with n i d
  exact sub_eq_iff_eq_add'.mpr (sub_eq_iff_eq_add.mp (deviation (y := y n) i d rfl))

theorem model_limit (h : Interior c₀ s₀ r₀) (hi : ∀ᶠ n in l, Interior (c n) (s n) (r n))
    (hc : Tendsto c l (𝓝 c₀)) (hs : Tendsto s l (𝓝 s₀)) (hr : Tendsto r l (𝓝 r₀))
    (ht : Tendsto t l (𝓝 0)) (hp : ∀ᶠ n in l, 0 < t n)
    (hn : ∀ᶠ n in l, H n*q (c n) (s n) (r n)*t n^3 = 1)
    (ha : Tendsto (fun n => H n*t n*B (c n) (s n) (r n)*(Y (c n) (s n) (r n)-y n))
      l (𝓝 a))
    (hb : Tendsto (fun n => centeredIntegral (c n) (s n) (r n*exp (-(t n))) (H n)
      (X (r n)) (y n) (t n) θ) l (𝓝 b)) :
    Tendsto (fun n => model (c n) (s n) (r n*exp (-(t n))) (H n) (H n*X (r n))
      (H n*y n) θ / (amplitude (H n) (X (r n)) (y n) * t n)) l (𝓝 (exp (1/3-a)*b)) := by
  have hy := coordinate_limit h hi hc hs hr ht hn ha
  have hq := (continuous_exp.tendsto _).comp (center_limit h hi hc hs hr ht hp hn ha)
  apply (hq.mul hb).congr'
  filter_upwards [hi,hn,hp,hy.eventually_const_lt (Y_range h).1,hy.eventually_lt_const (Y_range h).2]
    with n i f p u v
  exact (model_ratio i (size_pos i p f) p ⟨u,v⟩ θ).symm

theorem cancel_limit (h : Interior c₀ s₀ r₀) (hi : ∀ᶠ n in l, Interior (c n) (s n) (r n))
    (hc : Tendsto c l (𝓝 c₀)) (hs : Tendsto s l (𝓝 s₀)) (hr : Tendsto r l (𝓝 r₀))
    (ht : Tendsto t l (𝓝 0)) (hp : ∀ᶠ n in l, 0 < t n)
    (hn : ∀ᶠ n in l, H n*q (c n) (s n) (r n)*t n^3 = 1)
    (ha : Tendsto (fun n => H n*t n*B (c n) (s n) (r n)*(Y (c n) (s n) (r n)-y n))
      l (𝓝 a))
    (hb : Tendsto (fun n => centeredIntegral (c n) (s n) (r n*exp (-(t n))) (H n)
      (X (r n)) (y n) (t n) θ) l (𝓝 (exp (a-1/3)*b))) :
    Tendsto (fun n => model (c n) (s n) (r n*exp (-(t n))) (H n) (H n*X (r n))
      (H n*y n) θ / (amplitude (H n) (X (r n)) (y n) * t n)) l (𝓝 b) := by
  have u := model_limit h hi hc hs hr ht hp hn ha hb
  rwa [← mul_assoc,← exp_add,show 1/3-a+(a-1/3) = 0 by ring,exp_zero,one_mul] at u

end AngleNormalize