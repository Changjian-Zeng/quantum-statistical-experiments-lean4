import CenterScale

noncomputable section
namespace AngleCenter
open Real AngleContact Filter Topology

variable {ι : Type*} {l : Filter ι} {c s r y t H b : ι → ℝ} {c₀ s₀ r₀ a : ℝ}

theorem Y_limit (hc : Tendsto c l (𝓝 c₀)) (hs : Tendsto s l (𝓝 s₀))
    (hr : Tendsto r l (𝓝 r₀)) :
    Tendsto (fun n => Y (c n) (s n) (r n)) l (𝓝 (Y c₀ s₀ r₀)) :=
  ((hs.sub (hc.mul hr)).pow 2).div ((hr.pow 2).const_add 1) (den_pos r₀).ne'

theorem B_limit (h : Interior c₀ s₀ r₀) (hc : Tendsto c l (𝓝 c₀))
    (hs : Tendsto s l (𝓝 s₀)) (hr : Tendsto r l (𝓝 r₀)) :
    Tendsto (fun n => B (c n) (s n) (r n)) l (𝓝 (B c₀ s₀ r₀)) :=
  hr.div ((hc.add (hs.mul hr)).mul (hs.sub (hc.mul hr))) (mul_pos h.plus h.minus).ne'

theorem q_limit (h : Interior c₀ s₀ r₀) (hc : Tendsto c l (𝓝 c₀))
    (hs : Tendsto s l (𝓝 s₀)) (hr : Tendsto r l (𝓝 r₀)) :
    Tendsto (fun n => q (c n) (s n) (r n)) l (𝓝 (q c₀ s₀ r₀)) := by
  have hv : Tendsto (fun n => v (r n)) l (𝓝 (v r₀)) :=
    hr.div ((hr.pow 2).const_add 1) (den_pos r₀).ne'
  exact ((hs.mul hc).mul hv).mul (B_limit h hc hs hr)

theorem coefficient_limit (h : Interior c₀ s₀ r₀) (hc : Tendsto c l (𝓝 c₀))
    (hs : Tendsto s l (𝓝 s₀)) (hr : Tendsto r l (𝓝 r₀)) (ha : Tendsto b l (𝓝 a)) :
    Tendsto (fun n => coefficient (c n) (s n) (r n) (b n)) l
      (𝓝 (coefficient c₀ s₀ r₀ a)) := by
  have d : Tendsto (fun n => beta (c n) (s n) (r n)) l (𝓝 (beta c₀ s₀ r₀)) :=
    (hc.mul hr).div (hs.sub (hc.mul hr)) h.minus.ne'
  have u := Y_limit hc hs hr
  have p := (Y_range h).1
  have m := sub_pos.mpr (Y_range h).2
  have f := ((ha.pow 2).mul (q_limit h hc hs hr)).div
    ((B_limit h hc hs hr).pow 2) (pow_pos (B_pos h) 2).ne'
  have g := f.div (u.mul (u.const_sub 1)) (mul_pos p m).ne'
  exact (((d.const_add 1).mul ha.abs).add (d.const_add 2)).add (g.div_const 2)

theorem center_limit (h : Interior c₀ s₀ r₀) (hi : ∀ᶠ n in l, Interior (c n) (s n) (r n))
    (hc : Tendsto c l (𝓝 c₀)) (hs : Tendsto s l (𝓝 s₀)) (hr : Tendsto r l (𝓝 r₀))
    (ht : Tendsto t l (𝓝 0)) (hp : ∀ᶠ n in l, 0 < t n)
    (hn : ∀ᶠ n in l, H n*q (c n) (s n) (r n)*t n^3 = 1)
    (ha : Tendsto (fun n => H n*t n*B (c n) (s n) (r n)*(Y (c n) (s n) (r n)-y n))
      l (𝓝 a)) :
    Tendsto (fun n => H n * normalized (c n) (s n) (X (r n)) (y n) (log (r n)-t n))
      l (𝓝 (1/3-a)) := by
  let u := fun n => H n*t n*B (c n) (s n) (r n)*(Y (c n) (s n) (r n)-y n)
  have hu : Tendsto u l (𝓝 a) := ha
  have hm := (hu.mul ((q_limit h hc hs hr).div (B_limit h hc hs hr) (B_pos h).ne')).mul
    (ht.pow 2)
  have hy : Tendsto y l (𝓝 (Y c₀ s₀ r₀)) := by
    norm_num at hm
    have f := (Y_limit hc hs hr).sub hm
    rw [sub_zero] at f
    apply f.congr'
    filter_upwards [hi,hn] with n i d
    have j := deviation (y := y n) (a := u n) i d rfl
    exact sub_eq_iff_eq_add'.mpr (sub_eq_iff_eq_add.mp j)
  have e := (coefficient_limit h hc hs hr hu).mul ht
  rw [mul_zero] at e
  have g : Tendsto (fun n =>
      H n * normalized (c n) (s n) (X (r n)) (y n) (log (r n)-t n) - (1/3-u n))
      l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ e
    filter_upwards [hi,hn,hp,ht.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num),
      hy.eventually_const_lt (Y_range h).1,hy.eventually_lt_const (Y_range h).2]
      with n i d p b v w
    rw [Real.norm_eq_abs]
    exact scaled_error i p b.le ⟨v,w⟩ d rfl
  have res := g.add (hu.const_sub (1/3))
  simpa only [zero_add,sub_add_cancel] using res

end AngleCenter