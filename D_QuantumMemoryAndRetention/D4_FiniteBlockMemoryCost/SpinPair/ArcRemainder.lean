import ArcExpansion

noncomputable section
namespace ArcDifferential
open Real Filter Topology Set AngleContact
set_option maxHeartbeats 1750000

variable {ι : Type*} {l : Filter ι}

structure Flat (l : Filter ι) (E : ι → Expansion) : Prop where
  valid : ∀ᶠ n in l, (E n).domain 0
  one : ∀ d : Path l, Tendsto (fun n => (E n).one (d.vec n) 0) l (𝓝 0)
  two : ∀ d e : Path l, Tendsto (fun n => (E n).two (d.vec n) (e.vec n) 0) l (𝓝 0)
  three : ∀ d e f : Path l, Tendsto (fun n =>
    (E n).three (d.vec n) (e.vec n) (f.vec n) 0) l (𝓝 0)

variable {A B : ι → Expansion}

theorem Flat.add (a : Flat l A) (b : Flat l B) :
    Flat l (fun n => (A n).add (B n)) := by
  refine ⟨a.valid.and b.valid,fun d => ?_,fun d e => ?_,fun d e f => ?_⟩
  · simpa only [add_zero] using! (a.one d).add (b.one d)
  · simpa only [add_zero] using! (a.two d e).add (b.two d e)
  · simpa only [add_zero] using! (a.three d e f).add (b.three d e f)

theorem Flat.scale (a : Flat l A) (c : ℝ) :
    Flat l (fun n => (A n).scale c) := by
  refine ⟨a.valid,fun d => ?_,fun d e => ?_,fun d e f => ?_⟩
  · simpa only [mul_zero] using! (a.one d).const_mul c
  · simpa only [mul_zero] using! (a.two d e).const_mul c
  · simpa only [mul_zero] using! (a.three d e f).const_mul c

theorem flat_const (c : ι → ℝ) : Flat l (fun n => Expansion.constant (c n)) :=
  ⟨Eventually.of_forall fun _ => trivial,fun _ => tendsto_const_nhds,
    fun _ _ => tendsto_const_nhds,fun _ _ _ => tendsto_const_nhds⟩

theorem log_estimate {t H z b : ℝ} (ht : 0 < t) (hh : 0 < H) (hz : 0 < z) (hb : 0 < b) :
    ((z-b)/t)/z ≤ (log (H*z)-log (H*b))/t ∧
    (log (H*z)-log (H*b))/t ≤ ((z-b)/t)/b := by
  have u := log_le_sub_one_of_pos (div_pos hz hb)
  have v := log_le_sub_one_of_pos (div_pos hb hz)
  rw [log_div hz.ne' hb.ne'] at u
  rw [log_div hb.ne' hz.ne'] at v
  rw [log_mul hh.ne' hz.ne',log_mul hh.ne' hb.ne',add_sub_add_left_eq_sub,
    div_right_comm (z-b) t z,div_right_comm (z-b) t b]
  constructor
  · apply div_le_div_of_nonneg_right _ ht.le
    rw [sub_div,div_self hz.ne']
    linarith
  · apply div_le_div_of_nonneg_right _ ht.le
    rw [sub_div,div_self hb.ne']
    exact u

theorem main_scales {t H z q : ℝ} (ht : 0 < t) (hh : 0 < H) (hz : 0 < z)
    (eq : H*q*t^3 = 1) (b : ℝ) :
    let w := t*q/z
    (m₁ (H*z)-log (H*b))/t = (log (H*z)-log (H*b))/t + w*t/2 - w^2*t^3/12 ∧
    m₂ (H*z)/t^2 = w - w^2*t^2/2 + w^3*t^4/6 ∧
    m₃ (H*z)/t^3 = -(w^2*t) + w^3*t^3 - w^4*t^5/2 := by
  have a : q = 1 / (H*t^3) := by
    rw [eq_div_iff (by positivity)]
    linarith only [eq]
  rw [a]
  dsimp only [m₁,m₂,m₃]
  refine ⟨?_,?_,?_⟩ <;> field_simp
  ring

variable {p : ι → Node} {C S R a θ : ℝ}

theorem form_limit (d : Path l) (L : Form) :
    Tendsto (fun n => L (d.vec n)) l (𝓝 (L d.dest)) :=
  (L.continuous_of_finiteDimensional.tendsto _).comp d.tends

theorem Regime.flat (g : Regime l p C S R a θ) {z b : ι → ℝ} {Z : ℝ} (pos : 0 < Z)
    (hz : Tendsto z l (𝓝 Z)) (hb : Tendsto b l (𝓝 Z))
    (h : Tendsto (fun n => (z n-b n)/(p n).t) l (𝓝 0)) (L : Form) :
    Flat l (fun n => atom (p n).t ((p n).H*z n) ((p n).H*b n) L) := by
  have hh (n : ι) := AngleCenter.size_pos (g.inside n) (g.pos n) (g.eq n)
  have h₀ := hz.eventually_const_lt pos
  have low := h.div hz pos.ne'
  have high := h.div hb pos.ne'
  rw [zero_div] at low high
  have hlog : Tendsto (fun n => (log ((p n).H*z n)-log ((p n).H*b n))/(p n).t) l (𝓝 0) := by
    have k := (h₀.and (hb.eventually_const_lt pos)).mono fun n h =>
      log_estimate (g.pos n) (hh n) h.1 h.2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
      (k.mono fun _ h => h.1) (k.mono fun _ h => h.2)
  have hw := (g.ht.mul (AngleCenter.q_limit g.base g.hc g.hs g.hr)).div hz pos.ne'
  rw [zero_mul,zero_div] at hw
  have he := h₀.mono fun n hn => main_scales (g.pos n) (hh n) hn (g.eq n) (b n)
  have u := (hlog.add ((hw.mul g.ht).div_const 2)).sub (((hw.pow 2).mul (g.ht.pow 3)).div_const 12)
  have v := (hw.sub (((hw.pow 2).mul (g.ht.pow 2)).div_const 2)).add
    (((hw.pow 3).mul (g.ht.pow 4)).div_const 6)
  have w := ((((hw.pow 2).mul g.ht).neg).add (((hw.pow 3).mul (g.ht.pow 3)))).sub
    (((hw.pow 4).mul (g.ht.pow 5)).div_const 2)
  norm_num at u v w
  refine ⟨?_,fun d => ?_,fun d e => ?_,fun d e f => ?_⟩
  · filter_upwards [h₀] with n hn
    simpa [atom,point] using mul_pos (hh n) hn
  · have k := u.mul (form_limit d L)
    rw [zero_mul] at k
    apply k.congr'
    filter_upwards [he] with n hn
    simp only [atom,point,map_zero,zero_div,add_zero]
    rw [← hn.1]
    ring
  · have k := (v.mul (form_limit e L)).mul (form_limit d L)
    rw [zero_mul,zero_mul] at k
    apply k.congr'
    filter_upwards [he] with n hn
    simp only [atom,point,map_zero,zero_div,add_zero]
    rw [← hn.2.1]
    ring
  have k := ((w.mul (form_limit f L)).mul (form_limit e L)).mul (form_limit d L)
  rw [zero_mul,zero_mul,zero_mul] at k
  apply k.congr'
  filter_upwards [he] with n hn
  simp only [atom,point,map_zero,zero_div,add_zero]
  rw [← hn.2.2]
  ring

end ArcDifferential

