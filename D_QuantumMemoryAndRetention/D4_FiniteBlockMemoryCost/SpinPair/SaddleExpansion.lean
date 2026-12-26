import SaddleShift

noncomputable section
namespace SaddleResponse
open Real Filter Topology AngleContact AngleCenter
open ArcDifferential (Expansion Coord Path atom point Form main_scales m₁ m₂ m₃ form_limit log_estimate)
set_option maxHeartbeats 1700000

variable {ι : Type*} {l : Filter ι} {p : ι → Data} {C S R θ L : ℝ}

structure Correction (l : Filter ι) (p : ι → Data) (E : ι → Expansion) (a : Coord → ℝ) : Prop where
  valid : ∀ᶠ n in l, (E n).domain 0
  one : ∀ d : Path l, Tendsto (fun n => (E n).one (d.vec n) 0 * (p n).mass) l (𝓝 (a d.dest))
  two : ∀ d e : Path l, Tendsto (fun n => (E n).two (d.vec n) (e.vec n) 0) l (𝓝 0)
  three : ∀ d e f : Path l, Tendsto (fun n =>
    (E n).three (d.vec n) (e.vec n) (f.vec n) 0/(p n).mass) l (𝓝 0)

variable {E F : ι → Expansion} {a b : Coord → ℝ}

theorem Correction.add (u : Correction l p E a) (v : Correction l p F b) :
    Correction l p (fun n => (E n).add (F n)) (fun x => a x + b x) := by
  refine ⟨u.valid.and v.valid,fun d => ?_,fun d e => ?_,fun d e f => ?_⟩
  · simpa only [Expansion.add,add_mul] using! (u.one d).add (v.one d)
  · simpa only [add_zero] using! (u.two d e).add (v.two d e)
  · simpa only [Expansion.add,add_div,add_zero] using! (u.three d e f).add (v.three d e f)

theorem Correction.scale (u : Correction l p E a) (c : ℝ) :
    Correction l p (fun n => (E n).scale c) (fun x => c * a x) := by
  refine ⟨u.valid,fun d => ?_,fun d e => ?_,fun d e f => ?_⟩
  · simpa only [Expansion.scale,mul_assoc] using! (u.one d).const_mul c
  · simpa only [mul_zero] using! (u.two d e).const_mul c
  · simpa only [Expansion.scale,mul_div_assoc,mul_zero] using! (u.three d e f).const_mul c

theorem const_expansion (c : ι → ℝ) :
    Correction l p (fun n => Expansion.constant (c n)) (fun _ => 0) := by
  refine ⟨Eventually.of_forall fun _ => trivial,fun _ => ?_,fun _ _ => tendsto_const_nhds,
    fun _ _ _ => ?_⟩ <;> simp [Expansion.constant,tendsto_const_nhds]

theorem Data.scales (p : Data) {z : ℝ} (hz : 0 < z) (b : ℝ) :
    let w := p.loss/z
    (m₁ (p.H*z)-log (p.H*b))/p.loss = (log (p.H*z)-log (p.H*b))/p.loss +
      (w*p.t/2 - w^2*p.t^3/12)*p.mass ∧
    m₂ (p.H*z)/p.t^2 = w - w^2*p.t^2/2 + w^3*p.t^4/6 ∧
    m₃ (p.H*z)/p.t^3/p.mass = (-(w^2) + w^3*p.t^2 - w^4*p.t^4/2)*p.loss := by
  have k : p.H*(1/p.mass)*p.t^3=1 := by
    rw [mul_right_comm,← Data.mass,mul_one_div,div_self p.mass_pos.ne']
  obtain ⟨a,u,v⟩ := main_scales p.pos p.large hz k b
  rw [mul_one_div] at a u v
  dsimp only [loss]
  refine ⟨?_,u,?_⟩
  · rw [div_div_eq_mul_div,div_div_eq_mul_div,mul_div_right_comm,a]
    ring
  rw [v]
  ring

theorem Contact.atom (g : Contact l p C S R θ L) {z w : ι → ℝ} {Z U : ℝ} (pos : 0 < Z)
    (hz : Tendsto z l (𝓝 Z)) (hw : Tendsto w l (𝓝 Z))
    (h : Tendsto (fun n => (z n-w n)/(p n).loss) l (𝓝 U)) (M : Form) :
    Correction l p (fun n => atom (p n).t ((p n).H*z n) ((p n).H*w n) M)
      (fun x => U/Z*M x) := by
  have h₀ := hz.eventually_const_lt pos
  have hlog : Tendsto (fun n =>
      (log ((p n).H*z n)-log ((p n).H*w n))/(p n).loss) l (𝓝 (U/Z)) := by
    have k := (h₀.and (hw.eventually_const_lt pos)).mono fun n h =>
      log_estimate (p n).loss_pos (p n).large h.1 h.2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (h.div hz pos.ne') (h.div hw pos.ne')
      (k.mono fun _ h => h.1) (k.mono fun _ h => h.2)
  have r : Tendsto (fun n => (p n).loss) l (𝓝 0) := g.loss
  have ht := g.shape.vanishes
  have hv := r.div hz pos.ne'
  rw [zero_div] at hv
  have he := h₀.mono fun n hn => (p n).scales hn (w n)
  have u := hlog.add ((((hv.mul ht).div_const 2).sub
    (((hv.pow 2).mul (ht.pow 3)).div_const 12)).mul g.shape.scale)
  have v := (hv.sub (((hv.pow 2).mul (ht.pow 2)).div_const 2)).add
    (((hv.pow 3).mul (ht.pow 4)).div_const 6)
  have y := ((((hv.pow 2).neg).add (((hv.pow 3).mul (ht.pow 2)))).sub
    (((hv.pow 4).mul (ht.pow 4)).div_const 2)).mul r
  norm_num at u v y
  refine ⟨?_,fun d => ?_,fun d e => ?_,fun d e f => ?_⟩
  · filter_upwards [h₀] with n hn
    simpa [ArcDifferential.atom,point] using mul_pos (p n).large hn
  · have k := u.mul (form_limit d M)
    apply k.congr'
    filter_upwards [he] with n hn
    simp only [ArcDifferential.atom,point,map_zero,zero_div,add_zero]
    rw [← hn.1,Data.loss,div_div_eq_mul_div]
    ring
  · have k := (v.mul (form_limit e M)).mul (form_limit d M)
    rw [zero_mul,zero_mul] at k
    apply k.congr'
    filter_upwards [he] with n hn
    simp only [ArcDifferential.atom,point,map_zero,zero_div,add_zero]
    rw [← hn.2.1]
    ring
  have k := ((y.mul (form_limit f M)).mul (form_limit e M)).mul (form_limit d M)
  rw [zero_mul,zero_mul,zero_mul] at k
  apply k.congr'
  filter_upwards [he] with n hn
  simp only [ArcDifferential.atom,point,map_zero,zero_div,add_zero]
  rw [← hn.2.2]
  ring

end SaddleResponse

