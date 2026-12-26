import SaddleMove

noncomputable section
namespace SaddleResponse
open Real Filter Topology AngleContact Set
open ArcDifferential (Coord Path D)
set_option maxHeartbeats 1800000

variable {ι : Type*} {l : Filter ι} {p : ι → Data} {C S R θ L : ℝ} {z : ι → Coord}

theorem Contact.length_step (g : Contact l p C S R θ L) (h : Tendsto z l (𝓝 0)) :
    Tendsto (fun n => (p n).lengthStep (z n)) l (𝓝 1) := by
  simpa [Data.lengthStep,Data.loss] using
    ((h.fst_nhds.mul g.shape.vanishes).mul g.loss).const_add 1

theorem Contact.curvature_step (g : Contact l p C S R θ L) (h : Tendsto z l (𝓝 0)) :
    Tendsto (fun n => (p n).curvatureStep (z n)) l (𝓝 1) := by
  have a := (g.hs.mul g.hr).div (g.hc.add (g.hs.mul g.hr)) g.interior.plus.ne'
  have b := (g.hc.mul g.hr).div (g.hs.sub (g.hc.mul g.hr)) g.interior.minus.ne'
  have u := (h.fst_nhds.sub h.snd_nhds.snd_nhds).mul (a.mul (a.const_sub 1))
  have v := h.snd_nhds.snd_nhds.mul (b.mul (b.const_add 1))
  simpa using! (g.shape.vanishes.mul (u.sub v)).const_add 1

theorem Contact.ratio_step (g : Contact l p C S R θ L) (h : Tendsto z l (𝓝 0)) :
    Tendsto (fun n => (p n).ratioStep (z n)) l (𝓝 1) := by
  simpa using! (g.curvature_step h).sqrt.inv₀ (by simp)

theorem Contact.mass_step (g : Contact l p C S R θ L) (h : Tendsto z l (𝓝 0)) :
    Tendsto (fun n => (p n).massStep (z n)) l (𝓝 1) := by
  simpa using! (g.length_step h).mul ((g.ratio_step h).pow 3)

theorem Contact.row (g : Contact l p C S R θ L) (h : Tendsto z l (𝓝 0)) :
    Tendsto (fun n => (p n).i (z n)/(p n).H) l (𝓝 (X R)) := by
  have f := g.hx.add ((h.snd_nhds.fst_nhds.mul g.shape.vanishes).mul g.loss)
  rw [mul_zero,add_zero] at f
  apply f.congr'
  filter_upwards with n
  have a := (p n).large
  have b := (p n).pos
  rw [Data.i,Data.mass]
  field_simp

theorem Contact.column (g : Contact l p C S R θ L) (h : Tendsto z l (𝓝 0)) :
    Tendsto (fun n => (p n).j (z n)/(p n).H) l (𝓝 (Y C S R)) := by
  have f := g.hy.add ((h.snd_nhds.snd_nhds.mul g.shape.vanishes).mul g.loss)
  rw [mul_zero,add_zero] at f
  apply f.congr'
  filter_upwards with n
  have a := (p n).large
  have b := (p n).pos
  rw [Data.j,Data.mass]
  field_simp

theorem Contact.valid (g : Contact l p C S R θ L) (h : Tendsto z l (𝓝 0)) :
    ∀ᶠ n in l, Valid (p n) (z n) := by
  have x := g.row h
  have y := g.column h
  have t := g.length_step h
  have xr := X_range g.interior.radius
  have yr := Y_range g.interior
  filter_upwards [t.eventually_const_lt zero_lt_one,x.eventually_const_lt xr.1,
    y.eventually_const_lt yr.1,x.eventually_lt t xr.2,y.eventually_lt t yr.2,
    (g.curvature_step h).eventually_const_lt zero_lt_one] with n a b c d e f
  have u := (p n).large
  refine ⟨?_,⟨?_,?_⟩,⟨?_,?_⟩,f⟩
  · rw [Data.h_eq]
    exact mul_pos u a
  · exact by simpa using (lt_div_iff₀ u).mp b
  · rw [Data.h_eq,mul_comm]
    exact (div_lt_iff₀ u).mp d
  · exact by simpa using (lt_div_iff₀ u).mp c
  · rw [Data.h_eq,mul_comm]
    exact (div_lt_iff₀ u).mp e

theorem Contact.moved (g : Contact l p C S R θ L) (h : Tendsto z l (𝓝 0)) :
    ∃ L', Contact l (fun n => (p n).move (z n)) C S R θ L' := by
  have v := g.valid h
  let w := fun n => (p n).move (z n)
  have a : Tendsto (fun n => (w n).c) l (𝓝 C) := by
    apply g.hc.congr'
    filter_upwards [v] with n hn
    simp [w,hn.move,Valid.shift]
  have b : Tendsto (fun n => (w n).s) l (𝓝 S) := by
    apply g.hs.congr'
    filter_upwards [v] with n hn
    simp [w,hn.move,Valid.shift]
  have c : Tendsto (fun n => (w n).R) l (𝓝 R) := by
    apply g.hr.congr'
    filter_upwards [v] with n hn
    simp [w,hn.move,Valid.shift]
  have y : Tendsto (fun n => (w n).y) l (𝓝 (Y C S R)) := by
    have m := (g.column h).div (g.length_step h) one_ne_zero
    rw [div_one] at m
    apply m.congr'
    filter_upwards [v] with n hn
    simp only [w,hn.move,Valid.shift,Data.h_eq,Pi.div_apply,div_mul_eq_div_div]
  have hm : Tendsto (fun n => (w n).mass) l (𝓝 0) := by
    have u := g.shape.scale.mul (g.mass_step h)
    rw [zero_mul] at u
    apply u.congr'
    filter_upwards [v] with n hn
    rw [show w n = hn.shift from hn.move,hn.mass]
  have hd : Tendsto (fun n => (w n).drift) l (𝓝 0) := by
    have u := (g.shape.drift.add (g.coeff ⟨z,0,h⟩)).mul (g.ratio_step h)
    simp only [Path.limit,ArcDifferential.slope,AngleDirectional.coefficient,Prod.fst_zero,
      Prod.snd_zero,sub_zero,zero_mul,add_zero,mul_one] at u
    apply u.congr'
    filter_upwards [v] with n hn
    rw [show w n = hn.shift from hn.move,hn.drift]
  obtain ⟨L',k⟩ := contact g.shape.cut g.shape.small g.interior a b c y hm hd
  exact ⟨L',g.interior,a,b,c,y,k⟩

end SaddleResponse

