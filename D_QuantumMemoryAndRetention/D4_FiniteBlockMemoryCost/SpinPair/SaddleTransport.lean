import SaddleOrigin

noncomputable section
namespace SaddleResponse
open Real Filter Topology AngleContact Set
open ArcDifferential (Coord Path D Expansion row col level atom point)
set_option maxHeartbeats 1600000

variable {ι : Type*} {l : Filter ι} {p : ι → Data} {C S R θ L : ℝ} {z : ι → Coord}

theorem Valid.regular {p : Data} {x : Coord} (h : Valid p x) (hm : 0 < (p.move x).model θ 0) :
    p.regular θ x ∧ 0 < p.model θ x := by
  rw [h.move] at hm
  have a := h.model θ 0
  rw [smul_zero,add_zero] at a
  rw [a] at hm
  refine ⟨⟨?_,?_⟩,hm⟩
  · intro e
    rw [Data.factorization p.inside p.pos,e,mul_zero,mul_zero] at hm
    exact (lt_irrefl _ hm)
  have hi : p.H*(1-p.x) + (x.1-x.2.1)/p.t = p.h x - p.i x := by unfold Data.h Data.i; ring
  have hj : p.H*(1-p.y) + (x.1-x.2.2)/p.t = p.h x - p.j x := by unfold Data.h Data.j; ring
  simp only [Data.correction,Expansion.add,Expansion.scale,Expansion.constant,atom,point,
    LinearMap.sub_apply,show level x = x.1 from rfl,show row x = x.2.1 from rfl,
    show col x = x.2.2 from rfl,hi,hj]
  exact ⟨⟨⟨h.i.1,sub_pos.mpr h.i.2⟩,h.j.1,sub_pos.mpr h.j.2⟩,trivial⟩

variable [l.IsCountablyGenerated]

theorem Contact.local_regular (g : Contact l p C S R θ L) (hz : Tendsto z l (𝓝 0)) :
    ∀ᶠ n in l, (p n).regular θ (z n) ∧ 0 < (p n).model θ (z n) := by
  obtain ⟨_,u⟩ := g.moved hz
  filter_upwards [g.valid hz,u.regular] with n v t
  exact v.regular t.2

theorem Contact.local_full_limits (g : Contact l p C S R θ L) (hz : Tendsto z l (𝓝 0))
    (d e f : Path l) :
    Tendsto (fun n => D ((p n).full θ) (d.vec n) (z n) * (p n).mass) l
      (𝓝 (-d.limit C S R / (2*q C S R))) ∧
    Tendsto (fun n => D (D ((p n).full θ) (d.vec n)) (e.vec n) (z n)) l
      (𝓝 (-(d.limit C S R * e.limit C S R))) ∧
    Tendsto (fun n => D (D (D ((p n).full θ) (d.vec n)) (e.vec n)) (f.vec n) (z n) /
      (p n).mass) l (𝓝 (d.limit C S R * e.limit C S R * f.limit C S R * (2*q C S R))) := by
  obtain ⟨_,u⟩ := g.moved hz
  let shift := fun (d : Path l) => (⟨fun n => (p n).ratioStep (z n) • d.vec n,d.dest,
    by simpa using (g.ratio_step hz).smul d.tends⟩ : Path l)
  obtain ⟨a,b,c⟩ := u.full_limits (shift d) (shift e) (shift f)
  have v := g.valid hz
  have m := g.mass_step hz
  have i := a.div m one_ne_zero
  have j := c.mul m
  rw [div_one] at i
  rw [mul_one] at j
  refine ⟨?_,?_,?_⟩
  · apply i.congr'
    filter_upwards [v] with n h
    have k : (p n).massStep (z n) ≠ 0 := by
      have z₀ := h.shift.mass_pos.ne'
      rw [h.mass] at z₀
      exact right_ne_zero_of_mul z₀
    simp only [Pi.div_apply,shift,(h.transport θ (d.vec n) (e.vec n) (f.vec n)).1]
    rw [h.move,h.mass,← mul_assoc,mul_div_cancel_right₀ _ k]
  · apply b.congr'
    filter_upwards [v] with n h
    exact (h.transport θ (d.vec n) (e.vec n) (f.vec n)).2.1
  apply j.congr'
  filter_upwards [v] with n h
  have k : (p n).massStep (z n) ≠ 0 := by
    have z₀ := h.shift.mass_pos.ne'
    rw [h.mass] at z₀
    exact right_ne_zero_of_mul z₀
  simp only [shift,(h.transport θ (d.vec n) (e.vec n) (f.vec n)).2.2]
  rw [h.move,h.mass,div_mul_eq_div_div,div_mul_cancel₀ _ k]

end SaddleResponse

