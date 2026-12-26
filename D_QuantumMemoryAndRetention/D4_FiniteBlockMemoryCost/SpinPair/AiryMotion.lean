import AiryPartial

noncomputable section
namespace AiryMixed
open AirySlope Set Filter Topology

variable {A B : ℝ → ℝ} {f e : Field3} {t x y : ℝ}

theorem motion_t (s : Solution A B) (a : A (f t x y) ≠ 0)
    (p : along f t x y) (q : along e t x y) :
    HasDerivAt (fun u => composite A f e u x y)
      (-g A B (f t x y) * dt f t x y + dt e t x y) t := by
  have h := (first_log s a).comp t p.t_at
  exact h.add q.t_at

theorem motion_xt (s : Solution A B) (a : A (f t x y) ≠ 0)
    (p : along f t x y) (q : along e t x y) :
    HasDerivAt (fun u => dx (composite A f e) u x y)
      (-dg A B (f t x y) * dt f t x y * dx f t x y -
        g A B (f t x y) * dt (dx f) t x y + dt (dx e) t x y) t := by
  have h : HasDerivAt (fun u => -g A B (f u x y) * dx f u x y + dx e u x y)
      (-dg A B (f t x y) * dt f t x y * dx f t x y -
        g A B (f t x y) * dt (dx f) t x y + dt (dx e) t x y) t := by
    convert! ((((g_deriv s a).comp t p.t_at).neg.mul p.xt_at).add q.xt_at) using 1
    simp only [Function.comp_apply,Pi.neg_apply]
    ring
  apply h.congr_of_eventuallyEq
  have c := ((s.first (f t x y)).comp t p.t_at).continuousAt
  filter_upwards [c.eventually_ne a,p.1,q.1] with z b pz qz
  exact (plane_x s b pz qz).deriv

theorem motion_yt (s : Solution A B) (a : A (f t x y) ≠ 0)
    (p : along f t x y) (q : along e t x y) :
    HasDerivAt (fun u => dy (composite A f e) u x y)
      (-dg A B (f t x y) * dt f t x y * dy f t x y -
        g A B (f t x y) * dt (dy f) t x y + dt (dy e) t x y) t := by
  have h : HasDerivAt (fun u => -g A B (f u x y) * dy f u x y + dy e u x y)
      (-dg A B (f t x y) * dt f t x y * dy f t x y -
        g A B (f t x y) * dt (dy f) t x y + dt (dy e) t x y) t := by
    convert! ((((g_deriv s a).comp t p.t_at).neg.mul p.yt_at).add q.yt_at) using 1
    simp only [Function.comp_apply,Pi.neg_apply]
    ring
  apply h.congr_of_eventuallyEq
  have c := ((s.first (f t x y)).comp t p.t_at).continuousAt
  filter_upwards [c.eventually_ne a,p.1,q.1] with z b pz qz
  exact (plane_y s b pz qz).deriv

theorem motion_xyt (s : Solution A B) (a : A (f t x y) ≠ 0)
    (p : along f t x y) (q : along e t x y) :
    HasDerivAt (fun u => dy (dx (composite A f e)) u x y)
      (-ddg A B (f t x y) * dt f t x y * dx f t x y * dy f t x y -
        dg A B (f t x y) * (dt (dx f) t x y * dy f t x y +
          dt (dy f) t x y * dx f t x y + dy (dx f) t x y * dt f t x y) -
        g A B (f t x y) * dt (dy (dx f)) t x y + dt (dy (dx e)) t x y) t := by
  let h := (((((dg_deriv s a).comp t p.t_at).neg.mul p.xt_at).mul p.yt_at).sub
    (((g_deriv s a).comp t p.t_at).mul p.xyt_at)).add q.xyt_at
  apply HasDerivAt.congr_of_eventuallyEq (f := fun u =>
    -dg A B (f u x y) * dx f u x y * dy f u x y - g A B (f u x y) * dy (dx f) u x y +
      dy (dx e) u x y)
  · convert! h using 1
    simp only [Function.comp_apply,Pi.neg_apply,Pi.mul_apply]
    ring
  have c := ((s.first (f t x y)).comp t p.t_at).continuousAt
  filter_upwards [c.eventually_ne a,p.1,q.1] with z b pz qz
  exact (plane_xy s b pz qz).deriv

theorem along_composite (s : Solution A B) (a : A (f t x y) ≠ 0)
    (p : along f t x y) (q : along e t x y) : along (composite A f e) t x y := by
  refine ⟨?_,(motion_t s a p q).differentiableAt,(motion_xt s a p q).differentiableAt,
    (motion_yt s a p q).differentiableAt,(motion_xyt s a p q).differentiableAt⟩
  have c := ((s.first (f t x y)).comp t p.t_at).continuousAt
  filter_upwards [c.eventually_ne a,p.1,q.1] with z b pz qz
  exact plane_composite s b pz qz

end AiryMixed
