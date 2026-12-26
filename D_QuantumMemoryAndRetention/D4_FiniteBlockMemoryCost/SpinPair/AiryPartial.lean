import AiryVariables

noncomputable section
namespace AiryMixed
open AirySlope Set Filter Topology

variable {A B : ℝ → ℝ} {f e : Field3} {t x y : ℝ}

theorem x_chain (s : Solution A B) (a : A (f t x y) ≠ 0)
    (p : DifferentiableAt ℝ (fun u => f t u y) x) (q : DifferentiableAt ℝ (fun u => e t u y) x) :
    HasDerivAt (fun u => composite A f e t u y)
      (-g A B (f t x y) * dx f t x y + dx e t x y) x := by
  have h : HasDerivAt (fun u => f t u y) (dx f t x y) x := p.hasDerivAt
  exact ((first_log s a).comp x h).add q.hasDerivAt

theorem plane_x (s : Solution A B) (a : A (f t x y) ≠ 0)
    (p : plane f t x y) (q : plane e t x y) :
    HasDerivAt (fun u => composite A f e t u y)
      (-g A B (f t x y) * dx f t x y + dx e t x y) x :=
  x_chain s a p.1.self_of_nhds q.1.self_of_nhds

theorem plane_y (s : Solution A B) (a : A (f t x y) ≠ 0)
    (p : plane f t x y) (q : plane e t x y) :
    HasDerivAt (fun u => composite A f e t x u)
      (-g A B (f t x y) * dy f t x y + dy e t x y) y :=
  ((first_log s a).comp y p.y_at).add q.y_at

theorem plane_xy (s : Solution A B) (a : A (f t x y) ≠ 0)
    (p : plane f t x y) (q : plane e t x y) :
    HasDerivAt (fun u => dx (composite A f e) t x u)
      (-dg A B (f t x y) * dx f t x y * dy f t x y -
        g A B (f t x y) * dy (dx f) t x y + dy (dx e) t x y) y := by
  have h : HasDerivAt (fun u => -g A B (f t x u) * dx f t x u + dx e t x u)
      (-dg A B (f t x y) * dx f t x y * dy f t x y -
        g A B (f t x y) * dy (dx f) t x y + dy (dx e) t x y) y := by
    convert! ((((g_deriv s a).comp y p.y_at).neg.mul p.xy_at).add q.xy_at) using 1
    simp only [Function.comp_apply,Pi.neg_apply]
    ring
  apply h.congr_of_eventuallyEq
  have c := (s.first (f t x y)).continuousAt.comp p.y_at.continuousAt
  filter_upwards [c.eventually_ne a,p.1,q.1] with z b pz qz
  exact (x_chain s (t := t) (x := x) (y := z) b pz qz).deriv

theorem plane_composite (s : Solution A B) (a : A (f t x y) ≠ 0)
    (p : plane f t x y) (q : plane e t x y) : plane (composite A f e) t x y := by
  refine ⟨?_,(plane_y s a p q).differentiableAt,(plane_xy s a p q).differentiableAt⟩
  have c := (s.first (f t x y)).continuousAt.comp p.y_at.continuousAt
  filter_upwards [c.eventually_ne a,p.1,q.1] with z b pz qz
  exact (x_chain s (t := t) (x := x) (y := z) b pz qz).differentiableAt

end AiryMixed
