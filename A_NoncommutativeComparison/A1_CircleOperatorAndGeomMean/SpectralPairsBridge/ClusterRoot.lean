import AnalyticLift
noncomputable section
namespace SpectralPairs
open Filter Topology

def smallEquation (a b d e : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  (w.1, w.2 + w.1 * ((e - (a + w.1*b - w.1*w.2)*w.2)*w.2) / d)

theorem smallSolution (a b d e g : ℝ) (hd : 0 < d) :
    ∃ z : ℝ → ℝ, AnalyticAt ℝ z 0 ∧ z 0 = g/d ∧ ∀ᶠ t in 𝓝 (0:ℝ),
      (d + t*e - t*(a+t*b - t*z t)*z t)*z t = g := by
  have k : AnalyticAt ℝ (fun w : ℝ × ℝ => w) (0,g/d) := analyticAt_id
  have x := left_part k
  have y := right_part k
  have H : AnalyticAt ℝ (smallEquation a b d e) (0,g/d) :=
    x.prod (y.add ((x.mul ((analyticAt_const.sub
      (((analyticAt_const.add (x.mul analyticAt_const)).sub (x.mul y)).mul y)).mul y)).div_const))
  obtain ⟨r,hr,ho,hgerm⟩ := cluster_inverse_lift H (fun _ => rfl) (fun v => by simp [smallEquation])
  let i := fun t : ℝ => (t,g/d)
  have ki : AnalyticAt ℝ i 0 := analyticAt_id.prod analyticAt_const
  refine ⟨fun t => (r (i t)).2, right_part (hr.comp (f := i) ki),
    congrArg Prod.snd ho, ?_⟩
  filter_upwards [ki.continuousAt.eventually hgerm] with t eq
  have f : (r (i t)).1 = t := congrArg Prod.fst eq
  have v := congrArg Prod.snd eq
  simp only [smallEquation, f, show (i t).2 = g/d from rfl] at v
  field_simp [hd.ne'] at v
  linear_combination v

theorem smallest_root {x y z u t a d g : ℝ}
    (px : 0 < x) (py : 0 < y) (pz : 0 < z) (pt : 0 < t)
    (le : y ≤ x) (ls : t*z ≤ y)
    (tr : x+y+t*z = a) (sc : x*y+t*(x+y)*z = d) (dt : x*y*z = g)
    (eq : (d - t*(a-t*u)*u)*u = g) (bound : 3*a*(t*u) < d) : z = u := by
  have e : (x-t*u)*(y-t*u)*(z-u) = 0 := by
    rw [← tr,← sc,← dt] at eq
    linear_combination -eq
  have l : t*u < y := by
    by_contra! p
    have q : d ≤ 3*a*(t*u) := by
      have m : x ≤ a := by rw [← tr]; nlinarith
      calc
        d = x*y + x*(t*z) + y*(t*z) := by rw [← sc];ring
        _ ≤ x*y+x*y+x*y := by gcongr
        _ = 3*x*y := by ring
        _ ≤ 3*a*(t*u) := by have pa := px.trans_le m; gcongr
    exact (not_le.mpr bound) q
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr (l.trans_le le).ne') (sub_ne_zero.mpr l.ne')))

end SpectralPairs