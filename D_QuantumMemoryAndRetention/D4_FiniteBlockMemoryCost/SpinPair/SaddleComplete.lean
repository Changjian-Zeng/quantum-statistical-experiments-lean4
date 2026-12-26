import SaddleCorrection

noncomputable section
namespace SaddleResponse
open Real Filter Topology AngleContact MeasureTheory
open ArcDifferential (Coord Path D field Arc)
set_option maxHeartbeats 1800000

variable {p : Data} {θ : ℝ} {x : Coord}

structure Active (p : Data) (θ : ℝ) : Prop where
  inside : Interior p.c p.s p.R
  size : 0 < p.H
  scale : 0 < p.t
  low : 0 < θ
  high : θ < π/2

def Data.regular (p : Data) (θ : ℝ) (x : Coord) : Prop :=
  field p.base p.line p.t θ [] x ≠ 0 ∧ p.correction.domain x

theorem Active.arc (h : Active p θ) : Arc p.base p.line θ :=
  p.arc h.low h.high

theorem Active.near (h : Active p θ) (hp : p.regular θ x) (d : Coord) :
    ∀ᶠ a : ℝ in 𝓝 0, p.regular θ (x+a • d) :=
  (h.arc.near hp.1 d).and (p.correction.stable hp.2 d)

theorem Active.first (h : Active p θ) (hp : p.regular θ x) (d : Coord) :
    HasDerivAt (fun a : ℝ => p.full θ (x+a • d))
      (D (p.logArc θ) d x + p.correction.one d x) 0 := by
  have m := h.arc.first hp.1 d
  have e : D (p.logArc θ) d x = _ := m.deriv
  rw [e]
  exact (m.add (p.correction.dx hp.2 d)).congr_of_eventuallyEq
    ((h.near hp d).mono fun _ k => Data.full_eq h.inside h.size h.scale _ k.1)

theorem Active.second (h : Active p θ) (hp : p.regular θ x) (d e : Coord) :
    HasDerivAt (fun a : ℝ => D (p.full θ) d (x+a • e))
      (D (D (p.logArc θ) d) e x + p.correction.two d e x) 0 := by
  have m := h.arc.second hp.1 d e
  have k : D (D (p.logArc θ) d) e x = _ := m.deriv
  rw [k]
  exact (m.add (p.correction.dy hp.2 d e)).congr_of_eventuallyEq
    ((h.near hp e).mono fun _ k => (h.first k d).deriv)

theorem Active.third (h : Active p θ) (hp : p.regular θ x) (d e f : Coord) :
    HasDerivAt (fun a : ℝ => D (D (p.full θ) d) e (x+a • f))
      (D (D (D (p.logArc θ) d) e) f x + p.correction.three d e f x) 0 := by
  have m := h.arc.third hp.1 d e f
  have k : D (D (D (p.logArc θ) d) e) f x = _ := m.deriv
  rw [k]
  exact (m.add (p.correction.dz hp.2 d e f)).congr_of_eventuallyEq
    ((h.near hp f).mono fun _ k => (h.second k d e).deriv)


theorem gaussian_pos : 0 < (gaussian 0 0).re := by
  have j (v : ℝ) : monomial 0 v * Complex.exp (normal 0 v) =
      ((exp (-(1/2:ℝ)*v^2):ℝ):ℂ) := by
    simp only [monomial,pow_zero,one_mul,normal,zero_mul,Complex.ofReal_zero,add_zero,
      Complex.ofReal_exp]
    congr 2
    ring
  unfold gaussian
  simp_rw [j]
  rw [integral_complex_ofReal,integral_gaussian]
  rw [Complex.ofReal_re]
  positivity


variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {P : ι → Data} {C S R L : ℝ}

omit [l.IsCountablyGenerated] in
theorem Contact.active (g : Contact l P C S R θ L) (n : ι) : Active (P n) θ :=
  ⟨(P n).inside,(P n).large,(P n).pos,g.shape.cut,g.small⟩

theorem Contact.regular (g : Contact l P C S R θ L) :
    ∀ᶠ n in l, (P n).regular θ 0 ∧ 0 < (P n).model θ 0 := by
  have a := Complex.continuous_re.continuousAt.tendsto.comp (g.shape.moment 0)
  filter_upwards [a.eventually_const_lt gaussian_pos,g.correction.valid] with n h k
  simp only [Function.comp_apply,← Data.empty,Data.mixed_eq _ g.shape.cut g.small,
    Complex.ofReal_re] at h
  have j := pos_of_mul_pos_right h (by positivity : 0 ≤ 2*π)
  refine ⟨⟨j.ne',k⟩,?_⟩
  rw [Data.factorization (P n).inside (P n).pos]
  exact mul_pos (exp_pos _) (mul_pos (mul_pos (exp_pos _) (P n).pos) j)

theorem Contact.full_limits (g : Contact l P C S R θ L) (d e f : Path l) :
    Tendsto (fun n => D ((P n).full θ) (d.vec n) 0 * (P n).mass) l
      (𝓝 (-d.limit C S R / (2*q C S R))) ∧
    Tendsto (fun n => D (D ((P n).full θ) (d.vec n)) (e.vec n) 0) l
      (𝓝 (-(d.limit C S R * e.limit C S R))) ∧
    Tendsto (fun n => D (D (D ((P n).full θ) (d.vec n)) (e.vec n)) (f.vec n) 0 /
      (P n).mass) l (𝓝 (d.limit C S R * e.limit C S R * f.limit C S R * (2*q C S R))) := by
  have v := g.correction
  refine ⟨?_,?_,?_⟩
  · have u := ((g.first d).mul g.shape.scale).add (v.one d)
    rw [zero_mul,zero_add] at u
    apply u.congr'
    filter_upwards [g.regular] with n hn
    have m : D ((P n).full θ) (d.vec n) 0 = _ := ((g.active n).first hn.1 (d.vec n)).deriv
    rw [m,add_mul]
  · have u := (g.second d e).add (v.two d e)
    rw [add_zero] at u
    apply u.congr'
    filter_upwards [g.regular] with n hn
    exact ((g.active n).second hn.1 (d.vec n) (e.vec n)).deriv.symm
  have u := (g.third d e f).add (v.three d e f)
  rw [add_zero] at u
  apply u.congr'
  filter_upwards [g.regular] with n hn
  have m : D (D (D ((P n).full θ) (d.vec n)) (e.vec n)) (f.vec n) 0 = _ :=
    ((g.active n).third hn.1 (d.vec n) (e.vec n) (f.vec n)).deriv
  rw [m,add_div]

end SaddleResponse

