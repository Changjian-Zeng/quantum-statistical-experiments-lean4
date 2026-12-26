import ArcMargins

noncomputable section
namespace ArcDifferential
open Real AngleContact Set RatioSegment GroupDifference
set_option maxHeartbeats 1450000

variable {I : Type} {p : Node} {δ θ B d ε gap k a b w : ℝ}
  {u v : I → ℝ} {K T : Set Parameters}

structure Corners (δ : ℝ) (K T : Set Parameters) (p : Node) (k : ℝ)
    (u v : I → ℝ) (a b d w : ℝ) : Prop where
  source : ‖p.loc p.H a b‖ + p.t < δ
  target : ∀ i, ‖p.loc k (a+u i) (b+v i)‖ + p.t < δ
  shifts : ∀ i, let V := direction p.H k u v i d
                p.params V ei ej ∈ K ∧ p.params ei V ej ∈ K ∧
                p.params ej V ei ∈ K ∧ p.params ei ej V ∈ K
  across : ∀ i j, let V := crossDir u v i j w
                  p.params ei V ej ∈ T ∧ p.params ej V ei ∈ T

theorem Corners.square (o : Corners δ K T p k u v a b d w) (ht : 0 < p.t) :
    ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, Cell δ K T p k u v (a+x) (b+y) d w := by
  intro x hx y hy
  refine ⟨square_near ht o.source hx hy,?_,o.shifts,o.across⟩
  intro i
  rw [add_right_comm a,add_right_comm b]
  exact square_near ht (o.target i) hx hy

structure Scale (δ B ε gap d : ℝ) (p : Node) : Prop where
  size : near δ p
  loss : 1 ≤ d
  spread : ε ≤ δ^2
  unit : p.t ≤ 1
  step : 4*(d*p.t)*p.t ≤ δ
  tail : 32*B*p.q^3*p.t < min 1 (min (δ^2/2) δ)
  gap_le : gap ≤ δ*d*p.t/2

variable [Fintype I] [Nonempty I] {μ : I → ℝ} {m n : ℕ} {R : Fin m → Fin n → ℝ}
  {i : Fin m} {j : Fin n}

def Certified.grid (c : Certified δ θ B K T) (h : Scale δ B ε gap d p) (hw : 0 < w)
    (o : Corners δ K T p k u v a b d w) (s : Samples μ p k u v a b R i j) :
    RatioGrid.Cell μ R i j d w ε gap := by
  have e : Interior p.c p.s p.r := c.win.inside _ (o.shifts (Classical.arbitrary I)).1
  have hp := h.size
  have r : Active p θ := ⟨e,AngleCenter.size_pos e hp.1 hp.2.2.2,hp.1,c.win.low,c.win.high⟩
  exact c.cell hp (zero_lt_one.trans_le h.loss) hw
    (margins r hp c.win.pos c.integer.positive h.loss h.spread h.unit h.step h.tail h.gap_le)
    (o.square hp.1) s

theorem Certified.comparison (c : Certified δ θ B K T) (h : Scale δ B ε gap d p)
    (hw : 0 < w) (o : Corners δ K T p k u v a b d w)
    (s : Samples μ p k u v a b R i j)
    (pos : ∀ l, 0 ≤ μ l) (mass : ∑ l, μ l = 1) (width : w ≤ ε*d) :
    0 < R i j ∧ R i j ≤ exp (-gap) ∧ 0 < mixed R i j :=
  RatioGrid.cell_profile pos mass (zero_lt_one.trans_le h.loss) hw width (c.grid h hw o s)

end ArcDifferential

