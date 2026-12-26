import SaddleMargins

noncomputable section
namespace SaddleResponse
open Real AngleContact Set RatioSegment GroupDifference
open ArcDifferential (direction crossDir Parameters ei ej Samples)
set_option maxHeartbeats 1450000

variable {I : Type} {p : Data} {r : ℝ} {δ θ B d ε gap k a b w : ℝ}
  {u v : I → ℝ} {K T : Set Parameters}

structure Corners (δ : ℝ) (K T : Set Parameters) (p : Data) (r k : ℝ)
    (u v : I → ℝ) (a b d w : ℝ) : Prop where
  source : ‖p.loc p.H a b‖ + p.t < δ
  target : ∀ i, ‖p.loc k (a+u i) (b+v i)‖ + p.t < δ
  shifts : ∀ i, let V := direction p.H k u v i d
                p.params r V ei ej ∈ K ∧ p.params r ei V ej ∈ K ∧
                p.params r ej V ei ∈ K ∧ p.params r ei ej V ∈ K
  across : ∀ i j, let V := crossDir u v i j w
                  p.params r ei V ej ∈ T ∧ p.params r ej V ei ∈ T

theorem Corners.square (o : Corners δ K T p r k u v a b d w) (ht : 0 < p.t) :
    ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, Cell δ K T p r k u v (a+x) (b+y) d w := by
  intro x hx y hy
  refine ⟨square_near ht o.source hx hy,?_,o.shifts,o.across⟩
  intro i
  rw [add_right_comm a,add_right_comm b]
  exact square_near ht (o.target i) hx hy

structure Scale (δ B ε gap d : ℝ) (p : Data) (r : ℝ) : Prop where
  size : Near δ p r
  loss : 1 ≤ d
  spread : ε ≤ δ^2
  unit : 1 ≤ p.H*p.loss^2
  step : 4*d/(p.H*p.loss) ≤ δ
  tail : 32*B*p.loss^3 < min 1 (min (δ^2/2) δ)*p.H
  gap_le : gap ≤ δ*d*p.loss/2

variable [Fintype I] [Nonempty I] {μ : I → ℝ} {m n : ℕ} {R : Fin m → Fin n → ℝ}
  {i : Fin m} {j : Fin n}

def Certified.grid (c : Certified δ θ B K T) (h : Scale δ B ε gap d p r) (hw : 0 < w)
    (o : Corners δ K T p r k u v a b d w) (s : Samples μ (p.node r) k u v a b R i j) :
    RatioGrid.Cell μ R i j d w ε gap := by
  exact c.cell h.size (zero_lt_one.trans_le h.loss) hw
    (margins c.win.pos c.integer.positive h.loss h.spread h.unit h.step h.tail h.gap_le)
    (o.square p.pos) s

theorem Certified.comparison (c : Certified δ θ B K T) (h : Scale δ B ε gap d p r)
    (hw : 0 < w) (o : Corners δ K T p r k u v a b d w)
    (s : Samples μ (p.node r) k u v a b R i j)
    (pos : ∀ l, 0 ≤ μ l) (mass : ∑ l, μ l = 1) (width : w ≤ ε*d) :
    0 < R i j ∧ R i j ≤ exp (-gap) ∧ 0 < mixed R i j :=
  RatioGrid.cell_profile pos mass (zero_lt_one.trans_le h.loss) hw width (c.grid h hw o s)

end SaddleResponse
