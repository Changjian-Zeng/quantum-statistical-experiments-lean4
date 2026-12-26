import GridCorners
import RatioSegment

noncomputable section
namespace RatioGrid
open RatioSegment RatioAverage GroupDifference

variable {D : Type} [Fintype D] {m n : ℕ} {μ : D → ℝ}
  {R : Fin m → Fin n → ℝ} {i : Fin m} {j : Fin n} {d p ε k : ℝ}

structure Cell (μ : D → ℝ) (R : Fin m → Fin n → ℝ) (i : Fin m) (j : Fin n)
    (d p ε k : ℝ) where
  L : Field3
  F : Field3
  G : Field3
  H : Field3
  u : D → ℝ
  v : D → ℝ
  h : ℝ
  t : ℝ
  ρ : ℝ
  κ : ℝ
  ξ : ℝ
  α : ℝ
  β : ℝ
  σ : ℝ
  τ : ℝ
  K : ℝ
  δ : ℝ
  scale : 0 < h
  radius : 0 < ρ
  lower : 0 ≤ α
  upper : 0 ≤ β
  movement : 0 ≤ K
  spread : K*ε ≤ α
  tolerance : 0 ≤ δ
  small : δ ≤ 1/4
  step : β*d/(h*ρ) ≤ 1/4
  edge : 16*δ < α*d/(h*ρ)
  interior : 32*δ < min (α^2/2) σ * (d^2/(h^2*ρ^2)+d/(h^2*ρ^3))
  separation : k + 2*δ ≤ κ*d*ρ
  source : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, Partials L F G H h x y
  target : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
    ∀ l, Partials L F G H t (x+u l) (y+v l)
  segment : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
    SegmentData L F G H h t u v x y d p ρ κ ξ α β σ τ K
  vertices : Vertices μ (shift L h t u v) δ R i j

theorem cell_control (hw : ∀ l, 0 ≤ μ l) (mass : ∑ l, μ l = 1)
    (hd : 0 < d) (hp : 0 < p) (hs : p ≤ ε*d) (w : Cell μ R i j d p ε k) :
    let l := shift w.L w.h w.t w.u w.v
    let f := shift w.F w.h w.t w.u w.v
    let g := shift w.G w.h w.t w.u w.v
    let m := shift w.H w.h w.t w.u w.v
    RatioSquare.Control (ratio μ l) (first μ l f) (first μ l g) (cross μ l f g m)
      (w.α*d/(w.h*w.ρ)) (w.β*d/(w.h*w.ρ))
      (min (w.α^2/2) w.σ * (d^2/(w.h^2*w.ρ^2)+d/(w.h^2*w.ρ^3))) := by
  intro l f g m x hx y hy
  exact (ratio_segment hw mass hd hp w.scale w.radius w.lower w.movement hs w.spread
    (w.source x hx y hy) (w.target x hx y hy) (w.segment x hx y hy)).2

theorem cell_profile (hw : ∀ l, 0 ≤ μ l) (mass : ∑ l, μ l = 1)
    (hd : 0 < d) (hp : 0 < p) (hs : p ≤ ε*d) (w : Cell μ R i j d p ε k) :
    0 < R i j ∧ R i j ≤ Real.exp (-k) ∧ 0 < mixed R i j := by
  have b := div_nonneg (mul_nonneg w.upper hd.le) (mul_nonneg w.scale.le w.radius.le)
  refine padded_corners hw mass w.tolerance w.small b w.step w.edge w.interior
    (cell_control hw mass hd hp hs w) ?_ w.vertices
  intro l _
  have e : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  exact w.separation.trans (segment_envelope hd (w.segment 1 e 1 e) l).1.1

theorem grid_profile (hw : ∀ l, 0 ≤ μ l) (mass : ∑ l, μ l = 1)
    (hd : 0 < d) (hp : 0 < p) (hs : p ≤ ε*d) {gap : Fin m → Fin n → ℝ}
    (grid : ∀ i j, Cell μ R i j d p ε (gap i j)) :
    (∀ i j, 0 < R i j) ∧ (∀ i j, R i j ≤ Real.exp (-(gap i j))) ∧
    (∀ i j, 0 < mixed R i j) := by
  have h i j := cell_profile hw mass hd hp hs (grid i j)
  exact ⟨fun i j => (h i j).1, fun i j => (h i j).2.1, fun i j => (h i j).2.2⟩

end RatioGrid