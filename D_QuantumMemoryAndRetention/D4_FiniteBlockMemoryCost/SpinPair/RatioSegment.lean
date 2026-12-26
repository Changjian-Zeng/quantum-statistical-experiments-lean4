import ShiftEnvelope

noncomputable section
namespace RatioSegment
open RatioAverage RatioBounds

variable {D : Type} [Fintype D] {μ : D → ℝ} {L F G H : Field3}
  {h k : ℝ} {u v : D → ℝ} {x y d p ρ κ ξ α β σ τ K η : ℝ}

theorem ratio_segment (hw : ∀ i, 0 ≤ μ i) (ht : ∑ i, μ i = 1)
    (hd : 0 < d) (hp : 0 < p) (hh : 0 < h) (hr : 0 < ρ) (ha : 0 ≤ α) (hk : 0 ≤ K)
    (hs : p ≤ η*d) (he : K*η ≤ α)
    (source : Partials L F G H h x y)
    (target : ∀ i, Partials L F G H k (x+u i) (y+v i))
    (data : SegmentData L F G H h k u v x y d p ρ κ ξ α β σ τ K) :
    let l := shift L h k u v
    let f := shift F h k u v
    let g := shift G h k u v
    let m := shift H h k u v
    let R := ratio μ l x y
    let a := α*d/(h*ρ)
    let b := β*d/(h*ρ)
    let c := min (α^2/2) σ * (d^2/(h^2*ρ^2)+d/(h^2*ρ^3))
    R ≤ Real.exp (-(κ*d*ρ)) ∧ 0 < R ∧
    HasDerivAt (fun t => ratio μ l t y) (first μ l f x y) x ∧
    HasDerivAt (ratio μ l x) (first μ l g x y) y ∧
    HasDerivAt (first μ l f x) (cross μ l f g m x y) y ∧
    a * R ≤ first μ l f x y ∧ first μ l f x y ≤ b * R ∧
    a * R ≤ first μ l g x y ∧ first μ l g x y ≤ b * R ∧ c * R ≤ cross μ l f g m x y := by
  have e := segment_envelope hd data
  have o := segment_oscillation hp data
  have r (i) := shift_partials (u := u) (v := v) i source (target i)
  exact ratio_scaled_bounds (L := shift L h k u v) (F := shift F h k u v)
    (G := shift G h k u v) (H := shift H h k u v) (x := x) (y := y)
    (κ := κ) (σ := σ) (β := β) hw ht hd.le hh hr ha hk hs he
    (fun i => (r i).1) (fun i => (r i).2.1) (fun i => (r i).2.2)
    (fun i => (e i).1.1) (fun i => (e i).2.1) (fun i => (e i).2.2.1)
    (fun i => (e i).2.2.2.1) (fun i j => (o i j).1) (fun i j => (o i j).2)

end RatioSegment
