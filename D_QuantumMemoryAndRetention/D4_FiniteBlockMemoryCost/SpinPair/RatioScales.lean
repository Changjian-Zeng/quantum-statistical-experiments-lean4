import RatioBounds

noncomputable section
namespace RatioBounds
open Finset Real RatioAverage

variable {D : Type} [Fintype D] {μ : D → ℝ} {L F G H : D → ℝ → ℝ → ℝ}
  {x y α β σ κ K η d p h ρ : ℝ}

theorem amplitude_scale (hd : 0 ≤ d) (hh : 0 < h) (hr : 0 < ρ) (hk : 0 ≤ K)
    (hp : p ≤ η*d) (he : K*η ≤ α) : K*p/(h*ρ) ≤ α*d/(h*ρ) := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (mul_le_mul_of_nonneg_left hp hk).trans
    ((mul_assoc K η d).symm.le.trans (mul_le_mul_of_nonneg_right he hd))

theorem cross_scale (hd : 0 ≤ d) (hh : 0 < h) (hr : 0 < ρ) (α σ : ℝ) :
    min (α^2/2) σ * (d^2/(h^2*ρ^2)+d/(h^2*ρ^3)) ≤
      (α*d/(h*ρ))^2/2 + σ*d/(h^2*ρ^3) := by
  rw [mul_add]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans_eq ?_
    rw [div_pow,mul_pow,mul_pow]
    ring
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
      (mul_div_assoc _ _ _).symm

theorem ratio_scaled_bounds (hw : ∀ i, 0 ≤ μ i) (ht : ∑ i, μ i = 1)
    (hd : 0 ≤ d) (hh : 0 < h) (hr : 0 < ρ) (ha : 0 ≤ α) (hk : 0 ≤ K)
    (hp : p ≤ η*d) (he : K*η ≤ α)
    (hx : ∀ i, HasDerivAt (fun t => L i t y) (F i x y) x)
    (hy : ∀ i, HasDerivAt (L i x) (G i x y) y)
    (hxy : ∀ i, HasDerivAt (F i x) (H i x y) y)
    (hl : ∀ i, κ*d*ρ ≤ L i x y)
    (hf : ∀ i, α*d/(h*ρ) ≤ -F i x y ∧ -F i x y ≤ β*d/(h*ρ))
    (hg : ∀ i, α*d/(h*ρ) ≤ -G i x y ∧ -G i x y ≤ β*d/(h*ρ))
    (hz : ∀ i, σ*d/(h^2*ρ^3) ≤ -H i x y)
    (df : ∀ i j, |F i x y - F j x y| ≤ K*p/(h*ρ))
    (dg : ∀ i j, |G i x y - G j x y| ≤ K*p/(h*ρ)) :
    let R := ratio μ L x y
    let a := α*d/(h*ρ)
    let b := β*d/(h*ρ)
    let c := min (α^2/2) σ * (d^2/(h^2*ρ^2)+d/(h^2*ρ^3))
    R ≤ exp (-(κ*d*ρ)) ∧ 0 < R ∧
    HasDerivAt (fun t => ratio μ L t y) (first μ L F x y) x ∧
    HasDerivAt (ratio μ L x) (first μ L G x y) y ∧
    HasDerivAt (first μ L F x) (cross μ L F G H x y) y ∧
    a * R ≤ first μ L F x y ∧ first μ L F x y ≤ b * R ∧
    a * R ≤ first μ L G x y ∧ first μ L G x y ≤ b * R ∧ c * R ≤ cross μ L F G H x y := by
  have t : 0 < ∑ i, μ i := by rw [ht]; norm_num
  have pos : 0 ≤ α*d/(h*ρ) := by positivity
  obtain ⟨r,dx,dy,dxy,f,g,v,w,z⟩ := ratio_bounds hw t pos (amplitude_scale hd hh hr hk hp he)
    hx hy hxy hf hg hz df dg
  exact ⟨ratio_upper hw ht (fun i _ => hl i),r,dx,dy,dxy,f,g,v,w,
    (mul_le_mul_of_nonneg_right (cross_scale hd hh hr α σ) r.le).trans z⟩

end RatioBounds
