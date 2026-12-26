import RatioRates

noncomputable section
namespace RatioBounds
open Finset Real RatioAverage

variable {D : Type} [Fintype D] {μ : D → ℝ} {L F G H : D → ℝ → ℝ → ℝ}
  {x y a b s u : ℝ}

theorem first_bounds (hw : ∀ i, 0 ≤ μ i) (hp : 0 < ∑ i, μ i)
    (hf : ∀ i, 0 < μ i → a ≤ -F i x y ∧ -F i x y ≤ b) (L : D → ℝ → ℝ → ℝ) :
    a * ratio μ L x y ≤ first μ L F x y ∧ first μ L F x y ≤ b * ratio μ L x y := by
  have p := (ratio_pos hw hp L x y).le
  obtain ⟨h,k⟩ := negative_mean_bounds hw hp (slice L x y) (slice F x y) hf
  rw [first,mul_comm (ratio μ L x y)]
  exact ⟨mul_le_mul_of_nonneg_right h p,mul_le_mul_of_nonneg_right k p⟩

theorem ratio_bounds_supported (hw : ∀ i, 0 ≤ μ i) (hp : 0 < ∑ i, μ i)
    (ha : 0 ≤ a) (hu : u ≤ a)
    (hx : ∀ i, HasDerivAt (fun t => L i t y) (F i x y) x)
    (hy : ∀ i, HasDerivAt (L i x) (G i x y) y)
    (hxy : ∀ i, HasDerivAt (F i x) (H i x y) y)
    (hf : ∀ i, 0 < μ i → a ≤ -F i x y ∧ -F i x y ≤ b)
    (hg : ∀ i, 0 < μ i → a ≤ -G i x y ∧ -G i x y ≤ b)
    (hh : ∀ i, 0 < μ i → s ≤ -H i x y)
    (df : ∀ i j, 0 < μ i → 0 < μ j → |F i x y - F j x y| ≤ u)
    (dg : ∀ i j, 0 < μ i → 0 < μ j → |G i x y - G j x y| ≤ u) :
    0 < ratio μ L x y ∧
    HasDerivAt (fun t => ratio μ L t y) (first μ L F x y) x ∧
    HasDerivAt (ratio μ L x) (first μ L G x y) y ∧
    HasDerivAt (first μ L F x) (cross μ L F G H x y) y ∧
    a * ratio μ L x y ≤ first μ L F x y ∧ first μ L F x y ≤ b * ratio μ L x y ∧
    a * ratio μ L x y ≤ first μ L G x y ∧ first μ L G x y ≤ b * ratio μ L x y ∧
    (a^2/2+s) * ratio μ L x y ≤ cross μ L F G H x y := by
  have p := ratio_pos hw hp L x y
  obtain ⟨dx,dy,dxy⟩ := ratio_derivatives hw hp hx hy hxy
  obtain ⟨r,t⟩ := first_bounds hw hp hf L
  obtain ⟨f,g⟩ := first_bounds hw hp hg L
  refine ⟨p,dx,dy,dxy,r,t,f,g,?_⟩
  rw [cross,mul_comm (ratio μ L x y)]
  exact mul_le_mul_of_nonneg_right (rate_lower hw hp (slice L x y) (slice F x y)
    (slice G x y) (slice H x y) ha hu (fun i h => (hf i h).1)
    (fun i h => (hg i h).1) hh df dg) p.le

theorem ratio_bounds (hw : ∀ i, 0 ≤ μ i) (hp : 0 < ∑ i, μ i)
    (ha : 0 ≤ a) (hu : u ≤ a)
    (hx : ∀ i, HasDerivAt (fun t => L i t y) (F i x y) x)
    (hy : ∀ i, HasDerivAt (L i x) (G i x y) y)
    (hxy : ∀ i, HasDerivAt (F i x) (H i x y) y)
    (hf : ∀ i, a ≤ -F i x y ∧ -F i x y ≤ b)
    (hg : ∀ i, a ≤ -G i x y ∧ -G i x y ≤ b)
    (hh : ∀ i, s ≤ -H i x y)
    (df : ∀ i j, |F i x y - F j x y| ≤ u)
    (dg : ∀ i j, |G i x y - G j x y| ≤ u) :
    0 < ratio μ L x y ∧
    HasDerivAt (fun t => ratio μ L t y) (first μ L F x y) x ∧
    HasDerivAt (ratio μ L x) (first μ L G x y) y ∧
    HasDerivAt (first μ L F x) (cross μ L F G H x y) y ∧
    a * ratio μ L x y ≤ first μ L F x y ∧ first μ L F x y ≤ b * ratio μ L x y ∧
    a * ratio μ L x y ≤ first μ L G x y ∧ first μ L G x y ≤ b * ratio μ L x y ∧
    (a^2/2+s) * ratio μ L x y ≤ cross μ L F G H x y :=
  ratio_bounds_supported hw hp ha hu hx hy hxy (fun i _ => hf i) (fun i _ => hg i)
    (fun i _ => hh i) (fun i j _ _ => df i j) (fun i j _ _ => dg i j)

end RatioBounds
