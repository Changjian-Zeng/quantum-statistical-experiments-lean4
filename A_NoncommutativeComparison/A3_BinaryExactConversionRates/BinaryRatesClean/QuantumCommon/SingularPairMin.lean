import QuantumCommon.Weight

/-! The minimum of a product of nonnegative functions with common
parameter. A zero minimum must force a zero function on the interval
for the equality criterion, but not for the lower bound. -/
namespace QuantumCommon

theorem pair_min_floor {f g : ℝ → ℝ} {x y z : ℝ}
    (hf : ∀ s ∈ Set.Icc (0:ℝ) 1, 0 ≤ f s)
    (hg : ∀ s ∈ Set.Icc (0:ℝ) 1, 0 ≤ g s)
    (hx : IsLeast (f '' Set.Icc 0 1) x)
    (hy : IsLeast (g '' Set.Icc 0 1) y)
    (hz : IsLeast ((fun s => f s * g s) '' Set.Icc 0 1) z) : x*y ≤ z := by
  obtain ⟨s,hs,hsz⟩ := hz.1
  obtain ⟨r,hr,hrx⟩ := hx.1
  have hnx : 0 ≤ x := (hf r hr).trans_eq hrx
  have hu : x ≤ f s := hx.2 ⟨s,hs,rfl⟩
  have hv : y ≤ g s := hy.2 ⟨s,hs,rfl⟩
  exact ((mul_le_mul_of_nonneg_left hv hnx).trans
    (mul_le_mul_of_nonneg_right hu (hg s hs))).trans_eq hsz

theorem pair_min_product {f g : ℝ → ℝ} {x y z : ℝ}
    (hf : ∀ s ∈ Set.Icc (0:ℝ) 1, 0 ≤ f s)
    (hg : ∀ s ∈ Set.Icc (0:ℝ) 1, 0 ≤ g s)
    (hx : IsLeast (f '' Set.Icc 0 1) x)
    (hy : IsLeast (g '' Set.Icc 0 1) y)
    (hz : IsLeast ((fun s => f s * g s) '' Set.Icc 0 1) z)
    (hx0 : x = 0 → ∀ s ∈ Set.Icc (0:ℝ) 1, f s = 0)
    (hy0 : y = 0 → ∀ s ∈ Set.Icc (0:ℝ) 1, g s = 0) :
    x*y ≤ z ∧ (z = x*y ↔ ∃ s ∈ Set.Icc (0:ℝ) 1, f s = x ∧ g s = y) := by
  have hl := pair_min_floor hf hg hx hy hz
  refine ⟨hl, ?_, ?_⟩
  · intro zeq
    obtain ⟨r,hr,hrx⟩ := hx.1
    obtain ⟨t,ht,hty⟩ := hy.1
    have hnx : 0 ≤ x := (hf r hr).trans_eq hrx
    have hny : 0 ≤ y := (hg t ht).trans_eq hty
    rcases hnx.eq_or_lt with ex | px
    · exact ⟨t,ht,(hx0 ex.symm t ht).trans ex,hty⟩
    rcases hny.eq_or_lt with ey | py
    · exact ⟨r,hr,hrx,(hy0 ey.symm r hr).trans ey⟩
    obtain ⟨s,hs,hsz⟩ := hz.1
    have he : f s * g s = x*y := hsz.trans zeq
    have hu : x ≤ f s := hx.2 ⟨s,hs,rfl⟩
    have hv : y ≤ g s := hy.2 ⟨s,hs,rfl⟩
    refine ⟨s,hs,le_antisymm ?_ hu,le_antisymm ?_ hv⟩
    · apply le_of_not_gt
      intro h
      exact (mul_lt_mul_of_pos_right h py).not_ge
        ((mul_le_mul_of_nonneg_left hv (hf s hs)).trans_eq he)
    · apply le_of_not_gt
      intro h
      exact (mul_lt_mul_of_pos_left h px).not_ge
        ((mul_le_mul_of_nonneg_right hu (hg s hs)).trans_eq he)
  · rintro ⟨s,hs,hsx,hsy⟩
    exact le_antisymm (hz.2 ⟨s,hs,congrArg₂ (· * ·) hsx hsy⟩) hl

end QuantumCommon
