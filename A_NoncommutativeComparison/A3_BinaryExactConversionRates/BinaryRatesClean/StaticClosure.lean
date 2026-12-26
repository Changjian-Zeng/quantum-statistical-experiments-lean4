import StaticDistance
import WeightTransfer

noncomputable section

namespace SphereMoments

open Matrix CircleLimits MeasureTheory Filter Topology

variable {D : Type} [Fintype D]

def WeightClose (B A : (D → ℂ) → ℝ) (m : ℕ) (r : ℝ) : Prop :=
  ∀ z, star z ⬝ᵥ z = 1 →
    (B z ^ m)⁻¹ ≤ r * (A z ^ m)⁻¹ ∧ (A z ^ m)⁻¹ ≤ r * (B z ^ m)⁻¹

theorem static_closure [DecidableEq D] [Nonempty D] {B : (D → ℂ) → ℝ}
    {x : D → ℂ} {m : ℕ} (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (u : star x ⬝ᵥ x = 1) (hm : 0 < m)
    (h : ∀ r : ℝ, 1 < r → ∃ A : (D → ℂ) → ℝ, Continuous A ∧
      (∀ z, star z ⬝ᵥ z = 1 → 0 < A z) ∧ WeightClose B A m r ∧ StaticBound A x m) :
    StaticBound B x m := by
  apply static_approx b p u hm
  intro j hj ε he
  let R := ∫ z, bendValue B x m j z ∂directions D
  have ti : Tendsto (fun r : ℝ => r * (r * R)) (𝓝[>] 1) (𝓝 (1 * (1 * R))) :=
    (show Continuous (fun r : ℝ => r * (r * R)) by fun_prop).continuousWithinAt
  rw [one_mul, one_mul] at ti
  have small := ti.eventually (gt_mem_nhds (lt_add_of_pos_right R he))
  have right : ∀ᶠ r : ℝ in 𝓝[>] 1, 1 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, bound⟩ := (right.and small).exists
  obtain ⟨A, a, q, c, s⟩ := h r hr
  obtain ⟨k, hk, d⟩ := (static_distance a q x m).mp s j hj
  refine ⟨k, hk, ?_⟩
  have pos := zero_le_one.trans (show 1 ≤ r from le_of_lt hr)
  have l := mass_transfer b p a q m (fun z v => (c z v).1) (driftEval x m j - wordEval m k)
  have g := bend_transfer a q b p m (fun z v => (c z v).2) u j
  exact (l.trans (mul_le_mul_of_nonneg_left (d.trans g) pos)).trans (le_of_lt bound)

end SphereMoments

#print axioms SphereMoments.WeightClose
#print axioms SphereMoments.static_closure
