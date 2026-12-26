import QuantumCommon.TargetPoint
import QuantumCommon.BandWindow

/-! A single-corner criterion for the three angular tests. -/
noncomputable section
namespace QuantumCommon
open Real

variable {m : ℕ} {p q c s t u γ J : ℝ} (b : Fin (m/2+1))

theorem target_point_factor (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1)
    (hp : 0 < spinSlope p) (hq : 0 < spinSlope q) (hγ : 0 < γ)
    (h : let x := targetReach p m b t
         let y := targetReach q m b u
         let k := m-2*b.val
         0 ≤ x → 0 ≤ y →
         x ≤ k ∧ y ≤ k ∧ targetGapReal c s k x y γ ∧ targetGapReal c s k y x γ ∧
           (1+1/(2*γ)) * targetEstimate c s k ⌊x⌋₊ ⌊y⌋₊ ≤ J) :
    bandFactor m p q c s t u b J := by
  unfold bandFactor
  by_cases he : targetReach p m b t < 0 ∨ targetReach q m b u < 0
  · rw [target_reach_empty b c s hp hq he]
    exact sq_nonneg _
  push Not at he
  obtain ⟨hx,hy,h₁,h₂,ha⟩ := h he.1 he.2
  have hi : ⌊targetReach p m b t⌋₊ ≤ m-2*b.val :=
    Nat.cast_le.mp ((Nat.floor_le he.1).trans hx)
  have hj : ⌊targetReach q m b u⌋₊ ≤ m-2*b.val :=
    Nat.cast_le.mp ((Nat.floor_le he.2).trans hy)
  have hv := target_estimate hc hs hu hi hj hγ
    (target_gap_round hc hs hu he.1 he.2 hx hγ h₁)
  refine (target_floor_mass b hc hs hu hp hq hγ hx hy h₁ h₂).trans ?_
  rw [← sq_abs, abs_mul, abs_of_pos (by positivity : 0 < 1+1/(2*γ))]
  exact pow_le_pow_left₀ (by positivity)
    ((mul_le_mul_of_nonneg_left hv (by positivity)).trans ha) 2

end QuantumCommon
