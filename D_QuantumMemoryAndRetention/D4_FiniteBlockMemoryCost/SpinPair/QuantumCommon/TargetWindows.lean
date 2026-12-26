import QuantumCommon.TargetFactor

/-! Single-entry criteria for all retained windows and all distant pairs of slices. -/
noncomputable section
namespace QuantumCommon

/-- The growth margin is local to the block and the two thresholds. -/
def targetPoint (m : ℕ) (p q c s t u : ℝ) (b : Fin (m/2+1)) (J : ℝ) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧
    let x := targetReach p m b t
    let y := targetReach q m b u
    let k := m-2*b.val
    0 ≤ x → 0 ≤ y →
    x ≤ k ∧ y ≤ k ∧ targetGapReal c s k x y γ ∧ targetGapReal c s k y x γ ∧
      (1+1/(2*γ)) * targetEstimate c s k ⌊x⌋₊ ⌊y⌋₊ ≤ J

/-- Each pair of distant slices has one Gaussian center shared by all blocks. -/
def targetWindows (m : ℕ) (p q c s t w a J δ κ α γ B : ℝ) (R N : ℕ) : Prop :=
  (∀ b, targetPoint m p q c s (t+R) (w+R) b J) ∧
  (∀ b, targetPoint m p q c s (t-a) (w+R) b δ) ∧
    ∀ l < N+1, ∀ j < N+1, R+1 ≤ l ∨ R+1 ≤ j → ∃ z : ℝ,
      ∀ b, targetPoint m p q c s (t+l) (w+j) b
        (κ * Real.exp (α*((l:ℝ)+j)) * sourceGaussian γ B z b)

variable {m N R : ℕ} {p q c s t w a J δ κ α γ B : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1)
    (hp : 0 < spinSlope p) (hq : 0 < spinSlope q)

include hc hs hu hp hq

theorem target_point {b : Fin (m/2+1)} (h : targetPoint m p q c s t w b J) :
    bandFactor m p q c s t w b J := by
  obtain ⟨_,hγ,hh⟩ := h
  exact target_point_factor b hc hs hu hp hq hγ hh

theorem target_windows (h : targetWindows m p q c s t w a J δ κ α γ B R N) :
    bandWindows m p q c s t w a J δ κ α γ B R N := by
  refine ⟨fun b => target_point hc hs hu hp hq (h.1 b),
    fun b => target_point hc hs hu hp hq (h.2.1 b), ?_⟩
  intro l hl j hj hfar
  obtain ⟨z,hz⟩ := h.2.2 l hl j hj hfar
  exact ⟨z, fun b => target_point hc hs hu hp hq (hz b)⟩

end QuantumCommon
