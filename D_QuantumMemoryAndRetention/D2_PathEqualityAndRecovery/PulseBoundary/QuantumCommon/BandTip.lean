import QuantumCommon.BandMargins

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


open Real

variable {m n N R : ℕ} {p q x y t v z d J δ κ α γ B g : ℝ}

def bandTip (m : ℕ) (p q x y t v g : ℝ) (j : Fin (m/2+1)) (J : ℝ) : Prop :=
  let i := targetReach p m j t
  let k := targetReach q m j v
  0 ≤ i → 0 ≤ k →
    (1+1/(2*g))*targetEstimate x y (m-2*j.val) ⌊i⌋₊ ⌊k⌋₊ ≤ J

theorem band_point (hg : 0 < g) (hm : bandMargin m p q x y t v g)
    {j : Fin (m/2+1)} (h : bandTip m p q x y t v g j J) :
    targetPoint m p q x y t v j J := by
  refine ⟨g,hg,?_⟩
  intro i k l hi hk
  obtain ⟨ha,hb,hc,hd⟩ := hm j hi hk
  exact ⟨ha,hb,hc,hd,h hi hk⟩

def bandTips (m : ℕ) (p q x y t v d J δ κ α γ B g : ℝ) (R N : ℕ) : Prop :=
  (∀ b, bandTip m p q x y (t+R) (v+R) g b J) ∧
  (∀ b, bandTip m p q x y (t-d) (v+R) g b δ) ∧
    ∀ l < N+1, ∀ j < N+1, R+1 ≤ l ∨ R+1 ≤ j → ∃ r : ℝ,
      ∀ b, bandTip m p q x y (t+l) (v+j) g b
        (κ * exp (α*((l:ℝ)+j)) * sourceGaussian γ B r b)

theorem band_tips (hg : 0 < g) (hd : 0 ≤ d) (hR : R ≤ N) (ht : t ≤ z) (hv : v ≤ z)
    (hm : ∀ u ≤ z+N, ∀ w ≤ z+N, bandMargin m p q x y u w g)
    (h : bandTips m p q x y t v d J δ κ α γ B g R N) :
    targetWindows m p q x y t v d J δ κ α γ B R N := by
  have h₁ := add_le_add ht (Nat.cast_le.mpr hR : (R:ℝ) ≤ N)
  have h₂ := add_le_add hv (Nat.cast_le.mpr hR : (R:ℝ) ≤ N)
  refine ⟨fun b => band_point hg (hm _ h₁ _ h₂) (h.1 b),
    fun b => band_point hg (hm _ (by linarith) _ h₂) (h.2.1 b),?_⟩
  intro l hl j hj hfar
  obtain ⟨r,hr⟩ := h.2.2 l hl j hj hfar
  exact ⟨r,fun b => band_point hg
    (hm _ (add_le_add ht (Nat.cast_le.mpr (Nat.le_of_lt_succ hl)))
      _ (add_le_add hv (Nat.cast_le.mpr (Nat.le_of_lt_succ hj)))) (hr b)⟩

end QuantumCommon
