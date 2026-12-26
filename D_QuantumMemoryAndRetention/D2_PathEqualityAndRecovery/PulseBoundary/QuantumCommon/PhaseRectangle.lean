import QuantumCommon.PhaseRateOrder

noncomputable section
namespace QuantumCommon
open Real

variable {c s a x y X Y : ℝ}

theorem phase_deficit_mono (hc : 0 < c) (hs : 0 < s)
    (hp : (x,y) ∈ phaseRegion c s a)
    (hx : X ≤ x) (hy : Y ≤ y) :
    c*√X ≤ s*√(1-X) ∧ phaseDeficit c s x y ≤ phaseDeficit c s X Y := by
  have h₀ : c*√x ≤ s*√(1-x) := hp.1.2
  have h₁ := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hx) hc.le
  have h₂ := mul_le_mul_of_nonneg_left (sqrt_le_sqrt (sub_le_sub_left hx 1)) hs.le
  exact ⟨h₁.trans (h₀.trans h₂),
    sub_le_sub (pow_le_pow_left₀ (sub_nonneg.mpr h₀) (sub_le_sub h₂ h₁) 2) hy⟩

theorem phase_rectangle (hc : 0 < c) (hs : 0 < s)
    (hp : (x,y) ∈ phaseRegion c s a)
    (hx : X ∈ Set.Icc a x) (hy : Y ∈ Set.Icc a y) :
    (X,Y) ∈ phaseRegion c s a := by
  obtain ⟨h₁,h₂⟩ := phase_deficit_mono hc hs hp hx.2 hy.2
  exact ⟨⟨⟨⟨hx.1,hx.2.trans hp.1.1.1.2⟩,⟨hy.1,hy.2.trans hp.1.1.2.2⟩⟩,h₁⟩,
    le_trans (show 0 ≤ phaseDeficit c s x y from hp.2) h₂⟩

private theorem phase_sqrt_lipschitz (ha : 0 < a) (hx : a ≤ X) (hh : X ≤ x) :
    √x - √X ≤ (x-X)/√a := by
  rw [le_div_iff₀ (sqrt_pos.mpr ha)]
  calc
    _ ≤ (√x - √X)*(√x + √X) :=
      mul_le_mul_of_nonneg_left ((sqrt_le_sqrt hx).trans (le_add_of_nonneg_left
        (sqrt_nonneg _))) (sub_nonneg.mpr (sqrt_le_sqrt hh))
    _ = _ := by rw [mul_comm, ← sq_sub_sq,Real.sq_sqrt (ha.le.trans (hx.trans hh)),Real.sq_sqrt (ha.le.trans hx)]

def phaseLipschitz (c s a : ℝ) := 2*s*(s+c)/√a + 1

theorem phase_deficit_lipschitz (hc : 0 < c) (hs : 0 < s) (ha : 0 < a)
    (hp : (x,y) ∈ phaseRegion c s a)
    (hx : X ∈ Set.Icc a x) (hy : Y ∈ Set.Icc a y) :
    phaseDeficit c s X Y - phaseDeficit c s x y ≤
      phaseLipschitz c s a * ((x-X)+(y-Y)) := by
  have hx' : a ≤ 1-x := by
    have h : x ≤ 1-a := hp.1.1.1.2
    linarith
  have h₁ := phase_sqrt_lipschitz ha hx.1 hx.2
  have h₂ := phase_sqrt_lipschitz ha hx' (sub_le_sub_left hx.2 1)
  rw [show 1-X-(1-x) = x-X by ring] at h₂
  let f (t : ℝ) := s*√(1-t)-c*√t
  have h₃ : f X - f x ≤ (s+c)*((x-X)/√a) := by
    unfold f
    linarith only [mul_le_mul_of_nonneg_left h₁ hc.le,mul_le_mul_of_nonneg_left h₂ hs.le]
  have h₄ (t : ℝ) (ht : 0 < t) : f t ≤ s := by
    have hr : √(1-t) ≤ 1 := sqrt_le_iff.mpr ⟨zero_le_one,by linarith⟩
    exact (sub_le_self _ (by positivity)).trans (mul_le_of_le_one_right hs.le hr)
  have h₅ : f X + f x ≤ 2*s := by
    linarith only [h₄ X (ha.trans_le hx.1),h₄ x (ha.trans_le (hx.1.trans hx.2))]
  have h₆ : 0 ≤ f X + f x := add_nonneg
    (sub_nonneg.mpr (phase_deficit_mono hc hs hp hx.2 hy.2).1) (sub_nonneg.mpr hp.1.2)
  have h₇ := mul_le_mul h₃ h₅ h₆ (mul_nonneg (add_nonneg hs.le hc.le)
    (div_nonneg (sub_nonneg.mpr hx.2) (sqrt_nonneg _)))
  change f X ^ 2 - Y - (f x ^ 2 - y) ≤ _
  unfold phaseLipschitz
  have h₈ := mul_nonneg (by positivity : 0 ≤ 2*s*(s+c)/√a) (sub_nonneg.mpr hy.2)
  simp only [div_eq_mul_inv] at h₇ h₈ ⊢
  linarith only [h₇,h₈,hx.2]

end QuantumCommon
