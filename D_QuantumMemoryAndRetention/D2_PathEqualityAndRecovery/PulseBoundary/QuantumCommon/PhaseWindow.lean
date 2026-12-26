import QuantumCommon.PhaseNear
import QuantumCommon.PhaseShift

noncomputable section
namespace QuantumCommon
open Real

def phaseDistance (c s : ℝ) (h : ℕ) (x y : ℝ) (i j : ℕ) : ℝ :=
  √(phaseDeficit c s x y) * ((h*x-i)+(h*y-j))

theorem phase_window_uniform {c s a B : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1) (ha : 0 < a) (hB : 0 ≤ B) :
    ∃ L U M k : ℝ, 0 < L ∧ 0 < U ∧ 0 < M ∧ 0 < k ∧
      ∀ h : ℕ, 0 < h → ∀ x y : ℝ, (x,y) ∈ phaseRegion c s a → 0 < phaseDeficit c s x y →
      ∀ i j : ℕ, (i:ℝ)/h ∈ Set.Icc a x → (j:ℝ)/h ∈ Set.Icc a y →
      |spinEntry c s h i j| ≤ U * exp (-(k*phaseDistance c s h x y i j)) * phaseScale c s h x y ∧
      (M ≤ h * (√(phaseDeficit c s x y))^3 → phaseDistance c s h x y i j ≤ B →
        L * phaseScale c s h x y ≤ spinEntry c s h i j) := by
  obtain ⟨L,U,M,hL,hU,_,hE⟩ := phase_uniform hc hs hu ha
  obtain ⟨k,u,hk,hu',hf⟩ := phase_shift_uniform hc hs hu ha
  have hK : 0 < phaseLipschitz c s a := by unfold phaseLipschitz; positivity
  let A := √(1 + phaseLipschitz c s a * B)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨L*(exp (-(u*A*B)) / √A), U, max 1 M, k, by positivity,hU,
    lt_max_of_lt_left one_pos,hk,fun h hh x y hp hd i j hi hj => ?_⟩
  let X := (i:ℝ)/h
  let Y := (j:ℝ)/h
  let t := (x-X)+(y-Y)
  have ht : 0 ≤ t := add_nonneg (sub_nonneg.mpr hi.2) (sub_nonneg.mpr hj.2)
  have hhp : 0 < (h:ℝ) := by positivity
  have hb : phaseDistance c s h x y i j = h*√(phaseDeficit c s x y)*t := by
    unfold phaseDistance t X Y
    field_simp
  have hD := (phase_deficit_mono hc hs hp hi.2 hj.2).2
  obtain ⟨h₁,h₂⟩ := hE h i j hh (phase_rectangle hc hs hp hi hj) (hd.trans_le hD)
  obtain ⟨h₃,h₄⟩ := hf x y X Y hp hd hi hj
  rw [hb]
  constructor
  · rw [mul_assoc]
    exact h₁.trans (mul_le_mul_of_nonneg_left (phase_far_scale hhp hd hD h₃) hU.le)
  · intro hm hdist
    have h₅ : √(phaseDeficit c s X Y) ≤ A*√(phaseDeficit c s x y) :=
      phase_near_ratio hhp hd hK.le hB (phase_deficit_lipschitz hc hs ha hp hi hj)
        ((le_max_left _ _).trans hm) hdist
    have h₆ := phase_near_exponent hhp hu'.le hA.le ht h₅ h₄ hdist
    have h₇ := phase_near_scale hhp (hd.trans_le hD) hA h₅ h₆
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₇ hL.le).trans (h₂ (((le_max_right _ _).trans hm).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt hD) 3) hhp.le)))

end QuantumCommon
