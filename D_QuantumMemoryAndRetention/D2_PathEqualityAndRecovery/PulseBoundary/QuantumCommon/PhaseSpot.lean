import QuantumCommon.PhaseEnergy
import QuantumCommon.BandSpot

noncomputable section
namespace QuantumCommon
open Real

variable {a c s B β γ L : ℝ}

theorem phase_scale_near (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1) (ha : 0 < a) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 0 < h → ∀ x y : ℝ,
      (x,y) ∈ phaseRegion c s a → 0 < phaseDeficit c s x y →
      1 ≤ h * (√(phaseDeficit c s x y))^3 →
      ∀ i j : ℕ, (i:ℝ)/h ∈ Set.Icc a x → (j:ℝ)/h ∈ Set.Icc a y →
      phaseDistance c s h x y i j ≤ B →
      C * phaseScale c s h x y ≤ phaseScale c s h ((i:ℝ)/h) ((j:ℝ)/h) := by
  obtain ⟨_,u,_,hu',hf⟩ := phase_shift_uniform hc hs hu ha
  have hK : 0 < phaseLipschitz c s a := by unfold phaseLipschitz; positivity
  let A := √(1 + phaseLipschitz c s a * B)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨exp (-(u*A*B)) / √A,by positivity,fun h hh x y hp hd hm i j hi hj hb => ?_⟩
  let X := (i:ℝ)/h
  let Y := (j:ℝ)/h
  let t := (x-X)+(y-Y)
  have ht : 0 ≤ t := add_nonneg (sub_nonneg.mpr hi.2) (sub_nonneg.mpr hj.2)
  have hhp : 0 < (h:ℝ) := by positivity
  have hdist : h*√(phaseDeficit c s x y)*t ≤ B := by
    refine le_trans (le_of_eq ?_) hb
    unfold phaseDistance t X Y
    field_simp
  have hD := (phase_deficit_mono hc hs hp hi.2 hj.2).2
  have h₅ : √(phaseDeficit c s X Y) ≤ A*√(phaseDeficit c s x y) :=
    phase_near_ratio hhp hd hK.le hB (phase_deficit_lipschitz hc hs ha hp hi hj) hm hdist
  have h₆ := phase_near_exponent hhp hu'.le hA.le ht h₅ (hf x y X Y hp hd hi hj).2 hdist
  exact phase_near_scale hhp (hd.trans_le hD) hA h₅ h₆

theorem phase_top_spot (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1) (ha : 0 < a)
    (hb : 0 < β) (hg : 0 < γ) (hB : 0 ≤ B) (hL : 0 < L) (M : ℝ) :
    ∃ L' M' : ℝ, 0 < L' ∧ 0 < M' ∧
    ∀ {w D A E F K t u : ℝ} {h i j : ℕ}, 0 ≤ w →
    phaseTop c s a β γ B M' L' h E F w K t u D A →
    E + β*(i:ℝ) ∈ Set.Icc (t-K*w) t → F + γ*(j:ℝ) ∈ Set.Icc (u-K*w) u →
    bandSpot c s a L M w D A h i j := by
  obtain ⟨C,hC,hnear⟩ := phase_scale_near hc hs hu ha
    (by positivity : 0 ≤ B/β + B/γ)
  refine ⟨L*C,max (max 1 M) (max ((B/β)/a) ((B/γ)/a)), by positivity,
    lt_max_of_lt_left (lt_max_of_lt_left one_pos), ?_⟩
  intro w D A E F K t u h i j hw htop hi hj
  obtain ⟨hh,hp,hd,hm,hw',hgain⟩ := htop
  obtain ⟨hm',haxes⟩ := max_le_iff.mp hm
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hm'
  let x := (t-E)/β/h
  let y := (u-F)/γ/h
  have hx : E + β*(h*x) = t := by unfold x; field_simp; ring
  have hy : F + γ*(h*y) = u := by unfold y; field_simp; ring
  obtain ⟨hi',hj',hdist⟩ := phase_energy_axes hc hs hu ha hb hg hh hx hy hp hd haxes hw' hi hj
  have hpa := phase_margin ha hp
  have hD := (phase_deficit_mono hc hs hpa hi'.2 hj'.2).2
  refine ⟨hh, phase_rectangle hc hs hpa hi' hj', hd.trans_le hD, h₂.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt hD) 3)
      (Nat.cast_nonneg _)), hgain.trans ?_⟩
  rw [mul_assoc L]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hnear h hh x y hpa hd h₁ i j hi' hj' hdist) hL.le) hw

end QuantumCommon
