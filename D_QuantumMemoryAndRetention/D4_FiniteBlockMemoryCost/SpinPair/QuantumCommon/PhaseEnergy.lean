import QuantumCommon.PhaseWindow
import QuantumCommon.EnergyChoice

noncomputable section
namespace QuantumCommon
open Real

variable {a c s B β γ x y E F w K t u : ℝ} {h i j : ℕ}

theorem phase_deficit_one (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1)
    (ha : 0 < a) (hp : (x,y) ∈ phaseRegion c s a) :
    phaseDeficit c s x y ≤ 1 := by
  obtain ⟨hx,_,hy,_⟩ := phase_region_interior ha hp
  have hr : √(1-x) ≤ 1 := sqrt_le_iff.mpr ⟨zero_le_one,by linarith⟩
  have hm : s*√(1-x)-c*√x ≤ s :=
    (sub_le_self _ (by positivity)).trans (mul_le_of_le_one_right hs.le hr)
  have h₀ : 0 ≤ s*√(1-x)-c*√x := sub_nonneg.mpr hp.1.2
  unfold phaseDeficit
  linarith only [pow_le_pow_left₀ h₀ hm 2,hu,sq_nonneg c,hy]

theorem phase_margin (ha : 0 < a) (hp : (x,y) ∈ phaseRegion c s (2*a)) :
    (x,y) ∈ phaseRegion c s a := by
  have h₁ : a ≤ 2*a := by linarith
  have h₂ := sub_le_sub_left h₁ (1:ℝ)
  exact ⟨⟨⟨⟨h₁.trans hp.1.1.1.1, le_trans hp.1.1.1.2 h₂⟩,
    ⟨h₁.trans hp.1.1.2.1,le_trans hp.1.1.2.2 h₂⟩⟩,hp.1.2⟩,hp.2⟩

private theorem phase_energy_axis {d : ℝ} (ha : 0 < a) (hb : 0 < β) (hh : 0 < h)
    (hd : 0 < d) (hd' : d ≤ 1) (hx : 2*a ≤ x) (ht : E + β*(h*x) = t)
    (hm : (B/β)/a ≤ h*(√d)^3) (hw : K*w*√d ≤ B)
    (hi : E + β*(i:ℝ) ∈ Set.Icc (t-K*w) t) :
    (i:ℝ)/h ∈ Set.Icc a x ∧ √d * (h*x-i) ≤ B/β := by
  have hh' : 0 < (h:ℝ) := by positivity
  have hr := sqrt_pos.mpr hd
  have hm' : B/β ≤ h*√d*a := by
    rw [div_le_iff₀ ha,pow_succ,Real.sq_sqrt hd.le] at hm
    exact hm.trans (by linarith only [mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ h*√d*a)])
  have h₁ : √d * (h*x-i) ≤ B/β := by
    rw [le_div_iff₀ hb]
    have hg : β*(h*x-i) ≤ K*w := by linarith only [ht,hi.1]
    linarith only [mul_le_mul_of_nonneg_left hg hr.le,hw]
  refine ⟨⟨?_,?_⟩,h₁⟩
  · rw [le_div_iff₀ hh']
    apply (mul_le_mul_iff_right₀ hr).mp
    linarith only [hm',h₁,mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ h*√d)]
  · rw [div_le_iff₀ hh']
    apply (mul_le_mul_iff_right₀ hb).mp
    linarith only [ht,hi.2]

def phaseTop (c s a β γ B M L : ℝ) (h : ℕ) (E F w K t u D A : ℝ) : Prop :=
  let x := (t-E)/β/h
  let y := (u-F)/γ/h
  let d := phaseDeficit c s x y
  0 < h ∧ (x,y) ∈ phaseRegion c s (2*a) ∧ 0 < d ∧
    M ≤ h * (√d)^3 ∧ K*w*√d ≤ B ∧
      4*D*A ≤ w * (L * phaseScale c s h x y)

theorem phase_energy_axes (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1) (ha : 0 < a)
    (hb : 0 < β) (hg : 0 < γ) (hh : 0 < h)
    (hx : E + β*(h*x) = t) (hy : F + γ*(h*y) = u)
    (hp : (x,y) ∈ phaseRegion c s (2*a)) (hd : 0 < phaseDeficit c s x y)
    (hm : max ((B/β)/a) ((B/γ)/a) ≤ h * (√(phaseDeficit c s x y))^3)
    (hw : K*w*√(phaseDeficit c s x y) ≤ B)
    (hi : E + β*(i:ℝ) ∈ Set.Icc (t-K*w) t)
    (hj : F + γ*(j:ℝ) ∈ Set.Icc (u-K*w) u) :
    (i:ℝ)/h ∈ Set.Icc a x ∧ (j:ℝ)/h ∈ Set.Icc a y ∧ phaseDistance c s h x y i j ≤ B/β+B/γ := by
  have hd' := phase_deficit_one hc hs hu ha (phase_margin ha hp)
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hm
  obtain ⟨hi',h₃⟩ := phase_energy_axis ha hb hh hd hd' hp.1.1.1.1 hx h₁ hw hi
  obtain ⟨hj',h₄⟩ := phase_energy_axis ha hg hh hd hd' hp.1.1.2.1 hy h₂ hw hj
  refine ⟨hi',hj',?_⟩
  rw [phaseDistance,mul_add]
  exact add_le_add h₃ h₄

end QuantumCommon
