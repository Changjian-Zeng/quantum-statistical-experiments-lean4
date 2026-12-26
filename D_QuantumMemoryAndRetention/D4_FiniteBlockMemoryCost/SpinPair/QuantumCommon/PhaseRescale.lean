import QuantumCommon.PhaseProfile

noncomputable section
namespace QuantumCommon
open Real
variable {c s x y : ℝ} {h j i : ℕ}

theorem phase_rescale (hh : 0 < h) (hi : i < h)
    (hx : (h:ℝ)*x = i) (hy : (h:ℝ)*y = j) :
    phaseGap c s h j i = h * phaseDeficit c s x y ∧
    phaseAxis c s h j i = h * (phaseDeficit c s x y + 2*c*s*√x*√(1-x)) ∧
    √(phaseDiscriminant c s h j i) = h * √(phaseDeficit c s x y * phaseOffset c s x y) ∧
    phaseRadius c s h j i = phaseRoot c s x y := by
  have hp : 0 < (h:ℝ) := by positivity
  have hr : √i = √h * √x := by rw [← hx, Real.sqrt_mul hp.le]
  have hs : √((h:ℝ)-i) = √h * √(1-x) := by
    rw [← Real.sqrt_mul hp.le, mul_sub, mul_one, hx]
  have hg : phaseGap c s h j i = h * phaseDeficit c s x y := by
    rw [phaseGap, hs, hr, phaseDeficit, ← hy,
      show s * (√h * √(1-x)) - c * (√h * √x) = √h * (s*√(1-x)-c*√x) by ring,
      mul_pow, Real.sq_sqrt hp.le, mul_sub]
  have hs' (k : ℝ) : k*c*s*√i*√((h:ℝ)-i) = h*(k*c*s*√x*√(1-x)) := by
    rw [hr, hs]
    linear_combination k*c*s*√x*√(1-x)*Real.sq_sqrt hp.le
  have ha : phaseAxis c s h j i = h * (phaseDeficit c s x y + 2*c*s*√x*√(1-x)) := by
    rw [phase_axis hi, hg, hs', mul_add]
  have hd : √(phaseDiscriminant c s h j i) = h * √(phaseDeficit c s x y * phaseOffset c s x y) := by
    rw [phase_discriminant hi, hg, hs', ← mul_add, mul_mul_mul_comm, ← sq, Real.sqrt_mul
      (sq_nonneg _), Real.sqrt_sq hp.le, phaseOffset]
  refine ⟨hg,ha,hd,?_⟩
  rw [phaseRadius, ha, hd, ← mul_add, show 2*(c*s*i) = h*(2*(c*s*x)) by rw [← hx]; ring,
    mul_div_mul_left _ _ hp.ne', phaseRoot]

theorem phase_rescale_stationary (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1)
    (hj : j ≤ h) (h₀ : 0 < i) (hi : i < h)
    (hx : (h:ℝ)*x = i) (hy : (h:ℝ)*y = j)
    (hg : c*√x ≤ s*√(1-x)) (hd : 0 < phaseDeficit c s x y) :
    let r := phaseRoot c s x y
    0 < r ∧ 0 < c+s*r ∧ 0 < s-c*r ∧ phaseDrift c s r h j = i ∧
    phaseCurvature c s r h j = h * √(phaseDeficit c s x y) * phaseProfile c s x y ∧
    phaseRemainder c s r h j = h * phaseErrorScale c s x y := by
  intro r
  have hh := h₀.trans hi
  have hp : 0 < (h:ℝ) := by positivity
  obtain ⟨hgap,_,hd',hr⟩ := phase_rescale (c := c) (s := s) hh hi hx hy
  have hgi : c*√i ≤ s*√((h:ℝ)-i) := by
    rw [← hx, ← show (h:ℝ)*(1-x) = h-h*x by ring, Real.sqrt_mul hp.le, Real.sqrt_mul hp.le,
      mul_left_comm c, mul_left_comm s]
    exact mul_le_mul_of_nonneg_left hg (sqrt_nonneg _)
  have hgap' : 0 < phaseGap c s h j i := hgap.symm ▸ mul_pos hp hd
  have ht := phase_stationary hc hs hu hj h₀ hi hgi hgap'
  rw [hr] at ht
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := ht
  refine ⟨h₁,h₂,h₃,h₄,?_,?_⟩
  · unfold r phaseProfile
    rw [h₅, hd', Real.sqrt_mul hd.le]
    ring
  · unfold r phaseRemainder phaseErrorScale
    rw [Nat.cast_sub hj, ← hy]
    ring

end QuantumCommon
