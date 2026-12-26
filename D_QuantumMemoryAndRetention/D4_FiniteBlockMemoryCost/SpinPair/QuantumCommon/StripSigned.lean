import QuantumCommon.PhaseSupport

noncomputable section
namespace QuantumCommon
open Real

def stripSignedA (c s x y : ℝ) := s^2*(1-x)+c^2*x-y
def stripSignedD (c s x : ℝ) := 2*c*s*(1-x)
def stripSignedB (c s x y : ℝ) := c*stripSignedD c s x+s*stripSignedA c s x y
def stripSignedC (c s x y : ℝ) := s*stripSignedD c s x-c*stripSignedA c s x y
def stripSignedT (c s x y : ℝ) := √(phaseDeficit c s x y * phaseOffset c s x y)
def stripSignedLog (z : ℝ) := (log (1+z)-log (1-z))/2

variable {c s x y η : ℝ}

theorem strip_signed_axis (hx : 0 < x) (hx' : 0 < 1-x) (c s y : ℝ) :
    stripSignedA c s x y = phaseDeficit c s x y + 2*c*s*√x*√(1-x) := by
  unfold stripSignedA phaseDeficit
  linear_combination -s^2 * sq_sqrt hx'.le - c^2 * sq_sqrt hx.le

theorem strip_signed_discriminant (hc : 0 < c) (hs : 0 < s) (hη : 0 < η)
    (hp : (x,y) ∈ phaseRegion c s η) :
    (stripSignedA c s x y)^2-(stripSignedT c s x y)^2 =
      x*(2*c*s*stripSignedD c s x) := by
  obtain ⟨hx,hx',_⟩ := phase_region_interior hη hp
  have hd : 0 ≤ phaseDeficit c s x y := hp.2
  have ho := (phase_region_root hc hs hη hp).1
  rw [stripSignedT,sq_sqrt (mul_nonneg hd ho.le),strip_signed_axis hx hx',phaseOffset,stripSignedD]
  linear_combination 4*(c*s)^2 * x * sq_sqrt hx'.le +
    4*(c*s)^2 * (√(1-x))^2 * sq_sqrt hx.le

end QuantumCommon
