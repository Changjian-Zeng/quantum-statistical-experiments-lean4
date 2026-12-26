import GramSecond
import GramSign
import ScalarRates

noncomputable section
namespace SphereMoments
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

open RayForms
open scoped Matrix.Norms.L2Operator
variable [DecidableEq D]

def cost (G : ℝ → Sq D) (v : D → ℂ) (t : ℝ) := (inverseForm (G t) v)⁻¹

theorem cost_derivatives {G A H : ℝ → Sq D}
    (p : ∀ t, (G t).PosDef) (a : ∀ t, (A t).IsHermitian)
    (g : ∀ t, HasDerivAt G (A t) t) (d : ∀ t, HasDerivAt A (H t) t)
    (h : ∀ t : ℝ, 0 < t → H t ≤ A t * (G t)⁻¹ * A t)
    {v : D → ℂ} (u : star v ⬝ᵥ v = 1) :
    ∃ C₁ C₂ : ℝ → ℝ, (∀ t, 0 < cost G v t) ∧
      (∀ t, HasDerivAt (cost G v) (C₁ t) t) ∧
      (∀ t, HasDerivAt C₁ (C₂ t) t) ∧
      (∀ t : ℝ, 0 < t → cost G v t * C₂ t ≤ C₁ t ^ 2) := by
  let f := fun t => inverseForm (G t) v
  let y := fun t => quad (invFirst (G t) (A t)) v
  let z := fun t => quad (invSecond (G t) (A t) (H t)) v
  have fp (t) : 0 < f t := inverse_pos (p t) u
  have fd (t) : HasDerivAt f (y t) t := quad_deriv (gram_derivative (p t) (g t)) v
  have yd (t) : HasDerivAt y (z t) t := quad_deriv (gram_second (p t) (g t) (d t)) v
  exact ⟨fun t => rateOne (f t) (y t), fun t => rateTwo (f t) (y t) (z t),
    fun t => inv_pos.mpr (fp t),fun t => rate_one (fp t) (fd t),
    fun t => rate_two (fp t) (fd t) (yd t),
    fun t ht => rate_sign (fp t) (gram_sign (p t) (a t) (h t ht) v)⟩

end SphereMoments
#print axioms SphereMoments.cost
#print axioms SphereMoments.cost_derivatives
