import EnergyOrder
import TangentSquare
import PowerUniform

noncomputable section
namespace SphereMoments
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

variable {m : ℕ} {B : (D → ℂ) → ℝ}

structure GreenFields (B : (D → ℂ) → ℝ) (m : ℕ) (t : ℝ)
    (v : C(D → ℂ, D → ℂ)) (f k : C(D → ℂ, ℂ))
    (M H : (D → ℂ) → Sq D) (w r : C(D → ℂ, D → ℂ)) : Prop where
  tangent : ∀ z, star z ⬝ᵥ z = 1 → star z ⬝ᵥ v z = 0
  skew : ∀ z, star z ⬝ᵥ z = 1 →
    (∀ i j, M z i j - M z j i = z i * v z j - z j * v z i) ∧
      (∀ i, star z ⬝ᵥ M z i = -v z i)
  curvature : ∀ z, star z ⬝ᵥ z = 1 → ∀ y, star z ⬝ᵥ y = 0 →
    -(star y ⬝ᵥ y).re ≤ quad (H z) y
  comm : ∀ z, star z ⬝ᵥ z = 1 → w z - r z =
    ((m : ℂ) + (Fintype.card D : ℂ)) • v z + ((m : ℂ) * (t : ℂ)) • (H z *ᵥ v z)
  orth : pairing (weightPower B t) m f k = dualEnergy (weightPower B t) m v (fun _ => 0)
  first : mass (weightPower B t) m f = dualEnergy (weightPower B t) m v w
  second : dualEnergy (weightPower B t) m v r =
    ∫ z, mixedSquare (M z) / weightPower B t z ^ m ∂directions D
  finite : Integrable (fun z => mixedSquare (M z) / weightPower B t z ^ m) (directions D)

end SphereMoments
#print axioms SphereMoments.GreenFields
