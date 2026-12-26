import KernelTests

noncomputable section
namespace SphereCalculus
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits SphereMoments
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

open MvPolynomial

def shear (x y : D → ℂ) (a : ℂ) (z : D → ℂ) : D → ℂ :=
  z + (a * (star x ⬝ᵥ z)) • y

def massSq (z : D → ℂ) : ℝ := (star z ⬝ᵥ z).re

def scaledDir (z : D → ℂ) : D → ℂ := (Real.sqrt (massSq z))⁻¹ • z

def angle (x y z : D → ℂ) : ℂ := (star x ⬝ᵥ z) * star (star y ⬝ᵥ z)

def coeffR (x y z : D → ℂ) (w : Unit → ℂ) : ℝ := -2 * (w () * angle x y z).re

def den (p b r : ℝ) : ℝ := 1 + b*r + p*r^2

def profile (a : ℕ) (g q : ℝ) : ℝ := (g - Real.log q) / q ^ a

def mixMeasure (D : Type) [Fintype D] := (directions Unit).prod (directions D)

def pack (x y : D → ℂ) (n : ℕ) (g : (D → ℂ) → ℝ) (r : ℝ)
    (u : (Unit → ℂ) × (D → ℂ)) : ℝ :=
  axisCoord x u.2 ^ n * profile (n + Fintype.card D) (g u.2)
    (den (axisCoord x u.2) (coeffR x y u.2 u.1) r)

def LineMean (B : (D → ℂ) → ℝ) : Prop :=
  ∀ z v : D → ℂ, star z ⬝ᵥ z = 1 → (∀ c : ℂ, z + c • v ≠ 0) →
    Real.log (B z) ≤ ∫ w, Real.log (B (z + w () • v)) ∂directions Unit

end SphereCalculus
#print axioms SphereCalculus.shear
#print axioms SphereCalculus.massSq
#print axioms SphereCalculus.scaledDir
#print axioms SphereCalculus.angle
#print axioms SphereCalculus.coeffR
#print axioms SphereCalculus.den
#print axioms SphereCalculus.profile
#print axioms SphereCalculus.mixMeasure
#print axioms SphereCalculus.pack
#print axioms SphereCalculus.LineMean
