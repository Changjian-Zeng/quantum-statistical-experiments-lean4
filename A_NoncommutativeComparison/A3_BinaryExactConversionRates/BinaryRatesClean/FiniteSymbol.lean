import DriftLift

noncomputable section
namespace SphereCalculus
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits SphereMoments
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

open MvPolynomial

def Expandable (K : (D → ℂ) → Poly D) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (c : I → (D → ℂ) → ℂ) (V : I → Poly D),
    (∀ i, Continuous (c i)) ∧ ∀ z, K z = ∑ i, C (c i z) * V i

def Represents (K : (D → ℂ) → Poly D) (P : Poly D) : Prop :=
  ∀ L : Poly D →ₗ[ℝ] ℝ, L P = ∫ z, L (K z) ∂directions D

def KernelSymbol (g : (D → ℂ) → ℝ) (n : ℕ) (z : D → ℂ) : Poly D :=
  C (g z : ℂ) * (overlapPoly z) ^ n

end SphereCalculus
#print axioms SphereCalculus.Expandable
#print axioms SphereCalculus.Represents
#print axioms SphereCalculus.KernelSymbol
