import PolyData

noncomputable section
namespace SphereCalculus
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits SphereMoments
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

open MvPolynomial

def rb (f : Poly D) : Poly D := ∑ i : D, X (Sum.inr i) * db i f

def rz (f : Poly D) : Poly D := ∑ i : D, X (Sum.inl i) * dz i f

def tang (i : D) (f : Poly D) : Poly D := db i f - X (Sum.inl i) * rb f

def tangL (i : D) (f : Poly D) : Poly D := dz i f - X (Sum.inr i) * rz f

def charge (f : Poly D) : Poly D := rz f - rb f

def sphereMean (f : Poly D) : ℂ := ∫ z, ev z f ∂directions D

def dualTerm (i : D) (P f : Poly D) : Poly D :=
  -tangL i f + ((Fintype.card D - 1 : ℕ) : Poly D) * X (Sum.inr i) * f - tangL i P * f

end SphereCalculus
#print axioms SphereCalculus.rb
#print axioms SphereCalculus.rz
#print axioms SphereCalculus.tang
#print axioms SphereCalculus.tangL
#print axioms SphereCalculus.charge
#print axioms SphereCalculus.sphereMean
#print axioms SphereCalculus.dualTerm
