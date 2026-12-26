import ScalarPair
import SphereParts
import TangentComm
import ChargeShift
import TangentRows

noncomputable section
namespace SphereCalculus
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits SphereMoments
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

open MvPolynomial

def column (v : D → Poly D) : C(D → ℂ, D → ℂ) where
  toFun z i := ev z (v i)
  continuous_toFun := continuous_pi fun i => ev_continuous (v i)

def grad (f : Poly D) (i : D) := tang i f

def rows (f : Poly D) (z : D → ℂ) : Sq D :=
  Matrix.of fun i j => ev z (tang i (tang j f))

def levi (P : Poly D) (z : D → ℂ) : Sq D :=
  Matrix.of fun i j => ev z (tang i (tangL j P))

def divTerm (P : Poly D) (v : D → Poly D) := ∑ j, dualTerm j P (v j)

def sphereLap (P f : Poly D) := divTerm P (grad f)

def rowDiv (P f : Poly D) (i : D) := divTerm P (fun j => tang i (tang j f))

def flatLap (f : Poly D) := ∑ i : D, dz i (db i f)

def Order (m : ℕ) (f : Poly D) : Prop := charge f = (m : Poly D) * f

def BiOrder (l n : ℕ) (f : Poly D) : Prop :=
  rz f = (l : Poly D) * f ∧ rb f = (n : Poly D) * f

def Curvature (P : Poly D) : Prop :=
  ∀ z, star z ⬝ᵥ z = 1 → ∀ y, star z ⬝ᵥ y = 0 →
    -(star y ⬝ᵥ y).re ≤ quad (levi P z) y

end SphereCalculus
#print axioms SphereCalculus.column
#print axioms SphereCalculus.grad
#print axioms SphereCalculus.rows
#print axioms SphereCalculus.levi
#print axioms SphereCalculus.divTerm
#print axioms SphereCalculus.sphereLap
#print axioms SphereCalculus.rowDiv
#print axioms SphereCalculus.flatLap
#print axioms SphereCalculus.Order
#print axioms SphereCalculus.BiOrder
#print axioms SphereCalculus.Curvature
