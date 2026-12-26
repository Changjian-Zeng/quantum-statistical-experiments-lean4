import PolynomialGreen
import DriftLift
import LapMap

noncomputable section
namespace SphereCalculus
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits SphereMoments
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

open MvPolynomial

variable [Nonempty D] {P : Poly D}

theorem drift_dual (p : conjPoly P = P) (m : ℕ) (f : Poly D) (x : D → ℂ)
    (j : (Fin m → D) → ℂ) :
    pairing (realWeight P) m (lapMap (exponent P m 1) f) (driftEval x m j) =
      dualEnergy (realWeight P) m (column (grad f)) (slopeVector x m j) := by
  have h := div_parts p m 1 (grad f) (driftPoly x m j)
  rw [drift_field, drift_grad, show weightPower (realWeight P) 1 = realWeight P from
    funext fun z => Real.rpow_one _] at h
  exact h

theorem test_symbol (p : conjPoly P = P) (a : Curvature P) {m : ℕ} {f : Poly D}
    (h : Order m f) (j : (Fin m → D) → ℂ) (t : ℝ) [DecidableEq D] :
    ∃ w r, GreenFields (realWeight P) m t (column (grad f)) (lapMap (exponent P m t) f)
      (wordEval m j) (rows f) (levi P) w r :=
  ⟨_,_,polynomial_green p a h t j⟩

end SphereCalculus
#print axioms SphereCalculus.drift_dual
#print axioms SphereCalculus.test_symbol
