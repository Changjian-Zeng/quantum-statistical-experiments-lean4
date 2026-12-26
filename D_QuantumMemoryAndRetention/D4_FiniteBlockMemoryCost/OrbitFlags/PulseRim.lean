import AxisMotion
import AnchorField

noncomputable section
namespace LieMemory
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

def rimState {d : ℕ} (X : Space d) (P : LineData d) (u : ℝ) :=
  phaseField X (1 + Complex.I*u) * P.P u * (phaseField X (1 + Complex.I*u))ᴴ

def rimOrder {d b n m : ℕ} (Φ : CPTPMap (Word d n × Fin b) (Word d m × Fin b))
    (X : Space d) (A : Space b) (P : LineData d) (Q : LineData b) : Prop :=
  ∀ u : ℝ, Φ.apply (jointState n (rimState X P u) (rimState A Q u)) ≤
    jointState m (rimState X P u) (rimState A Q u)

end LieMemory
