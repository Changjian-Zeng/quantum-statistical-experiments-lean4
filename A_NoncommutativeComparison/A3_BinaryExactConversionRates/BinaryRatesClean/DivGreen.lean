import FieldLinear
import ColumnPair

noncomputable section
namespace SphereCalculus
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits SphereMoments
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

open MvPolynomial

variable [Nonempty D] {P : Poly D}

theorem div_parts (p : conjPoly P = P) (m : ℕ) (t : ℝ) (v : D → Poly D) (g : Poly D) :
    pairing (weightPower (realWeight P) t) m (field (divTerm (exponent P m t) v)) (field g) =
      dualEnergy (weightPower (realWeight P) t) m (column v) (column (grad g)) := by
  have h := real_of_conj p
  rw [field_pair h, column_pair h]
  simp only [divTerm,map_sum,Finset.sum_mul,weighted_sum,Complex.re_sum,
    adjoint_parts (exponent_conj p m t),grad]

theorem lap_norm (p : conjPoly P = P) (m : ℕ) (t : ℝ) (f : Poly D) :
    mass (weightPower (realWeight P) t) m (field (sphereLap (exponent P m t) f)) =
      dualEnergy (weightPower (realWeight P) t) m (column (grad f))
        (column (grad (sphereLap (exponent P m t) f))) := by
  refine Eq.trans ?_ (div_parts p m t (grad f) (sphereLap (exponent P m t) f))
  unfold mass pairing
  exact integral_congr_ae (Eventually.of_forall fun z => by
    simp [sphereLap, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← Complex.ofReal_pow,Complex.ofReal_re])

theorem row_norm (p : conjPoly P = P) (m : ℕ) (t : ℝ) (f : Poly D) :
    dualEnergy (weightPower (realWeight P) t) m (column (grad f))
      (column (rowDiv (exponent P m t) f)) =
      ∫ z, mixedSquare (rows f z) / weightPower (realWeight P) t z ^ m ∂directions D := by
  have h := real_of_conj p
  rw [column_pair h, row_pair h]
  apply Finset.sum_congr rfl
  intro i _
  rw [← field_pair h, pairing_comm, rowDiv,div_parts p, column_pair h]
  simp only [grad]
  apply Finset.sum_congr rfl
  intro j _
  rw [← field_pair h, pairing_comm, field_pair h]

end SphereCalculus
#print axioms SphereCalculus.div_parts
#print axioms SphereCalculus.lap_norm
#print axioms SphereCalculus.row_norm
