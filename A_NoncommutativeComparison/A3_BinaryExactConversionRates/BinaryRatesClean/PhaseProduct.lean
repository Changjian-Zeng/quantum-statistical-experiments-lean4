import PhaseReindex
import PhaseInverse
import ProductTest
import ProductRigidity

noncomputable section
namespace CircleRead
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

open SphereCalculus SphereMoments CircleLimits JointGrid CongruentForms ExteriorPowers QCert
variable {L : Type} [Fintype L] 

open scoped Kronecker
theorem flipped_value (k : PhaseLabel L) (X : Packet L) (x : X.D → ℂ) :
    low (reflect k) (invInput X) x = (star x ⬝ᵥ readOp k X *ᵥ x).re := by
  refine (read_value (reflect k) (invInput X) x).symm.trans ?_
  rw [read_inverse,reflect_reflect]
  change inverseForm (readOp k X)⁻¹ x = _
  rw [inverseForm,nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (read_pos k X).isUnit)]

theorem read_product (k : PhaseLabel L) (X Y : Packet L) :
    readOp k (X.prod Y) = readOp k X ⊗ₖ readOp k Y := by
  refine pair_unique (read_pos k X) (read_pos k Y) (read_pos k (X.prod Y)) ?_ ?_
  · intro x y
    exact (read_value k (X.prod Y) (pairVec x y)).trans_le
      ((low_pair_bound k X Y x y).trans_eq (congrArg₂ (· * ·) (read_value k X x).symm
        (read_value k Y y).symm))
  · intro x y
    have l := low_pair_bound (reflect k) (invInput X) (invInput Y) x y
    have m : readOp (reflect k) (invInput (X.prod Y)) = readOp (reflect k) ((invInput X).prod (invInput Y)) := by
      exact read_reindex (reflect k) (invInput (X.prod Y)) ((invInput X).prod (invInput Y))
        (Equiv.refl (X.D × Y.D)) (fun i => form_inv_prod (X.hp i) (Y.hp i))
    have eq : low (reflect k) (invInput (X.prod Y)) (pairVec x y) =
        low (reflect k) ((invInput X).prod (invInput Y)) (pairVec x y) := by
      refine (read_value (reflect k) (invInput (X.prod Y)) (pairVec x y)).symm.trans
        (Eq.trans ?_ (read_value (reflect k) ((invInput X).prod (invInput Y)) (pairVec x y)))
      exact congrArg (fun A : Sq (X.D × Y.D) => inverseForm A (pairVec x y)) m
    exact (flipped_value k (X.prod Y) (pairVec x y)).symm.trans_le
      (eq.trans_le (l.trans_eq (congrArg₂ (· * ·) (flipped_value k X x) (flipped_value k Y y))))

end CircleRead
#print axioms CircleRead.flipped_value
#print axioms CircleRead.read_product
