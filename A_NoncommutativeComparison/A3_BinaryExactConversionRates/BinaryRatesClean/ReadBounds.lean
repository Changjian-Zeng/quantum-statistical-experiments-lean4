import ReadMatrix
import ReadInverse
import PureEnergy

noncomputable section
namespace CircleRead
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

open SphereCalculus SphereMoments CircleLimits JointGrid CongruentForms ExteriorPowers QCert
variable {L : Type} [Fintype L] 
variable (k : PhaseLabel L) (W : Packet L)

theorem read_upper : readOp k W ≤ ∑ l, freq k l • W.val l := by
  have h := read_pos k W
  apply RegularBridge.read_le h.1
  · change _ᴴ = _
    rw [conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [conjTranspose_smul,star_trivial,(W.hp i).1.eq]
  intro x
  have t : 2 * (star x ⬝ᵥ (readOp k W *ᵥ x)).re -
      (star x ⬝ᵥ (∑ i, freq k i • W.val i) *ᵥ x).re ≤ low k W (readOp k W *ᵥ x) := by
    apply (low_glb k W _).2
    rintro _ ⟨P,a,rfl⟩
    simpa only [a] using energy_linear k W P x
  rw [← read_value,← inverse_eval h,mulVec_mulVec,nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit),one_mulVec] at t
  linarith

theorem read_pure (l : L) : readOp (pureLabel l) W = W.val l := by
  apply inverse_unique (read_pos _ _) (W.hp l)
  intro x
  exact (base_read (pureLabel l) W x).unique (pure_energy l W x)

theorem read_atom : Monochrome (freq (L := L)) readOp :=
  fun l => ⟨pureLabel l,freq_pure l,fun X => read_pure X l⟩

end CircleRead
#print axioms CircleRead.read_upper
#print axioms CircleRead.read_pure
#print axioms CircleRead.read_atom
