import MinEnergy

noncomputable section
namespace CircleRead
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

open SphereCalculus SphereMoments CircleLimits JointGrid CongruentForms ExteriorPowers QCert
variable {L : Type} [Fintype L] 
variable (k : PhaseLabel L) (W : Packet L)

theorem low_pair_le (x y : W.D → ℂ) :
    low k W (x+y) + low k W (x-y) ≤ 2 * low k W x + 2 * low k W y := by
  apply le_of_forall_pos_le_add
  intro ε e
  obtain ⟨P,p,b⟩ := low_approx k W x (show 0 < ε/4 by positivity)
  obtain ⟨Q,q,c⟩ := low_approx k W y (show 0 < ε/4 by positivity)
  have i := low_le k W (P+Q)
  have j := low_le k W (P-Q)
  rw [vec_add,p,q] at i
  rw [vec_sub,p,q] at j
  linarith [energy_par W k.pick k.meas P Q]

theorem low_law : SquareLaw (low k W) := by
  refine ⟨low_nn k W,low_mul k W,fun x y => (low_pair_le k W x y).antisymm ?_⟩
  have a := low_pair_le k W (x+y) (x-y)
  rw [show x+y+(x-y) = (2:ℂ) • x by rw [two_smul]; abel,
    show x+y-(x-y) = (2:ℂ) • y by rw [two_smul]; abel, low_mul,low_mul] at a
  norm_num at a
  linarith

def readOp (k : PhaseLabel L) (W : Packet L) : Sq W.D := (crossMat (low k W))⁻¹

theorem read_pos : (readOp k W).PosDef :=
  (cross_pos (low_law k W) (low_pos k W)).inv

theorem read_value (x : W.D → ℂ) : inverseForm (readOp k W) x = low k W x := by
  have t := cross_pos (low_law k W) (low_pos k W)
  let _ := t.isUnit.invertible
  rw [inverseForm,readOp,Matrix.inv_inv_of_invertible,cross_value (low_law k W),cross_diag (low_law k W)]

theorem base_read : BaseRead (readOp (L := L)) PhaseLabel.pick := by
  intro i X v
  rw [read_value]
  exact low_glb i X v

end CircleRead
#print axioms CircleRead.low_pair_le
#print axioms CircleRead.low_law
#print axioms CircleRead.readOp
#print axioms CircleRead.read_pos
#print axioms CircleRead.read_value
#print axioms CircleRead.base_read
