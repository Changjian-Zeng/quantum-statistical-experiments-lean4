import TwinEquality

noncomputable section
namespace CircleRead
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

open SphereCalculus SphereMoments CircleLimits JointGrid CongruentForms ExteriorPowers QCert
variable {L : Type} [Fintype L] 
variable (k : PhaseLabel L) (W : Packet L)

omit [Fintype L] in
theorem reflect_reflect (k : PhaseLabel L) : reflect (reflect k) = k := by
  cases k
  simp [reflect]

theorem read_inverse :
    readOp k (invInput W) = (readOp (reflect k) W)⁻¹ := by
  have a := read_twin (reflect k) W
  unfold twin at a
  rw [read_reflect,reflect_reflect] at a
  ext i j
  exact star_injective (congrFun (congrFun a i) j)

omit [Fintype L] in
theorem inv_prod (X Y : Packet L) : invInput (X.prod Y) = (invInput X).prod (invInput Y) := by
  have h : (fun i => ((X.prod Y).val i)⁻¹) =
      (fun i => ((invInput X).prod (invInput Y)).val i) := by
    funext i
    exact form_inv_prod (X.hp i) (Y.hp i)
  unfold invInput packetOf
  congr 1

end CircleRead
#print axioms CircleRead.reflect_reflect
#print axioms CircleRead.read_inverse
#print axioms CircleRead.inv_prod
