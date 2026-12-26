import PointOrder
noncomputable section
namespace JointGrid
open RegularBridge WindowBridge Matrix QuantumCommon QCert BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {D J : Type} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J]
    {s : ℝ}

theorem drop_point {S : J → Sq J} {d : J → ℝ} (p : ProjectionFamily S)
    (st : ∀ j, (S j).trace.re = 1) (hd : ∀ j, 0 < d j) [Nonempty J]
    (hs : -1 < s) (hu : s < 1) (ne : s ≠ 0) (X : Sq D) :
    Point (partialChannel D J) (X ⊗ₖ binEval S (fun j => d j ^ (-s/2))) X s
      (log (∑ j, d j)) := by
  intro T ht
  have hp := ((partialChannel D J).apply_posSemidef ht).mul_mul_conjTranspose_same X
  have kt := ht.mul_mul_conjTranspose_same (X ⊗ₖ binEval S (fun j => d j ^ (-s/2)))
  obtain ⟨A,a,pa,ta,ha,ea⟩ := unit_spectrum kt
  obtain ⟨R,y,pr,tr,hy,ey⟩ := unit_spectrum hp
  have eq : binEval R y = weightedPartial (binEval S (fun j => d j^s)) (binEval A a) := by
    rw [ey,ea,partial_apply]
    exact (sandwich_partial p hd s X T).symm
  have pos : 0 < ∑ j, d j := Finset.sum_pos (fun j _ => hd j) Finset.univ_nonempty
  rw [← ey,← ea,gauge_eval pr tr hy,gauge_eval pa ta ha,
    mul_comm (-s),← rpow_def_of_pos pos]
  exact partial_bound pa pr p ta tr st hd ha pos rfl hs hu ne eq

end JointGrid
#print axioms JointGrid.drop_point
