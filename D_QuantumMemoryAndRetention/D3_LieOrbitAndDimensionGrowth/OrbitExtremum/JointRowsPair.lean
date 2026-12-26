import JointLog
import LieMemorySites

noncomputable section
namespace LieMemory
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d f h : ℕ} {X : Fin h → Space d} {Y : Fin h → Space f}

def pairedRows (X : Fin h → Space d) (Y : Fin h → Space f) (i : Fin h) :=
  joinBlock (X i) (Y i)

theorem joinBlock_siteVector (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef)
    (a j : Fin h) (u : ℝ) :
    joinBlock (siteVector X a j (fun _ => 1) u) (siteVector Y a j (fun _ => 1) u) =
      siteVector (pairedRows X Y) a j (fun _ => 1) u := by
  simp only [siteVector,conjTranspose_one,Matrix.one_mul,Matrix.mul_one,pairedRows]
  rw [joinBlock_mul,joinBlock_mul,joinBlock_star,joinBlock_turn,
    joinBlock_direction (hx a) (hx j) (hy a) (hy j),joinBlock_anchor (hx a) (hy a)]

theorem joinBlock_action (X X' : Space d) (Y Y' : Space f) :
    joinBlock (action X X') (action Y Y') = action (joinBlock X Y) (joinBlock X' Y') := by
  change joinBlock (Complex.I • (X*X'-X'*X)) (Complex.I • (Y*Y'-Y'*Y)) = _
  rw [joinBlock_smul,joinBlock_sub,joinBlock_mul,joinBlock_mul]
  rfl

end LieMemory
