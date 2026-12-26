import QuantumCommon.SpinForest
import QuantumCommon.SpinFork

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


variable {n : ℕ}

theorem spin_forest_le (F : SpinForest n) (i : F.I) : 2*F.z i ≤ n := by
  have := F.size i
  omega

set_option maxHeartbeats 1500000 in
def spinGrow (F : SpinForest n) (B : ∀ i, SpinBranch (F.d i)) : SpinForest (n+1) where
  I := Σ i, (B i).I
  inst := inferInstance
  d := fun ij => (B ij.1).d ij.2
  z := fun ij => F.z ij.1 + (B ij.1).z ij.2
  size := by
    rintro ⟨i,j⟩
    have := F.size i
    have := (B i).size j
    dsimp
    omega
  U := fun ij => spinGraft (F.U ij.1) * (B ij.1).U ij.2
  unit := by
    rintro ⟨i,j⟩
    dsimp only
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (spinGraft (F.U i))ᴴ,spin_graft_unit _ (F.unit i),
      Matrix.one_mul,(B i).unit]
  full := by
    rw [Fintype.sum_sigma, ← spin_graft_full F.d F.U F.full]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    calc
      _ = spinGraft (F.U i) * (∑ j, (B i).U j * ((B i).U j)ᴴ) * (spinGraft (F.U i))ᴴ := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [(B i).full, Matrix.mul_one]
  count := by
    intro b hb
    rw [Fintype.sum_sigma, ← spin_mult_step _ _ _ hb (spin_forest_le F) F.count]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    simp only [(B i).count, show 0 < F.d i ↔ 2*F.z i < n by have := F.size i; omega]
  act := by
    rintro A M ha ⟨i,j⟩
    exact spin_branch_step (B i) _ A M ha (F.act A M ha i) j

def spinForest : ∀ n, SpinForest n
  | 0 => spinEmpty
  | n+1 => spinGrow (spinForest n) (fun _ => spinNext _)

end QuantumCommon
