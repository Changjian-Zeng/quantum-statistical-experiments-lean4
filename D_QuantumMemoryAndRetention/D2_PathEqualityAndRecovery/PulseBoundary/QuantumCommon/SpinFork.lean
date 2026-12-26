import QuantumCommon.SpinCGUnitary
import QuantumCommon.SpinCGLower
import QuantumCommon.SpinCGUpper
import QuantumCommon.SpinLeaf

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open scoped Kronecker

def spinFork (n : ℕ) : SpinBranch (n+1) where
  I := Bool
  inst := inferInstance
  d := fun k => if k then n else n+2
  z := fun k => if k then 1 else 0
  size := by intro k; cases k <;> simp
  U := fun k => match k with
    | false => spinCGJ n
    | true => spinCGK n
  unit := by
    intro k
    cases k
    · exact spin_cg_j_unit n
    · exact spin_cg_k_unit n
  full := by
    rw [Fintype.sum_bool,add_comm (_ * _) (_ * _)]
    exact spin_cg_full n
  count := by
    intro a b
    simp only [Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true, add_zero,
      Nat.zero_lt_succ, true_and]
    exact add_comm _ _
  act := by
    intro A M ha k
    obtain ⟨ha,_,_,hm,ht⟩ := ha
    cases k
    · simpa using spin_cg_j_action n A (M (n+1)) (M (n+2)) ha (hm _) (ht _) (ht _)
    · simpa using spin_cg_k_action n A (M (n+1)) (M n) ha (hm _) (ht _) (ht _)

def spinNext : ∀ h, SpinBranch h
  | 0 => spinLeaf
  | h+1 => spinFork h

end QuantumCommon
