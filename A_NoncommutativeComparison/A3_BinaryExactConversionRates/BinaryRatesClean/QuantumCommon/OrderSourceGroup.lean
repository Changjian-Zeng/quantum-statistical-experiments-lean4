import QuantumCommon.Operational
import QuantumCommon.Transport
import QuantumCommon.WordPower
import QuantumCommon.SignedBound

/-! Flatten a word of words by a basis permutation, with no
positivity assumptions on any of the block lengths. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
variable {I J : Type}

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem grouped_blocks (X : Fin 2 → Sq I) (Y : Fin 2 → Sq J) (k n m : ℕ) :
    plainBlocks X Y (k*n) (k*m) ↔
      plainBlocks (fun i => tensorPowerMat (X i) n) (fun i => tensorPowerMat (Y i) m) k k := by
  simpa only [plainBlocks,Exact,tensor_flatten _ k n,tensor_flatten _ k m] using
    (common_relabel_iff (flatWord I k n) (flatWord J k m)
      (fun i => tensorPowerMat (tensorPowerMat (X i) n) k)
      (fun i => tensorPowerMat (tensorPowerMat (Y i) m) k)).symm

omit [DecidableEq I] in
theorem grouped_nonzero {A B : Sq I} (h : A*B ≠ 0) (n : ℕ) :
    tensorPowerMat A n * tensorPowerMat B n ≠ 0 := by
  have he : ∃ i j, (A*B) i j ≠ 0 := by
    by_contra! h'
    exact h (by ext i j; exact h' i j)
  obtain ⟨i,j,hij⟩ := he
  rw [tensorPowerMat_mul]
  intro hz
  have e := congrArg (fun M : Sq (Fin n → I) => M (fun _ => i) (fun _ => j)) hz
  have hzero : ((A*B) i j)^n = 0 := by simpa [tensorPowerMat_apply] using e
  exact (pow_ne_zero n hij) hzero

theorem grouped_state {X : Fin 2 → Sq I} (h : ∀ i, IsQuantumState (X i)) (n : ℕ) :
    ∀ i, IsQuantumState (tensorPowerMat (X i) n) :=
  fun i => tensorPowerMat_isQuantumState (h i) n

end QuantumCommon
