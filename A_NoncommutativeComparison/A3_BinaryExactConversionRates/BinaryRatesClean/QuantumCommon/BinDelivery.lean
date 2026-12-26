import QuantumCommon.BinStartAuto
import QuantumCommon.BinFlagCount
import QuantumCommon.BinRepeat

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 2100000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m K N : ℕ} {c : ℝ}

def binPair (N : ℕ) : Fin 2 → Sq (Fin (N+1)) :=
  ![realDiag (binAux N), vecProj (binAnchor N)]

def binLength (K : ℕ) : ℕ := 3*K*(K-1)*(K-2)-2

def binFailure (X : Fin 2 → Sq I) := binMiss (X 0) (X 1)

/-- One start, one exact return per block, and unconditional ordinary output
after discarding the auxiliary. The last clause is strictly below the slope. -/
structure BinDelivery (X : Fin 2 → Sq I) (Y : Fin 2 → Sq G) (N p d m : ℕ) : Prop where
  start : Exact (fun i => tensorPowerMat (X i) p) (binPair N)
  step : fixedBlocks X Y (binPair N) d m
  keep : ∀ k : ℕ, Exact (fun i => tensorPowerMat (X i) (p+d*k))
    (fun i => tensorPowerMat (Y i) (m*k) ⊗ₖ binPair N i)
  allLengths : ∀ l : ℕ, plainBlocks X Y l (m*((l-p)/d))
  rate : 0 < d → ∀ r : ℝ, 0 ≤ r → r < (m:ℝ)/d → EventuallyFloor (plainBlocks X Y) r

theorem binDelivery {p d : ℕ} (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i))
    (init : Exact (fun i => tensorPowerMat (X i) p) (binPair N))
    (step : fixedBlocks X Y (binPair N) d m) : BinDelivery X Y N p d m := by
  have tx : ∀ i, (X i).trace = 1 := fun i => (hx i).2
  have ty : ∀ i, (Y i).trace = 1 := fun i => (hy i).2
  have tc : ∀ i, (binPair N i).trace = 1 := fun i => (binStart_states N i).2
  exact ⟨init, step, binRepeat_keep tx ty init step, binRepeat_all tx ty tc init step,
    fun hd _ hr hl => binRepeat_eventual tx ty tc init step hd hr hl⟩

/-- The explicit catalyst dimension and the number of flags have different
roles. Only the latter contributes to the recurring cost. -/
def BinOutput (X : Fin 2 → Sq I) (Y : Fin 2 → Sq G) (n m K : ℕ) (c : ℝ) : Prop :=
  BinDelivery X Y (binLength K) (binStartCount (binLength K) (binFailure X))
    (n + binFlagCount c (binFailure X)) m

end QuantumCommon
