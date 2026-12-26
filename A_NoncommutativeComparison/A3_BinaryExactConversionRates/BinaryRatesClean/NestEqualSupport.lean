import NestEqualTransfer
import NestCompactRepair

noncomputable section
namespace ArcRates
open Matrix QuantumCommon QCert BlockDiagMemory ArcRates Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

theorem equal_repair {I : Type} [Fintype I] [DecidableEq I] {ρ σ : Sq I}
    (hr : IsQuantumState ρ) (hs : IsQuantumState σ)
    (eq : LinearMap.range σ.mulVecLin = LinearMap.range ρ.mulVecLin) (ne : ρ ≠ σ) :
    ∃ c : ℕ, 0 < c ∧ ∀ m : ℕ, ∀ᶠ d : ℝ in 𝓝[>] 0,
      plainBlocks (mixedTarget ρ σ d) (binaryRows ρ σ) (c+m) m :=
  NestEqual.transfer (fun hb ha pb pa h => NestCompact.repair hb ha pb pa h) hr hs eq ne

end ArcRates
#print axioms ArcRates.equal_repair
