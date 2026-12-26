import NestCompactSupply
import NestEqualResult

noncomputable section
namespace NestCompact
open Matrix QuantumCommon QCert BlockDiagMemory Filter Topology
set_option maxHeartbeats 1700000
open scoped MatrixOrder ComplexOrder Kronecker

variable {I : Type} [Fintype I] [DecidableEq I]
    {A B H K : Sq I} {a d : ℝ}


open ArcRates

theorem repair (hb : IsQuantumState B) (ha : IsQuantumState A)
    (pb : B.PosDef) (pa : A.PosDef) (ne : B ≠ A) :
    ∃ c : ℕ, 0 < c ∧ ∀ m : ℕ, ∀ᶠ d : ℝ in 𝓝[>] 0,
      plainBlocks (mixedTarget B A d) (binaryRows B A) (c+m) m := by
  obtain ⟨H,K,hh,hk,a,l,u,b,e⟩ := signal_states hb ha pb pa
  obtain ⟨c,cp,w⟩ := signal_prepared hb ha ne l u
  refine ⟨c,cp,fun m => ?_⟩
  have q := NestEqual.correct hb ha pa hh hk l u l (by linarith : a < 1) b e m
  filter_upwards [w,q] with d p h
  obtain ⟨Φ,Ψ,j,k⟩ := h
  exact signal_blocks p Φ Ψ j k

end NestCompact
#print axioms NestCompact.repair