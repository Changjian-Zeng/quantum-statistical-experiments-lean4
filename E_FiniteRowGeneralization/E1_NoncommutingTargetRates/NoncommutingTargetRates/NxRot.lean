import NxRotFrame
import NxRotTrace
import NxRotReturn

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert NonorthogonalBalancing ChebyshevSelector
  SupportCompletion CentralTargetRates SymmetricCondition
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {m g l : ℕ} {T D U Q I J : Type} [Fintype D] [DecidableEq D]
    [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {V : T → Sq D}

theorem rot_plain (f : PathFrame D U Q)
    (h : RotAt f.u (fun i => f.vᴴ * V i * f.v) m l g) : PlainAt V m l g := by
  obtain ⟨F,hF,hk⟩ := h.plain
  obtain ⟨G,hg⟩ := rot_channel (FrameWord m f.v) (word_gram m f.col) (rot_rows m f) F
  refine ⟨G,?_,?_⟩
  · intro k
    obtain ⟨j,hj⟩ := hg k
    rw [hj]
    exact rot_degree f.v f.row (hF j)
  intro i k
  obtain ⟨j,hj⟩ := hg k
  rw [hj]
  exact rot_fix f (V i) (F.kraus j) (hk i j)

end NoncommutingTargetRates
