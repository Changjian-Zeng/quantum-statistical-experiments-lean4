import QuantumCommon.ArcSlackAverage
import QuantumCommon.Parallel

/-! Parallel application followed by output permutation averaging. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem arcSlack_parallel (T : CPTPMap I J) (n : ℕ) :
    ∃ U : CPTPMap (Fin n → I) (Fin n → J), (∀ X, U.apply X ∈ arcOrbit J n) ∧
      ∀ X, U.apply (tensorPowerMat X n) = tensorPowerMat (T.apply X) n := by
  obtain ⟨U,hu,h⟩ := arcSlack_average (parallelChannel T n)
  refine ⟨U,hu,fun X => ?_⟩
  exact (h _ (by rw [parallel_apply]; exact arcOrbit_tensor _ _)).trans (parallel_apply T X n)

end QuantumCommon
