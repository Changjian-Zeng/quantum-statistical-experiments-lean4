import QuantumCommon.Core

/-! The difference tested after a channel on tensor powers has zero trace. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {n m : ℕ} (K : CPTPMap (Fin n → Fin 2) (Fin m → Fin 2))
  (A : Matrix (Fin 2) (Fin 2) ℂ) (ha : IsQuantumState A)

include ha in
theorem spin_trace_match :
    (K.apply (tensorPowerMat A n)).trace.re = (tensorPowerMat A m).trace.re := by
  rw [K.apply_trace, (tensorPowerMat_isQuantumState ha n).2, (tensorPowerMat_isQuantumState ha m).2]

include ha in
theorem spin_diff_hermitian :
    (K.apply (tensorPowerMat A n) - tensorPowerMat A m).IsHermitian :=
  (K.apply_posSemidef (tensorPowerMat_isQuantumState ha n).1).isHermitian.sub
    (tensorPowerMat_isQuantumState ha m).1.isHermitian

end QuantumCommon
