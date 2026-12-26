import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import QuantumCommon.PulseJoint

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator

variable {E : Type} [CStarAlgebra E] [FiniteDimensional ℂ E]
  (G : StarSubalgebra ℂ E)


theorem pulse_closed : IsClosed (G : Set E) :=
  G.toSubalgebra.toSubmodule.isClosed_of_finiteDimensional

theorem pulse_log {D : E} {r : ℝ} (hD : IsSelfAdjoint D) (hr : 0 < r)
    (h : exp (r • D) ∈ G) : D ∈ G := by
  have hc : IsClosed (G : Set E) := pulse_closed G
  have hl : CFC.log (exp (r • D)) ∈ G := cfc_mem (𝕜':=ℂ) Real.log h
  rw [CFC.log_exp _ (by change star (r • D) = _; rw [star_smul,star_trivial,hD])] at hl
  have hm : (r⁻¹:ℝ) • r • D ∈ G := (G.toSubalgebra.toSubmodule.restrictScalars ℝ).smul_mem r⁻¹ hl
  rwa [inv_smul_smul₀ hr.ne'] at hm

theorem pulse_exp {D : E} (h : D ∈ G) : exp D ∈ G := by
  rw [exp_eq_tsum ℂ]
  exact tsum_mem (s:=G.toSubalgebra.toSubmodule) (pulse_closed G)
    (fun n => G.smul_mem (G.pow_mem h n) _)

end QuantumCommon
