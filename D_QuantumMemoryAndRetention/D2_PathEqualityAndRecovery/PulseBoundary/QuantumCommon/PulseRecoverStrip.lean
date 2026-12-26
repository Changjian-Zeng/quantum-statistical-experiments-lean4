import QuantumCommon.PulseReturnInner
import Mathlib.Analysis.Complex.Hadamard

noncomputable section
namespace QuantumCommon
open Matrix Filter Topology

variable {ι κ : Type} [Fintype ι] [Fintype κ] {r : ℕ}

theorem pulse_recover_strip {F : ℂ → Fin r → Matrix κ ι ℂ} (V : Fin r → Matrix κ ι ℂ)
    (ha : ∀ z ∈ Complex.re ⁻¹' Set.Ioo 0 1, ∀ i j k, AnalyticAt ℂ (fun w => F w i j k) z)
    (hc : ∀ i j k, ContinuousOn (fun z => F z i j k) (Complex.re ⁻¹' Set.Icc 0 1)) :
    DiffContOnCl ℂ (fun z => pulseInner V (F z)) (Complex.re ⁻¹' Set.Ioo 0 1) := by
  constructor
  · intro z hz
    exact (pulse_inner_analytic V (ha z hz)).differentiableAt.differentiableWithinAt
  · have hsub : closure (Complex.re ⁻¹' Set.Ioo 0 1) ⊆ Complex.re ⁻¹' Set.Icc 0 1 :=
      closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self)
        (isClosed_Icc.preimage Complex.continuous_re)
    apply ContinuousOn.mono _ hsub
    unfold pulseInner
    exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      continuousOn_finsetSum _ fun k _ => continuousOn_const.mul (hc i j k)

end QuantumCommon
