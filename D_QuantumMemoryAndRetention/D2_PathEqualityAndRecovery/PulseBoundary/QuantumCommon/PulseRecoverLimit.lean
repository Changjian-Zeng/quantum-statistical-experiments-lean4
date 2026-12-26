import QuantumCommon.PulseRecoverBoundary
import QuantumCommon.PulseReturnInner

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

open Filter Topology
variable (K : CPTPMap ι κ) {R : Matrix ι ι ℂ} {S : Matrix κ κ ℂ}

theorem pulse_recover_inner (hr : R.PosSemidef) :
    pulseInner (fun j => K.kraus j * CFC.sqrt R) (fun j => K.kraus j * CFC.sqrt R) = trace R := by
  have h := congrArg trace (pulse_recover_sum K hr)
  rw [K.apply_trace,trace_sum] at h
  refine Eq.trans ?_ h
  unfold pulseInner
  apply Finset.sum_congr rfl
  intro i _
  simp only [trace,diag_apply,Matrix.mul_apply,conjTranspose_apply]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem pulse_recover_limit (hr : R.PosSemidef) (ht : trace R = trace S)
    {Ω : Set ℂ} {F : ℂ → Fin K.krausLen → Matrix κ ι ℂ}
    {b : ℕ → ℂ} {W : Fin K.krausLen → Matrix κ ι ℂ}
    (h : ∀ z ∈ Ω, F z = fun j => K.kraus j * CFC.sqrt R)
    (hb : ∀ᶠ n in atTop, b n ∈ Ω)
    (hf : Tendsto (fun n => F (b n)) atTop (𝓝 W))
    (hw : (∑ j, W j * (W j)ᴴ) ≤ S) : K.apply R = S := by
  have hl : Tendsto (fun n => F (b n)) atTop (𝓝 (fun j => K.kraus j * CFC.sqrt R)) := by
    apply tendsto_const_nhds.congr'
    exact hb.mono (fun n hn => (h (b n) hn).symm)
  have he := tendsto_nhds_unique hf hl
  rw [he] at hw
  exact pulse_recover_boundary K hr ht hw

end QuantumCommon
