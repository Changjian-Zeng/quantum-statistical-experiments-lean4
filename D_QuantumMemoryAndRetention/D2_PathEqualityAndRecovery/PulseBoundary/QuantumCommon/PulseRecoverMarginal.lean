import QuantumCommon.PulseRecoverDerivative
import QuantumCommon.PulseRecoverBlocks

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {α : Type} [Fintype α] [DecidableEq α]

def pulseMarginal (R : Matrix (ι × α) (ι × α) ℂ) : Matrix α α ℂ :=
  ∑ i, pulseBlock R i i

omit [DecidableEq ι] [Fintype α] [DecidableEq α] in
theorem pulse_marginal_tensor (R : Matrix ι ι ℂ) (W : Matrix α α ℂ) :
    pulseMarginal (R ⊗ₖ W) = trace R • W := by
  ext i j
  simp [pulseMarginal,pulseBlock,Matrix.sum_apply,trace,Finset.sum_mul]

omit [DecidableEq α] in
theorem pulse_marginal_trace (R : Matrix (ι × α) (ι × α) ℂ) (W : Matrix α α ℂ) :
    trace (R * ((1 : Matrix ι ι ℂ) ⊗ₖ W)) = trace (pulseMarginal R * W) := by
  rw [pulse_block_trace]
  simp only [pulse_block_right,pulseMarginal,Matrix.sum_mul,trace_sum]

theorem pulse_recover_aux (K : CPTPMap (ι × α) (κ × α)) {R : Matrix (ι × α) (ι × α) ℂ}
    (hr : R.PosSemidef) (hm : pulseMarginal R = pulseMarginal (K.apply R)) (W : Matrix α α ℂ) :
    pulseInner (fun j => K.kraus j * CFC.sqrt R)
      (fun j => (K.kraus j * ((1 : Matrix ι ι ℂ) ⊗ₖ W) -
        ((1 : Matrix κ κ ℂ) ⊗ₖ W) * K.kraus j) * CFC.sqrt R) = 0 := by
  apply pulse_recover_diff K hr
  rw [pulse_marginal_trace,pulse_marginal_trace,hm]

theorem pulse_recover_stationary (K : CPTPMap (ι × α) (κ × α))
    {ρ : Matrix ι ι ℂ} {ω : Matrix α α ℂ}
    (hp : ρ.PosSemidef) (hw : ω.PosSemidef) (ht : trace ρ = 1)
    (hs : pulseMarginal (K.apply (ρ ⊗ₖ ω)) = ω) (W : Matrix α α ℂ) :
    pulseInner (fun j => K.kraus j * CFC.sqrt (ρ ⊗ₖ ω))
      (fun j => (K.kraus j * ((1 : Matrix ι ι ℂ) ⊗ₖ W) -
        ((1 : Matrix κ κ ℂ) ⊗ₖ W) * K.kraus j) * CFC.sqrt (ρ ⊗ₖ ω)) = 0 := by
  apply pulse_recover_aux K (hp.kronecker hw)
  rw [pulse_marginal_tensor,ht,one_smul,hs]

end QuantumCommon
