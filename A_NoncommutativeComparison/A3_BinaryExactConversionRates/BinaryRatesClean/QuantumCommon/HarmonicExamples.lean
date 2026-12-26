import QuantumCommon.ParallelTensor
import QuantumCommon.InversePair
import QuantumCommon.BlockMass

/-! Tensorized common mass for the noncommuting binary experiments.
The factor of two is incurred once for an entire block. -/
namespace QuantumCommon
open QCert Matrix
open scoped ComplexOrder
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

theorem anchor_mass_of {Z : Sq (Bit ⊕ Bit)} {p : ℝ} (hz : Z.PosSemidef)
    (ht : Z.trace = 1) (hp : 0 < p)
    (hx : (Z*leftR⁻¹*Z).trace.re = p⁻¹)
    (hy : (Z*leftS⁻¹*Z).trace.re = p⁻¹) (n : ℕ) :
    CommonMass n (p^n / 2) :=
  tensor_lower leftR_valid.1 leftS_valid.1 hz ht hp hx hy n

theorem anchor_mass (n : ℕ) :
    CommonMass n ((((255:ℝ)/256*(65535/65536))^n) / 2) :=
  anchor_mass_of anchorZ_psd anchorZ_trace (by norm_num) anchor_leftR anchor_leftS n

theorem anchor_power :
    (1241:ℝ)/10000 < ((255:ℝ)/256*(65535/65536))^531 := by
  rw [show (531:ℕ) = 59*9 by decide, pow_mul]
  norm_num

end QuantumCommon

