import PinnedReset
import AnchorBoundReserve

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge Real
open JointGrid (Packet Full OpenPowers)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1800000

variable {L : Type} {w : L → ℝ}

theorem reset_coefficient {C : ℝ} (hc : 0 < C) (p b r : ℝ) :
    (exp b) ^ (1-p) * (1/(1+C)) ^ p + (C * exp r) ^ (1-p) * (C/(1+C)) ^ p =
    ((exp b) ^ (1-p) + C * exp (r*(1-p))) / (1+C) ^ p := by
  have h : 0 < 1 + C := by positivity
  have u : C ^ (1-p) * C ^ p = C := by rw [← rpow_add hc,sub_add_cancel,rpow_one]
  have er : (exp r) ^ (1-p) = exp (r*(1-p)) := by
    rw [Real.rpow_def_of_pos (exp_pos r),Real.log_exp]
  rw [div_rpow zero_le_one h.le,one_rpow,div_rpow hc.le h.le,
    mul_rpow hc.le (exp_pos _).le,er]
  calc
    _ = ((exp b) ^ (1-p) + (C ^ (1-p) * C ^ p) * exp (r*(1-p))) / (1+C) ^ p := by ring
    _ = _ := by rw [u]

theorem reset_by_test {C s a b r : ℝ} (hc : 0 < C) (hu : s < 1)
    (q : AnchorRates.ResetTest ((1-s)⁻¹) (exp a) (exp b) r C) :
    ResetFactor s a b r C := by
  have pos := sub_pos.mpr hu
  unfold ResetFactor
  dsimp only
  rw [reset_coefficient hc]
  exact ⟨fun hs => q.1 ((one_lt_inv₀ pos).mpr (by linarith)),
    fun hs => q.2 ((inv_lt_one₀ pos).mpr (by linarith))⟩

end PinnedRates
#print axioms PinnedRates.reset_coefficient
#print axioms PinnedRates.reset_by_test

