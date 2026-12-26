import PinnedResetChannel
import PinnedScalar
import PinnedBound

noncomputable section

namespace PinnedRates

open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge JointGrid JointLift Real
open scoped MatrixOrder ComplexOrder Kronecker NNReal

theorem pin_reset {L : Type} {w : L → ℝ} (hw : OpenPowers w)
    {C : ℝ≥0} (hc : 0 < C) {a b r : ℝ} (h : ∀ i, ResetFactor (w i) a b r C) :
    Pins w ((shiftPacket w a).sum (scale w hc (Packet.one (Option L))))
      ((shiftPacket w b).sum (scale w hc (shiftPacket w r))) := by
  have cp := NNReal.coe_pos.mpr hc
  obtain ⟨Φ, hΦ, test⟩ := reset_channel (D := Unit) cp a b r
  refine ⟨Φ, hΦ 1, ?_⟩
  intro i
  have eq (t : ℝ) :
      weight (exp t) (w i) (1:Sq Unit) = exp (-w i * t / 2) • (1:Sq Unit) := by
    rw [weight, rpow_def_of_pos (exp_pos t), log_exp, show t * (-w i/2) = -w i*t/2 by ring]
  have eqC : weight C (w i) (1:Sq Unit) =
      exp (-w i * log C / 2) • (1:Sq Unit) := by
    rw [weight, rpow_def_of_pos cp, show log C * (-w i/2) = -w i * log C / 2 by ring]
  have eqR : weight (C * exp r) (w i) (1:Sq Unit) =
      exp (-w i * log C / 2) • (exp (-w i * r / 2) • (1:Sq Unit)) := by
    rw [weight, rpow_def_of_pos (mul_pos cp (exp_pos r)),
      log_mul cp.ne' (exp_pos r).ne', log_exp, smul_smul, ← exp_add,
      show (log C + r) * (-w i/2) = -w i * log C / 2 + -w i * r / 2 by ring]
  have t := test (w i) (hw i).2.1 (h i) 1
  rw [eq a, eqC, eq b, eqR] at t
  exact t

end PinnedRates

#print axioms PinnedRates.pin_reset

