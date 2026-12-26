import DimensionBound

noncomputable section
namespace ExteriorPowers
open PeakForms JointGrid RegularBridge WindowBridge QuantumCommon QCert Matrix
open scoped ComplexOrder

variable {L : Type} {M : ∀ X : Packet L, Sq X.D}

theorem trace_peak (m : Compatible M) (Y : Packet L) :
    topValue M 1 Y ≤ (M Y).trace.re := by
  have hp (X : Packet L) := (m.pos X).posSemidef
  refine (matrix_peak one_pos (trace_law one_pos m) hp).lower Y |>.trans_eq ?_
  obtain ⟨P, x, p, t, hx, e⟩ := unit_spectrum (hp Y)
  rw [traceValue_eval p t hx e, ← e, eval_unit_trace t]
  simp only [Real.rpow_one]

theorem bound_chain {a b s t z w d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < s)
    (ht : 0 ≤ t) (hd : 0 ≤ d) (lo : 1 ≤ s*z) (up : t ≤ w)
    (h : a * z * w ≤ (2*d) * b) : a * t ≤ (2*d) * (b*s) := by
  calc
    a * t ≤ a * w := mul_le_mul_of_nonneg_left up ha
    _ ≤ a * w * (s*z) := le_mul_of_one_le_right (mul_nonneg ha (ht.trans up)) lo
    _ = a * z * w * s := by ring
    _ ≤ (2*d) * b * s := mul_le_mul h le_rfl hs.le (mul_nonneg (mul_nonneg two_pos.le hd) hb)
    _ = (2*d) * (b*s) := mul_assoc _ _ _

end ExteriorPowers

#print axioms ExteriorPowers.trace_peak
#print axioms ExteriorPowers.bound_chain
