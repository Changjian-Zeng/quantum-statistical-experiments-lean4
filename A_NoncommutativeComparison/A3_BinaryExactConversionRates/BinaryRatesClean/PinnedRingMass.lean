import PinnedRingTrace
import PinnedRingAlgebra

namespace PinnedRates
open JointGrid (OpenPowers Packet)
open Matrix
open scoped NNReal

variable {L : Type} {w : L → ℝ}

theorem μ_scale (hw : OpenPowers w) :
    let _ := packetRing hw
    let _ := packetAlgebra hw
    ∀ (c : ℝ≥0) (x : Space w), μ hw (c • x) = (c : ℝ) * μ hw x := by
  intro inst alg c x
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, map_zero, NNReal.coe_zero, zero_mul]
  obtain ⟨X, rfl⟩ := tag_surj w x
  rw [smul_tag hw (pos_iff_ne_zero.mpr hc), μ_tag, μ_tag]
  change ((c : ℝ) • X.val none).trace.re = _
  rw [Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]

theorem μ_nonneg (hw : OpenPowers w) :
    let _ := packetRing hw
    ∀ x : Space w, 0 ≤ μ hw x := by
  intro inst x
  rcases eq_or_ne x 0 with rfl | h
  · exact (map_zero (μ hw)).symm.le
  · exact (μ_pos hw h).le

theorem μ_zero_iff (hw : OpenPowers w) :
    let _ := packetRing hw
    ∀ x : Space w, μ hw x = 0 ↔ x = 0 := by
  intro inst x
  constructor
  · intro h
    by_contra hx
    exact (μ_pos hw hx).ne' h
  · rintro rfl
    exact map_zero _

end PinnedRates

#print axioms PinnedRates.μ_scale
#print axioms PinnedRates.μ_nonneg
#print axioms PinnedRates.μ_zero_iff
