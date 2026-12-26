import EnergyPair
import DriftVector

noncomputable section
namespace SphereMoments
open Matrix MeasureTheory CircleLimits

variable {D : Type} [Fintype D] {B : (D → ℂ) → ℝ} {x : D → ℂ}

theorem slope_continuous (x : D → ℂ) (m : ℕ) (j : (Fin m → D) → ℂ) :
    Continuous (slopeVector x m j) := by
  have e : Continuous (driftVector x) := by
    unfold driftVector axisCoord dotProduct
    fun_prop
  exact (wordEval m j).continuous.smul e

theorem slope_dual [Nonempty D] (b : Continuous B)
    (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z) (u : star x ⬝ᵥ x = 1)
    (m : ℕ) (j : (Fin m → D) → ℂ) (v : C(D → ℂ, D → ℂ)) :
    2 * dualEnergy B m v (slopeVector x m j) ≤ (Fintype.card D : ℝ) * energy B m v +
      ∫ z, bendValue B x m j z ∂directions D := by
  refine (energy_young b p m v (slope_continuous x m j)).trans_eq ?_
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [directions_unit D] with z hz
  have hp : 0 < (Fintype.card D : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [slope_energy u hz, bendValue, mul_assoc, mul_div_assoc, inv_mul_cancel_left₀ hp.ne',
    mul_div_assoc]

end SphereMoments

#print axioms SphereMoments.slope_continuous
#print axioms SphereMoments.slope_dual
