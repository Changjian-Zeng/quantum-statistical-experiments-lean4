import GreenFields
import TangentCurvature

noncomputable section
namespace SphereMoments
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

variable [Nonempty D] {m : ℕ} {B : (D → ℂ) → ℝ} {t : ℝ}

theorem green_energy (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (ht : t ∈ Set.Icc (0:ℝ) 1) {v : C(D → ℂ, D → ℂ)} {f k : C(D → ℂ, ℂ)}
    {M H : (D → ℂ) → Sq D} {w r : C(D → ℂ, D → ℂ)}
    (a : GreenFields B m t v f k M H w r) :
    pairing (weightPower B t) m f k = 0 ∧
      (Fintype.card D : ℝ) * energy (weightPower B t) m v ≤ mass (weightPower B t) m f := by
  have i := power_cont b ht.1
  have q := power_pos p t
  refine ⟨mass_pair_zero i q m f v k a.orth, ?_⟩
  have h := energy_order i q m v w r fun z hz =>
    tangent_curvature m ht (a.curvature z hz _ (a.tangent z hz)) (a.comm z hz)
  rw [a.second] at h
  rw [a.first]
  exact h.trans (sub_le_self _ (mixed_integral_nonneg q m v M a.skew))

end SphereMoments
#print axioms SphereMoments.green_energy
