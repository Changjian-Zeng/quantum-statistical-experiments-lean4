import QuantumSpectral.StrongHull
import QuantumSpectral.StrongEquator
import QuantumSpectral.CommonCircle
noncomputable section
namespace QuantumSpectral
open MeasureTheory Set

abbrev RingSpace (r : ℝ) := ↥(augmentedTests equator r)

def ringPoint (r : ℝ) (z : Circle) : RingSpace r :=
  ⟨Real.exp r • equatorPoint z,Or.inr ⟨equatorPoint z,⟨z,rfl⟩,rfl⟩⟩

theorem ring_continuous (r : ℝ) : Continuous (ringPoint r) :=
  ((phase_continuous.const_smul ((2 : ℝ)⁻¹)).const_smul (Real.exp r)).subtype_mk _

theorem ring_value (r : ℝ) (z : Circle) :
    (ringPoint r z).val = Real.exp (r - Real.log 2) • phaseFamily z := by
  change Real.exp r • ((2 : ℝ)⁻¹ • phaseFamily z) = _
  rw [smul_smul,Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ) < 2),div_eq_mul_inv]

def RingWitness {r : ℝ} [MeasurableSpace (RingSpace r)] (μ : ProbabilityMeasure (RingSpace r)) : Prop :=
  ∀ (n : ℕ) (f : Space 2 → ℝ), Trial 2 n f →
    f (Real.exp (r - Real.log 2) • phaseState 0) ≤ ∫ x, f x.val ∂(μ : Measure (RingSpace r))

end QuantumSpectral
