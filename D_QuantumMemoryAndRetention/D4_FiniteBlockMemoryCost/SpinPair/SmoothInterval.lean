import PhaseParameters

noncomputable section
namespace AngleSmooth
open Real Set MeasureTheory
open scoped ContDiff

variable {a : ℝ}

theorem joint_on (ha : 0 ≤ a) (small : a < π/2) :
    ContDiffOn ℝ ∞ kernel.uncurry (domain ×ˢ Set.uIcc (-a) a) := by
  rintro ⟨p,t⟩ ⟨hp,ht⟩
  exact (kernel_smooth hp ((AngleLocal.arc_angle ha ht).trans_lt small)).contDiffWithinAt

def rawIntegral (a : ℝ) (p : Point) := ∫ t in -a..a, kernel p t

theorem integral_on (ha : 0 ≤ a) (small : a < π/2) :
    ContDiffOn ℝ ∞ (rawIntegral a) domain :=
  (joint_on ha small).parametric_intervalIntegral domain_open

theorem integral_derivative (ha : 0 ≤ a) (small : a < π/2) {p : Point} (hp : p ∈ domain) :
    HasFDerivAt (rawIntegral a)
      (∫ t in -a..a, fderiv ℝ (fun q => kernel q t) p) p :=
  intervalIntegral.hasFDerivAt_integral_of_contDiffOn (domain_open.mem_nhds hp)
    ((joint_on ha small).of_le (by simp))

def normalized (a : ℝ) (p : Point) :=
  AngleLocal.localArc p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2 a

theorem normalized_on (ha : 0 ≤ a) (small : a < π/2) :
    ContDiffOn ℝ ∞ (normalized a) domain :=
  contDiffOn_const.mul (integral_on ha small)

theorem normalized_derivative (ha : 0 ≤ a) (small : a < π/2) {p : Point} (hp : p ∈ domain) :
    HasFDerivAt (normalized a)
      ((2*π)⁻¹ • (∫ t in -a..a, fderiv ℝ (fun q => kernel q t) p)) p :=
  (integral_derivative ha small hp).const_smul ((2*π)⁻¹)

end AngleSmooth