import FrameTrace
import GaussianProduct
import RadialWord

noncomputable section
namespace SphereMoments
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

variable [DecidableEq D] [Nonempty D] {m : ℕ}

theorem raw_frame (a b : Fin m → D) :
    (((((Fintype.card D + m - 1).factorial : ℝ) / 2 : ℝ) : ℂ) *
      ((areaMass D).toReal : ℂ)) * (∫ z, wordPair a b z ∂directions D) =
      ((Real.pi : ℂ)^Fintype.card D * (m.factorial : ℂ)) *
        (symColumn D m * (symColumn D m)ᴴ) a b := by
  let _ := base_haar D
  let F := fun z : Space D => (Real.exp (-‖z‖^2) : ℂ) * wordPair a b z.ofLp
  obtain ⟨i,e⟩ := gaussian_product a b
  have h : Integrable F (baseVol D) := i
  have r := polar_volume h
  rw [space_rank] at r
  unfold F at r
  simp_rw [radial_word, integral_const_mul] at r
  rw [directions_eval (word_pair_continuous a b).stronglyMeasurable, Complex.real_smul,
    Complex.ofReal_inv, mul_assoc, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr
      (area_positive D).ne')]
  exact r.symm.trans (e.trans (frame_factor a b))

theorem gaussian_frame (a b : Fin m → D) :
    (sizeAt D m : ℂ) * (∫ z, wordPair a b z ∂directions D) =
      (symColumn D m * (symColumn D m)ᴴ) a b :=
  frame_trace (mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    (Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne')) raw_frame a b

end SphereMoments
#print axioms SphereMoments.raw_frame
#print axioms SphereMoments.gaussian_frame
