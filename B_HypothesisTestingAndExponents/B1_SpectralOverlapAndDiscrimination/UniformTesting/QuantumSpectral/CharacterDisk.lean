import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Complex.CauchyIntegral

noncomputable section
namespace QuantumSpectral
open WeakDual Metric Complex
open scoped Real

private theorem disk_outside {w : ℂ} (hw : 1 < ‖w‖) :
    (∮ z in C(0, 1), (z - w)⁻¹) = 0 := by
  have hd : DifferentiableOn ℂ (fun z : ℂ => (z - w)⁻¹) (closedBall 0 1) := by
    refine (differentiableOn_id.sub_const w).inv ?_
    intro z hz
    apply sub_ne_zero.mpr
    intro he
    change z = w at he
    exact hw.not_ge (by simpa [he, mem_closedBall] using hz)
  exact DiffContOnCl.circleIntegral_eq_zero zero_le_one
    (hd.mono closure_ball_subset_closedBall).diffContOnCl

section
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

private theorem disk_map_integral (φ : characterSpace ℂ A) (f : ℂ → A)
    (hf : CircleIntegrable f 0 1) :
    φ (∮ z in C(0, 1), f z) = ∮ z in C(0, 1), φ (f z) := by
  have h := (CharacterSpace.toCLM φ).intervalIntegral_comp_comm hf.out
  simpa only [circleIntegral, map_smul, CharacterSpace.coe_toCLM] using h.symm

private theorem disk_resolvent (a : A) (h : sphere (0:ℂ) 1 ⊆ resolventSet ℂ a)
    (φ : characterSpace ℂ A) :
    φ (∮ z in C(0, 1), resolvent a z) = ∮ z in C(0, 1), (z - φ a)⁻¹ := by
  have hc : ContinuousOn (resolvent a) (sphere (0:ℂ) 1) :=
    fun _ hz => (spectrum.hasDerivAt_resolvent_const_left (h hz)).continuousAt.continuousWithinAt
  rw [disk_map_integral φ _ (hc.circleIntegrable zero_le_one)]
  apply circleIntegral.integral_congr zero_le_one
  intro z hz
  have hi : (algebraMap ℂ A z - a) * resolvent a z = 1 :=
    Ring.mul_inverse_cancel _ (h hz)
  have e := congrArg (fun x => φ x) hi
  simp only [map_mul, map_sub, AlgHomClass.commutes, map_one] at e
  exact eq_inv_of_mul_eq_one_right e

end

/-- A single element whose character values avoid the unit circle gives exact
interpolation between the two spectral regions. -/
theorem disk_interpolation (A : Type) [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (U : Set (characterSpace ℂ A)) (a : A)
    (l : ∀ φ ∈ U, ‖φ a‖ < 1)
    (r : ∀ φ : characterSpace ℂ A, φ ∉ U → 1 < ‖φ a‖) :
    ∃ b : A, (∀ φ ∈ U, φ b = 0) ∧ ∀ φ : characterSpace ℂ A, φ ∉ U → φ b = 1 := by
  have gap : sphere (0:ℂ) 1 ⊆ resolventSet ℂ a := by
    intro z hz
    apply spectrum.notMem_iff.mp
    intro hs
    obtain ⟨φ,rfl⟩ := CharacterSpace.mem_spectrum_iff_exists.mp hs
    have he : ‖φ a‖ = 1 := by simpa [mem_sphere] using hz
    by_cases hφ : φ ∈ U
    · exact (l φ hφ).ne he
    · exact (r φ hφ).ne he.symm
  refine ⟨1 - (2 * π * I : ℂ)⁻¹ • (∮ z in C(0, 1), resolvent a z), ?_, ?_⟩
  · intro φ hφ
    have h : φ a ∈ ball (0:ℂ) 1 := by simpa [mem_ball] using l φ hφ
    rw [map_sub, map_one, map_smul, disk_resolvent a gap,
      circleIntegral.integral_sub_inv_of_mem_ball h, smul_eq_mul, inv_mul_cancel₀ two_pi_I_ne_zero,
      sub_self]
  · intro φ hφ
    rw [map_sub, map_one, map_smul, disk_resolvent a gap,
      disk_outside (r φ hφ), smul_zero, sub_zero]

end QuantumSpectral
