import LineMinimum

noncomputable section
namespace SphereCalculus
open Matrix SphereMoments CircleLimits MeasureTheory
open scoped MatrixOrder

variable {D : Type} [Fintype D] [DecidableEq D] {x : D → ℂ} {B : (D → ℂ) → ℝ}

theorem pull_nonzero (u : star x ⬝ᵥ x = 1) (t : ℝ) {z : D → ℂ} (n : z ≠ 0) :
    shifted (axial x t) z ≠ 0 := by
  intro h
  rw [shifted, axial_root u, neg_div] at h
  have e := congrArg (fun w => axial x (t / 2) *ᵥ w) h
  rw [mulVec_mulVec, root_axial_cancel u, one_mulVec, mulVec_zero] at e
  exact n e

theorem pull_scale (s : QuadraticScale B) (x : D → ℂ) (t : ℝ) :
    QuadraticScale (pulled B x t) := by
  intro r h z
  simp only [pulled, shifted, mulVec_smul, s r h]

theorem pull_phase (p : ∀ z, ∀ c : ℂ, ‖c‖ = 1 → B (c • z) = B z)
    (x : D → ℂ) (t : ℝ) : Invariant (pulled B x t) := by
  intro z _ c h
  simp only [pulled, shifted, mulVec_smul, p _ c h]

theorem pull_line (l : ∀ z v : D → ℂ, (∀ c : ℂ, z + c • v ≠ 0) →
    Real.log (B z) ≤ ∫ w, Real.log (B (z + w () • v)) ∂directions Unit)
    (u : star x ⬝ᵥ x = 1) (t : ℝ) : LineMean (pulled B x t) := by
  intro z v _ h
  have e (c : ℂ) : shifted (axial x t) (z + c • v) =
      shifted (axial x t) z + c • shifted (axial x t) v := by
    rw [shifted, mulVec_add, mulVec_smul]
    rfl
  simp only [pulled, e]
  exact l _ _ fun c => e c ▸ pull_nonzero u t (h c)

end SphereCalculus

#print axioms SphereCalculus.pull_nonzero
#print axioms SphereCalculus.pull_scale
#print axioms SphereCalculus.pull_phase
#print axioms SphereCalculus.pull_line
