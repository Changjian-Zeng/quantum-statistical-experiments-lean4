import ShellRadial
import DirectionPoint

noncomputable section
namespace SphereMoments
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

variable [DecidableEq D] [Nonempty D]

omit [DecidableEq D] [Nonempty D] in
theorem shell_quad_pos {A : Sq D} (h : A.PosDef) (v : Shell D) :
    0 < quad A (shellVec v) := by
  have n : shellVec v ≠ 0 := by
    intro e
    have k := shell_one v
    simp [e] at k
  exact (Complex.pos_iff.mp (h.dotProduct_mulVec_pos n)).1

theorem gaussian_shift {A : Sq D} (h : A.PosDef) (f : (D → ℂ) → ℝ)
    (i : Integrable (fun v => f (direction A (shellVec v))) (shellArea D)) :
    Integrable (fun v => f (shellVec v) / quad A (shellVec v) ^ Fintype.card D) (shellArea D) ∧
    A.det.re * (∫ v, f (shellVec v) / quad A (shellVec v) ^ Fintype.card D ∂shellArea D) =
      ∫ v, f (direction A (shellVec v)) ∂shellArea D := by
  let F := fun z : Space D => Real.exp (-(quad A z.ofLp)) * f (rayUnit z)
  let U := realAction (CFC.sqrt (A⁻¹))
  have q (v : Shell D) (r : ℝ) (p : 0 < r) :
      F (U (r • v.val)) = Real.exp (-(r^2)) * f (direction A (shellVec v)) := by
    unfold F U
    rw [quad_shift h,ray_unit_shift h v p]
  have it : Integrable (fun z => F (U z)) (baseVol D) := shell_integrable i q
  have orig := (shift_integrable h F).mp it
  obtain ⟨le,eq⟩ := shell_radial (s := fun v : Shell D => f (shellVec v)) orig
    (shell_quad_pos h) (by
      intro v r p
      unfold F
      rw [ray_unit_shell v p, ofLp_smul,quad_scale,mul_comm (r^2)]
      rfl)
  have rt := (shell_radial (q := fun _ => 1) (s := fun v => f (direction A (shellVec v)))
    it (fun _ => one_pos) (by intro v r p; rw [one_mul]; exact q v r p)).2
  simp only [one_pow,div_one] at rt
  refine ⟨le,?_⟩
  apply (mul_left_cancel₀ (ray_mass_pos D).ne')
  rw [mul_left_comm,← eq,← rt]
  exact (shift_integral h F).symm

end SphereMoments
#print axioms SphereMoments.shell_quad_pos
#print axioms SphereMoments.gaussian_shift
