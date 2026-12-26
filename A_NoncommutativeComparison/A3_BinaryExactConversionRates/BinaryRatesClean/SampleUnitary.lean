import RowSample

noncomputable section
namespace SlopeForms
open WordFixed Matrix QuantumCommon QCert BlockDiagMemory JointGrid CongruentForms
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1250000

variable {I L : Type} [Fintype I] [DecidableEq I] {Z : Fin 2 → Sq I}

theorem chart_pair (u v : WordFixed.Charts Z) (hz : ∀ i, IsQuantumState (Z i)) :
    ∃ U : Matrix v.F u.F ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ i s, U * u.form i s = v.form i s * U := by
  let U := v.Hᴴ * u.H
  have a : v.H * U = u.H := chart_cover u v
  have b : u.H * Uᴴ = v.H := by
    simpa only [U, conjTranspose_mul, conjTranspose_conjTranspose] using chart_cover v u
  have l : Uᴴ * U = 1 := by
    rw [show Uᴴ = u.Hᴴ * v.H by simp only [U, conjTranspose_mul, conjTranspose_conjTranspose],
      Matrix.mul_assoc, a, u.hi]
  have r : U * Uᴴ = 1 := by
    change v.Hᴴ * u.H * Uᴴ = 1
    rw [Matrix.mul_assoc, b, v.hi]
  refine ⟨U, l, r, fun i s => ?_⟩
  have e : v.form i s = U * u.form i s * Uᴴ := by
    rw [v.form_restore hz, u.form_restore hz, ← b, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [e, Matrix.mul_assoc _ Uᴴ, l, Matrix.mul_one]

theorem sample_pair (u v : WordFixed.Charts Z) (hz : ∀ i, IsQuantumState (Z i))
    (a : L → Fin 2) (s : L → ℝ) :
    ∃ U : Matrix v.F u.F ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ l, U * (show Sq u.F from (sample u hz a s).val l) =
        (show Sq v.F from (sample v hz a s).val l) * U := by
  obtain ⟨U, h, k, link⟩ := chart_pair u v hz
  exact ⟨U, h, k, fun l => form_sqrt_unitary (chart_definite u hz (a l) (s l))
    (chart_definite v hz (a l) (s l)) h k (link _ _)⟩

end SlopeForms

#print axioms SlopeForms.chart_pair
#print axioms SlopeForms.sample_pair
