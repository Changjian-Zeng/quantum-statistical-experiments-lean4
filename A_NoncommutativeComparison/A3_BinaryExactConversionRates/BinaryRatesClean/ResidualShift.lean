import ResidualData

noncomputable section
namespace SphereMoments
open Matrix QCert CircleLimits BlockDiagMemory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {D : Type} [Fintype D] [DecidableEq D] {B : (D → ℂ) → ℝ} {x z : D → ℂ}

theorem pulled_cont (b : Continuous B) (x : D → ℂ) (t : ℝ) :
    Continuous (pulled B x t) := by
  have c : Continuous (shifted (axial x t)) := by
    unfold shifted mulVec dotProduct
    fun_prop
  exact b.comp c

theorem pulled_pos (s : QuadraticScale B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (u : star x ⬝ᵥ x = 1) (t : ℝ) (z : D → ℂ) (v : star z ⬝ᵥ z = 1) :
    0 < pulled B x t z :=
  scale_positive s p (shifted_ne (axial_pos u t) v)

theorem residual_shift (s : QuadraticScale B) (u : star x ⬝ᵥ x = 1)
    (v : star z ⬝ᵥ z = 1) (t : ℝ) (m : ℕ) (j k : (Fin m → D) → ℂ) :
    residual B x t m j k (direction (axial x t) z) =
      residual (pulled B x t) x 0 m (tensorPowerMat (CFC.sqrt ((axial x t)⁻¹)) m *ᵥ j)
        (tensorPowerMat (CFC.sqrt ((axial x t)⁻¹)) m *ᵥ k) z := by
  obtain ⟨d, b⟩ := direction_coeff u v t
  have e := direction_amplitude s (axial_pos u t) v m
  rw [residual, d, b, e, e, mulVec_add, mulVec_smul, residual, pulled]

end SphereMoments

#print axioms SphereMoments.pulled_cont
#print axioms SphereMoments.pulled_pos
#print axioms SphereMoments.residual_shift
