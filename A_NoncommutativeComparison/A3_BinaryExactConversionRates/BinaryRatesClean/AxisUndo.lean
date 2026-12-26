import TiltGram

noncomputable section

namespace SphereMoments

open Matrix QCert CircleLimits CongruentForms QuantumCommon BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {D : Type} [Fintype D] [DecidableEq D] {x : D → ℂ}

theorem axis_cancel (u : star x ⬝ᵥ x = 1) (t : ℝ) {m : ℕ} (j : (Fin m → D) → ℂ) :
    tensorPowerMat (axial x t) m *ᵥ (tensorPowerMat (axial x (-t)) m *ᵥ j) = j := by
  rw [mulVec_mulVec, tensorPowerMat_mul, root_axial_cancel u, tensorPowerMat_one, one_mulVec]

theorem axis_undo (u : star x ⬝ᵥ x = 1) (t : ℝ) {m : ℕ} {j : (Fin m → D) → ℂ}
    (h : symmetricWord D m j) :
    ∃ k, symmetricWord D m k ∧ tensorPowerMat (CFC.sqrt ((axial x t)⁻¹)) m *ᵥ k = j := by
  refine ⟨_, symmetric_shift (axial x (t / 2)) h, ?_⟩
  rw [axial_root u, neg_div]
  simpa only [neg_neg] using axis_cancel u (-(t / 2)) j

theorem axis_reverse (u : star x ⬝ᵥ x = 1) (t : ℝ) {m : ℕ} {k : (Fin m → D) → ℂ}
    (h : symmetricWord D m k) :
    ∃ j, symmetricWord D m j ∧ tensorPowerMat (axial x (t / 2)) m *ᵥ j = k :=
  ⟨_, symmetric_shift (axial x (-(t / 2))) h, axis_cancel u (t / 2) k⟩

theorem axis_injective (u : star x ⬝ᵥ x = 1) (t : ℝ) (m : ℕ) :
    Function.Injective (fun j => tensorPowerMat (CFC.sqrt ((axial x t)⁻¹)) m *ᵥ j) := by
  rw [axial_root u, neg_div]
  exact Function.LeftInverse.injective (g := fun j => tensorPowerMat (axial x (t / 2)) m *ᵥ j)
    (fun j => axis_cancel u (t / 2) j)

end SphereMoments

#print axioms SphereMoments.axis_cancel
#print axioms SphereMoments.axis_undo
#print axioms SphereMoments.axis_reverse
#print axioms SphereMoments.axis_injective
