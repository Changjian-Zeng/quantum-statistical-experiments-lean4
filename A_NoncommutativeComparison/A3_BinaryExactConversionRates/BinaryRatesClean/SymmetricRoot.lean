import SphereData

noncomputable section
namespace CircleLimits
open Matrix QCert CongruentForms QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {D : Type} [Fintype D] [DecidableEq D]

theorem symmetric_shift (B : Sq D) {m : ℕ} {j : (Fin m → D) → ℂ}
    (v : symmetricWord D m j) : symmetricWord D m (tensorPowerMat B m *ᵥ j) := by
  obtain ⟨w, rfl⟩ := v
  have e : symColumn D m * symAct B m = tensorPowerMat B m * symColumn D m := sym_range B m
  exact ⟨symAct B m *ᵥ w, by rw [mulVec_mulVec, mulVec_mulVec, e]⟩

theorem root_component {A : Sq D} (h : A.PosDef) (m : ℕ) (j : (Fin m → D) → ℂ) :
    (star (tensorPowerMat (CFC.sqrt (A⁻¹)) m *ᵥ j) ⬝ᵥ
      (tensorPowerMat (CFC.sqrt (A⁻¹)) m *ᵥ j)).re = component A⁻¹ m j := by
  rw [← jdGram_pull, tensorPowerMat_conjTranspose, form_root_self,
    tensorPowerMat_mul, CFC.sqrt_mul_sqrt_self _ h.inv.posSemidef.nonneg]
  rfl

end CircleLimits

#print axioms CircleLimits.symmetric_shift
#print axioms CircleLimits.root_component
