import QuantumCommon.SpinChange
import QuantumCommon.SpinImage

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


theorem spin_master (n : ℕ) (W : Matrix (Fin 2) (Fin 2) ℂ) (hw : Wᴴ * W = 1) :
    ∃ Φ : CPTPMap (Fin n → Fin 2) (spinSpace n),
    ∃ Ψ : CPTPMap (spinSpace n) (Fin n → Fin 2),
    ∀ A : Matrix (Fin 2) (Fin 2) ℂ, Aᴴ = A →
    Φ.apply (tensorPowerMat (W * A * Wᴴ) n) = spinImage A n ∧
    Ψ.apply (spinImage A n) = tensorPowerMat (W * A * Wᴴ) n := by
  let F := spinForest n
  obtain ⟨Φ,Ψ,h⟩ := spin_shift_channel F _ (spin_power_unit W hw n)
  refine ⟨Φ,Ψ,fun A ha => ?_⟩
  have hh := h (tensorPowerMat A n) (spinImage A n)
    (fun i => (A.det ^ F.z i) • spinSym A (F.d i))
    (F.act _ _ (spin_sym_acts A ha)) (fun i => spin_image_place F i A)
  rwa [tensorPowerMat_conjTranspose, tensorPowerMat_mul, tensorPowerMat_mul] at hh

theorem spin_universal (n : ℕ) :
    ∃ Φ : CPTPMap (Fin n → Fin 2) (spinSpace n),
    ∃ Ψ : CPTPMap (spinSpace n) (Fin n → Fin 2),
    ∀ A : Matrix (Fin 2) (Fin 2) ℂ, Aᴴ = A →
      Φ.apply (tensorPowerMat A n) = spinImage A n ∧
      Ψ.apply (spinImage A n) = tensorPowerMat A n := by
  simpa only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using
    spin_master n 1 (by simp)

end QuantumCommon
