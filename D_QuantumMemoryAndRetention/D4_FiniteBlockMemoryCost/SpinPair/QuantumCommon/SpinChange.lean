import QuantumCommon.SpinBuild
import QuantumCommon.SpinChannels
import QuantumCommon.SpinRecordAction
import QuantumCommon.SpinSym

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


variable {n : ℕ}

theorem spin_power_unit {G : Type} [Fintype G] [DecidableEq G]
    (U : Matrix G G ℂ) (hu : Uᴴ * U = 1) (n : ℕ) :
    (tensorPowerMat U n)ᴴ * tensorPowerMat U n = 1 := by
  rw [tensorPowerMat_conjTranspose,tensorPowerMat_mul,hu,tensorPowerMat_one]

theorem spin_shift_channel (F : SpinForest n)
    (S : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (hs : Sᴴ * S = 1) :
    ∃ Φ : CPTPMap (Fin n → Fin 2) (spinSpace n),
    ∃ Ψ : CPTPMap (spinSpace n) (Fin n → Fin 2),
    ∀ (X : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
      (Z : Matrix (spinSpace n) (spinSpace n) ℂ)
      (D : ∀ i, Matrix (Fin (F.d i+1)) (Fin (F.d i+1)) ℂ),
      (∀ i, X * F.U i = F.U i * D i) →
      (∀ i, Z * spinPlace F i = spinPlace F i * ((spinMult n (F.z i) : ℂ) • D i)) →
      Φ.apply (S * X * Sᴴ) = Z ∧ Ψ.apply Z = S * X * Sᴴ := by
  have hu (i : F.I) : (S * F.U i)ᴴ * (S * F.U i) = 1 := by
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Sᴴ,hs,
      Matrix.one_mul,F.unit]
  have hf : (∑ i, (S * F.U i) * (S * F.U i)ᴴ) = 1 := by
    calc
      _ = S * (∑ i, F.U i * (F.U i)ᴴ) * Sᴴ := by
        rw [Matrix.mul_sum,Matrix.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
      _ = _ := by rw [F.full, Matrix.mul_one, mul_eq_one_comm.mp hs]
  have hm (i : F.I) : 0 < (spinMult n (F.z i):ℝ) := by
    rw [spin_mult_real _ _ (spin_forest_le F i)]
    exact spin_mult_pos (spin_forest_le F i)
  obtain ⟨Φ,Ψ,hh⟩ := spin_channels F.d (fun i => S * F.U i) (spinPlace F)
    (fun i => (spinMult n (F.z i):ℝ)) hu (spin_place_unit F) hf hm
    (by simpa only [Complex.ofReal_natCast] using spin_place_full F)
  refine ⟨Φ,Ψ,fun X Z D hx hz => hh _ _ D (fun i => ?_) ?_⟩
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc Sᴴ,hs,Matrix.one_mul,Matrix.mul_assoc,
      hx,Matrix.mul_assoc]
  · simpa only [Complex.ofReal_natCast] using hz

end QuantumCommon
