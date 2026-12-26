import QuantumCommon.Core
import QuantumUnified.Basic

/-! Compatibility of positivity, density and faithful states on finite matrix spaces. -/
namespace QuantumCommon
open Matrix
open scoped MatrixOrder ComplexOrder

variable {a h : ℕ}

/-- The Hermitian condition makes the real quadratic form test sufficient. -/
theorem unified_psd_iff (M : Matrix (Fin a) (Fin a) ℂ) :
    QuantumUnified.IsPSD M ↔ M.PosSemidef := by
  constructor
  · rintro ⟨hM, hq⟩
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hM, fun v => ?_⟩
    rw [Complex.nonneg_iff]
    refine ⟨hq v, ?_⟩
    have he : star (star v ⬝ᵥ (M *ᵥ v)) = star v ⬝ᵥ (M *ᵥ v) := by
      calc
        _ = star (M *ᵥ v) ⬝ᵥ v := (star_dotProduct (M *ᵥ v) v).symm
        _ = (star v ᵥ* Mᴴ) ⬝ᵥ v := by rw [star_mulVec]
        _ = star v ⬝ᵥ (Mᴴ *ᵥ v) := (dotProduct_mulVec _ _ _).symm
        _ = _ := by rw [hM.eq]
    have hi := congrArg Complex.im he
    simp only [RCLike.star_def, Complex.conj_im] at hi
    linarith
  · intro hm
    exact ⟨hm.isHermitian, fun v => hm.re_dotProduct_nonneg v⟩

theorem unified_pd_iff (M : Matrix (Fin a) (Fin a) ℂ) :
    QuantumUnified.IsPD M ↔ M.PosDef := by
  constructor
  · intro hM
    have hp := (unified_psd_iff M).mp hM.isPSD
    apply Matrix.PosDef.of_dotProduct_mulVec_pos hM.1
    intro v hv
    rw [Complex.pos_iff]
    exact ⟨hM.2 v hv, (Complex.nonneg_iff.mp (hp.dotProduct_mulVec_nonneg v)).2⟩
  · intro hp
    exact ⟨hp.isHermitian, fun v hv => hp.re_dotProduct_pos hv⟩

theorem unified_density_iff (M : Matrix (Fin a) (Fin a) ℂ) :
    QuantumUnified.IsDensityMatrix M ↔ BlockDiagMemory.IsQuantumState M :=
  and_congr (unified_psd_iff M) Iff.rfl

theorem unified_faithful_state_iff (M : Matrix (Fin a) (Fin a) ℂ) :
    QuantumUnified.IsFaithfulState M ↔ BlockDiagMemory.IsFaithfulState M :=
  and_congr (unified_pd_iff M) Iff.rfl

theorem unified_valid_iff (X : QuantumUnified.Experiment h a) :
    QuantumUnified.IsValidExperiment X ↔ ∀ i, BlockDiagMemory.IsQuantumState (X i) :=
  forall_congr' fun i => unified_density_iff (X i)

theorem unified_faithful_iff (X : QuantumUnified.Experiment h a) :
    QuantumUnified.IsFaithfulExperiment X ↔ ∀ i, BlockDiagMemory.IsFaithfulState (X i) :=
  forall_congr' fun i => unified_faithful_state_iff (X i)

end QuantumCommon
