import QuantumCommon.Transport
import QuantumCommon.Core

/-!
# Fixed auxiliary products and validity of experiments

These statements keep one copy of the same auxiliary experiment on both
sides. Legality of its rows and non-orthogonality remain separate predicates,
as in the two imported definitions of catalytic conversion with a fixed input.
-/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker

variable {h a b c : ℕ}

/-- Finite-dimensional positivity can be tested on real parts provided the
matrix is Hermitian. -/
theorem zero_psd_iff (M : Matrix (Fin a) (Fin a) ℂ) :
    ZeroInterDuality.IsPSD M ↔ M.PosSemidef := by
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

theorem zero_valid_iff (X : ZeroInterDuality.Experiment h a) :
    ZeroInterDuality.IsValidExperiment X ↔ ∀ i, BlockDiagMemory.IsQuantumState (X i) := by
  exact forall_congr' fun i => and_congr (zero_psd_iff (X i)) Iff.rfl

theorem center_valid_iff (X : CatalystCenterPetz.Experiment h a) :
    CatalystCenterPetz.IsValidExperiment X ↔ ∀ i, BlockDiagMemory.IsQuantumState (X i) :=
  zero_valid_iff X

/-- The catalyst label is appended once, after all the input letters. -/
def fixedIndex (d c n : ℕ) : ((Fin n → Fin d) × Fin c) ≃ Fin (d ^ n * c) :=
  (Equiv.prodCongr (wordIndex d n) (Equiv.refl (Fin c))).trans finProdFinEquiv

theorem fixed_matrix_word (A : Matrix (Fin a) (Fin a) ℂ) (K : Matrix (Fin c) (Fin c) ℂ)
    (n : ℕ) :
    (ZeroInterDuality.matTensor (ZeroInterDuality.matTensorPow A n) K).submatrix
        (fixedIndex a c n) (fixedIndex a c n) = tensorPowerMat A n ⊗ₖ K := by
  rw [← zero_power_word]
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [fixedIndex, ZeroInterDuality.matTensor, submatrix_apply, Matrix.of_apply,
    Equiv.trans_apply, Equiv.symm_apply_apply, kronecker_apply]
  rfl

/-- Fixed independent return for all hypotheses in one common channel. -/
theorem zero_fixed_iff (X : ZeroInterDuality.Experiment h a)
    (Y : ZeroInterDuality.Experiment h b) (K : ZeroInterDuality.Experiment h c) (n m : ℕ) :
    ZeroInterDuality.CatalyticConvertibleWith (ZeroInterDuality.expTensorPow X n)
      (ZeroInterDuality.expTensorPow Y m) K ↔
    Exact (fun i => tensorPowerMat (X i) n ⊗ₖ K i)
      (fun i => tensorPowerMat (Y i) m ⊗ₖ K i) := by
  have ht := common_relabel_iff (fixedIndex a c n) (fixedIndex b c m)
    (ZeroInterDuality.expTensor (ZeroInterDuality.expTensorPow X n) K)
    (ZeroInterDuality.expTensor (ZeroInterDuality.expTensorPow Y m) K)
  simp only [ZeroInterDuality.expTensor, ZeroInterDuality.expTensorPow,
    fixed_matrix_word] at ht
  refine Iff.trans ?_ ht
  constructor
  · rintro ⟨Φ, hΦ⟩
    exact ⟨{ krausLen := Φ.r, kraus := Φ.K, trace_preserving := Φ.trace_preserving }, hΦ⟩
  · rintro ⟨Φ, hΦ⟩
    exact ⟨⟨Φ.krausLen, Φ.kraus, Φ.trace_preserving⟩, hΦ⟩

/-- The catalyst-center package uses the same fixed independent product return. -/
theorem center_fixed_iff (X : CatalystCenterPetz.Experiment h a)
    (Y : CatalystCenterPetz.Experiment h b) (K : CatalystCenterPetz.Experiment h c) (n m : ℕ) :
    CatalystCenterPetz.CatalyticConvertibleWith (CatalystCenterPetz.expTensorPow X n)
      (CatalystCenterPetz.expTensorPow Y m) K ↔
    Exact (fun i => tensorPowerMat (X i) n ⊗ₖ K i)
      (fun i => tensorPowerMat (Y i) m ⊗ₖ K i) := by
  rw [← zero_fixed_iff X Y K n m]
  simp only [CatalystCenterPetz.CatalyticConvertibleWith, CatalystCenterPetz.ExactConvertible,
    CatalystCenterPetz.expTensor, CatalystCenterPetz.expTensorPow, center_power_zero,
    ZeroInterDuality.CatalyticConvertibleWith, ZeroInterDuality.ExactConvertible,
    ZeroInterDuality.expTensor, ZeroInterDuality.expTensorPow]
  constructor
  · rintro ⟨Φ, hΦ⟩
    exact ⟨⟨Φ.r, Φ.K, Φ.trace_preserving⟩, hΦ⟩
  · rintro ⟨Φ, hΦ⟩
    exact ⟨⟨Φ.r, Φ.K, Φ.trace_preserving⟩, hΦ⟩

end QuantumCommon
