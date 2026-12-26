import QuantumCommon.TensorRange
import QuantumCommon.MemoryCriterion

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]

/-- One and the same branch accommodates the entire cyclic space. -/
theorem orbit_common_branch (L : τ → Matrix ι ι ℂ) (a b : ι)
    (hu : ∑ j, L j * (L j)ᴴ = 1)
    (he : ∀ j, L j * single a b 1 = single a b 1 * L j) :
    ∃ j, ∀ M : Matrix ι ι ℂ, L j * M = M * L j →
      M *ᵥ Pi.single a 1 ∈ LinearMap.range (L j).mulVecLin := by
  have hh : ∃ j y, L j b y ≠ 0 := by
    by_contra! h
    have hb := congrArg (fun X : Matrix ι ι ℂ => X b b) hu
    simp [Matrix.sum_apply,Matrix.mul_apply,h] at hb
  obtain ⟨j,y,h⟩ := hh
  have hcol : (L j * single a b 1) *ᵥ Pi.single y 1 = L j b y • Pi.single a 1 := by
    rw [he,mulVec_single_one]
    funext x
    by_cases hx : x = a
    · subst x
      simp [Matrix.single_mul_apply_same]
    · simp [Matrix.single_mul_apply_of_ne _ _ _ _ _ hx,Pi.single_eq_of_ne hx]
  refine ⟨j, fun M hm => ⟨(L j b y)⁻¹ • (M *ᵥ (single a b 1 *ᵥ Pi.single y 1)), ?_⟩⟩
  change L j *ᵥ _ = _
  rw [mulVec_smul,mulVec_mulVec _ (L j) M,hm,← mulVec_mulVec,
    mulVec_mulVec _ (L j), hcol,mulVec_smul,inv_smul_smul₀ h]

end QuantumCommon
