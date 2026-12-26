import QuantumCommon.Sufficient

/-! Every nonzero complex subspace is the exact support of a density operator. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem finite_support_sum (s : Finset (ι → ℂ)) :
    LinearMap.range (∑ v ∈ s, vecProj v).mulVecLin = Submodule.span ℂ (↑s : Set (ι → ℂ)) := by
  have hp : (∑ v ∈ s, vecProj v).PosSemidef :=
    Matrix.posSemidef_sum _ fun i _ => vecProj_posSemidef i
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.sum_mulVec]
    apply Submodule.sum_mem
    intro w hw
    rw [vecProj, Matrix.vecMulVec_mulVec]
    have h : MulOpposite.op (star w ⬝ᵥ v) • w = (star w ⬝ᵥ v) • w := by
      ext i
      exact mul_comm _ _
    rw [h]
    exact Submodule.smul_mem (Submodule.span ℂ (↑s : Set (ι → ℂ))) (star w ⬝ᵥ v) (Submodule.subset_span hw)
  · apply Submodule.span_le.mpr
    intro w hw
    apply mem_range_of_pos_smul_vecProj_le hp (c := 1) one_pos
    rw [Complex.ofReal_one, one_smul, loewnerLE_iff_le]
    exact Finset.single_le_sum (f := vecProj) (fun x _ => (vecProj_posSemidef x).nonneg) hw

theorem density_with_support (V : Submodule ℂ (ι → ℂ)) (hne : V ≠ ⊥) :
    ∃ A : Matrix ι ι ℂ, IsQuantumState A ∧ LinearMap.range A.mulVecLin = V := by
  classical
  obtain ⟨s,hs⟩ := IsNoetherian.noetherian V
  let A := ∑ v ∈ s, vecProj v
  have hp : A.PosSemidef := Matrix.posSemidef_sum _ fun i _ => vecProj_posSemidef i
  have hV : LinearMap.range A.mulVecLin = V := (finite_support_sum s).trans hs
  have ht : A.trace ≠ 0 := by
    intro he
    have hz : A = 0 := le_antisymm (by
      have h := (loewnerLE_iff_le _ _).mp (psd_le_trace_re_smul_one hp)
      simpa [he] using h) hp.nonneg
    apply hne
    rw [← hV,hz]
    simp
  refine ⟨A.trace⁻¹ • A,⟨?_,?_⟩,?_⟩
  · exact hp.smul (inv_nonneg.mpr hp.trace_nonneg)
  · rw [Matrix.trace_smul,smul_eq_mul,inv_mul_cancel₀ ht]
  · rw [← hV]
    apply le_antisymm
    · rintro _ ⟨v,rfl⟩
      rw [Matrix.mulVecLin_apply, Matrix.smul_mulVec]
      exact Submodule.smul_mem _ _ ⟨v,rfl⟩
    · rintro _ ⟨v,rfl⟩
      refine ⟨A.trace • v, ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.smul_mulVec, Matrix.mulVec_smul,
        inv_smul_smul₀ ht]
      rfl

end QuantumCommon
