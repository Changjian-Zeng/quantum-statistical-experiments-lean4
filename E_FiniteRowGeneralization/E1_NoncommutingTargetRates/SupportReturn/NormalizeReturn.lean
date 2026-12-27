import Base
import QuantumCommon.Core

/-! Orthogonal compression of a state onto a subspace of its support. -/

namespace QuantumCommon
open QCert Matrix BlockDiagMemory WithLp
open scoped ComplexOrder

variable {I : Type} [Fintype I] {E : Submodule ℂ (I → ℂ)} {P K A : Sq I}

theorem exists_return_projection (E : Submodule ℂ (I → ℂ)) :
    ∃ P : Sq I, P.IsHermitian ∧ P * P = P ∧ LinearMap.range P.mulVecLin = E := by
  classical
  let U : Submodule ℂ (EuclideanSpace ℂ I) :=
    E.comap (WithLp.linearEquiv 2 ℂ (I → ℂ)).toLinearMap
  let P : Sq I := Matrix.toEuclideanLin.symm U.starProjection.toLinearMap
  have eval (v : I → ℂ) : P *ᵥ v = ofLp (U.starProjection (toLp 2 v)) :=
    congrArg (fun L : EuclideanSpace ℂ I →ₗ[ℂ] EuclideanSpace ℂ I =>
      ofLp (L (toLp 2 v))) (Matrix.toEuclideanLin.apply_symm_apply U.starProjection.toLinearMap)
  have into (v : I → ℂ) : P *ᵥ v ∈ E := by
    rw [eval]
    exact U.starProjection_apply_mem _
  have fix (v : I → ℂ) (hv : v ∈ E) : P *ᵥ v = v := by
    rw [eval,Submodule.starProjection_eq_self_iff.mpr (show toLp 2 v ∈ U from hv)]
  refine ⟨P,?_,?_,le_antisymm ?_ (fun v hv => ⟨v,fix v hv⟩)⟩
  · rw [← Matrix.isSymmetric_toEuclideanLin_iff]
    unfold P
    rw [LinearEquiv.apply_symm_apply]
    exact U.starProjection_isSymmetric
  · apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec,fix _ (into _)]
  · rintro _ ⟨v,rfl⟩
    exact into v

theorem return_projection_fix (hid : P * P = P) (hr : LinearMap.range P.mulVecLin = E)
    {v : I → ℂ} (hv : v ∈ E) : P *ᵥ v = v := by
  rw [← hr] at hv
  obtain ⟨w, rfl⟩ := hv
  change P *ᵥ (P *ᵥ w) = P *ᵥ w
  rw [mulVec_mulVec, hid]

theorem return_projection_mul (hid : P * P = P) (hr : LinearMap.range P.mulVecLin = E)
    (ha : LinearMap.range A.mulVecLin ≤ E) : P * A = A := by
  classical
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec]
  exact return_projection_fix hid hr (ha ⟨_, rfl⟩)

/-- Compression keeps every direction of the chosen subspace, even for singular states. -/
theorem return_compression_range (hp : P.IsHermitian) (hid : P * P = P)
    (hr : LinearMap.range P.mulVecLin = E) (hk : K.PosSemidef)
    (hle : E ≤ LinearMap.range K.mulVecLin) :
    LinearMap.range (P * K * P).mulVecLin = E := by
  classical
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    rw [← hr]
    refine ⟨(K * P) *ᵥ v, ?_⟩
    change P *ᵥ ((K * P) *ᵥ v) = (P * K * P) *ᵥ v
    rw [mulVec_mulVec, Matrix.mul_assoc]
  · intro v hv
    by_cases hz : v = 0
    · rw [hz]
      exact Submodule.zero_mem _
    obtain ⟨c, hc, hdom⟩ := exists_pos_smul_vecProj_le_of_mem_range hk (hle hv) hz
    have hcut := loewnerLE_conjTranspose_mul_mul hdom P
    rw [Matrix.mul_smul, Matrix.smul_mul, vecProj, Matrix.mul_vecMulVec,
      Matrix.vecMulVec_mul, ← Matrix.star_mulVec, return_projection_fix hid hr hv, hp.eq] at hcut
    have hpos := hk.mul_mul_conjTranspose_same P
    rw [hp.eq] at hpos
    exact mem_range_of_pos_smul_vecProj_le hpos hc hcut

private theorem return_normalize_support (ha : A.PosSemidef)
    (hr : LinearMap.range A.mulVecLin = E) (hne : E ≠ ⊥) :
    ∃ α : ℂ, IsQuantumState (α • A) ∧ LinearMap.range (α • A).mulVecLin = E := by
  classical
  have hn : A.trace ≠ 0 := by
    intro hz
    apply hne
    rw [← hr, ha.trace_eq_zero_iff.mp hz]
    simp
  have hα : (0 : ℂ) ≤ A.trace⁻¹ := by
    have ht : A.trace = (A.trace.re : ℂ) := Complex.ext rfl (posSemidef_trace_im_zero ha)
    rw [ht, ← Complex.ofReal_inv]
    exact_mod_cast inv_nonneg.mpr (posSemidef_trace_re_nonneg ha)
  refine ⟨A.trace⁻¹, ⟨ha.smul hα, ?_⟩, ?_⟩
  · rw [trace_smul, smul_eq_mul, inv_mul_cancel₀ hn]
  · rw [← hr]
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      refine ⟨A.trace⁻¹ • v, ?_⟩
      change A *ᵥ (A.trace⁻¹ • v) = (A.trace⁻¹ • A) *ᵥ v
      rw [mulVec_smul, smul_mulVec]
    · rintro _ ⟨v, rfl⟩
      refine ⟨A.trace • v, ?_⟩
      change (A.trace⁻¹ • A) *ᵥ (A.trace • v) = A *ᵥ v
      rw [smul_mulVec, mulVec_smul, smul_smul, inv_mul_cancel₀ hn, one_smul]

/-- The compressed state can be normalized exactly on any nonzero subspace of its support. -/
theorem normalize_return (hp : P.IsHermitian) (hid : P * P = P)
    (hr : LinearMap.range P.mulVecLin = E) (hk : IsQuantumState K)
    (hne : E ≠ ⊥) (hle : E ≤ LinearMap.range K.mulVecLin) :
    ∃ α : ℂ, IsQuantumState (α • (P * K * P)) ∧
      LinearMap.range (α • (P * K * P)).mulVecLin = E := by
  have hpos := hk.1.mul_mul_conjTranspose_same P
  rw [hp.eq] at hpos
  exact return_normalize_support hpos (return_compression_range hp hid hr hk.1 hle) hne

end QuantumCommon
