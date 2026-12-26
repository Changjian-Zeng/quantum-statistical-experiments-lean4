import QuantumCommon.Core

/-! Support transport for Kraus operators and a common channel. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {ι ο : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]

/-- Every Kraus branch maps the input support into the output support. -/
theorem kraus_mem_range (Φ : CPTPMap ι ο) {A : Matrix ι ι ℂ} (ha : A.PosSemidef)
    (k : Fin Φ.krausLen) {v : ι → ℂ} (hv : v ∈ LinearMap.range A.mulVecLin) :
    Φ.kraus k *ᵥ v ∈ LinearMap.range (Φ.apply A).mulVecLin := by
  by_cases hz : v = 0
  · rw [hz, Matrix.mulVec_zero]
    exact Submodule.zero_mem _
  obtain ⟨c, hc, hdom⟩ := exists_pos_smul_vecProj_le_of_mem_range ha hv hz
  have hconj := loewnerLE_conjTranspose_mul_mul hdom (Φ.kraus k)
  rw [Matrix.mul_smul, Matrix.smul_mul, vecProj, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, ← Matrix.star_mulVec] at hconj
  apply mem_range_of_pos_smul_vecProj_le (Φ.apply_posSemidef ha) hc
  apply loewnerLE_trans hconj
  rw [loewnerLE_iff_le, CPTPMap.apply, CPMap.apply]
  exact Finset.single_le_sum
    (f := fun t => Φ.kraus t * A * (Φ.kraus t)ᴴ)
    (fun t _ => Matrix.nonneg_iff_posSemidef.mpr (ha.mul_mul_conjTranspose_same _))
    (Finset.mem_univ k)

/-- A common channel preserves support inclusion, without a full-rank assumption. -/
theorem channel_range_mono (Φ : CPTPMap ι ο) {A B : Matrix ι ι ℂ}
    (_ha : A.PosSemidef) (hb : B.PosSemidef)
    (h : LinearMap.range A.mulVecLin ≤ LinearMap.range B.mulVecLin) :
    LinearMap.range (Φ.apply A).mulVecLin ≤ LinearMap.range (Φ.apply B).mulVecLin := by
  rintro _ ⟨v, rfl⟩
  change Φ.apply A *ᵥ v ∈ _
  change (∑ k, Φ.kraus k * A * (Φ.kraus k)ᴴ) *ᵥ v ∈ _
  rw [Matrix.sum_mulVec]
  apply Submodule.sum_mem
  intro k _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact kraus_mem_range Φ hb k (h ⟨_, rfl⟩)

end QuantumCommon
