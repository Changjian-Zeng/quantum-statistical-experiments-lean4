import NxCrossMask

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert CentralTargetRates SupportCompletion
open DirectionalCalibration SymmetricCondition Filter Topology CatalystCenterPetz
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ENNReal

variable {m n k l : ℕ} {r a : ℝ} {T I D : Type}
    [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {X : T → Sq I} {Y P : T → Sq D} {σ : Sq D} {A B : Set T}
local notation "W" => Fin m → D
local notation "R" => Fin n → I

theorem cross_cp_mem (F : CPMap I D) {Z : Sq I} (hz : Z.PosSemidef)
    (k : Fin F.krausLen) {x : I → ℂ} (hx : x ∈ LinearMap.range Z.mulVecLin) :
    F.kraus k *ᵥ x ∈ LinearMap.range (F.apply Z).mulVecLin := by
  by_cases h : x = 0
  · rw [h,Matrix.mulVec_zero]
    exact Submodule.zero_mem _
  obtain ⟨c,hc,hz'⟩ := exists_pos_smul_vecProj_le_of_mem_range hz hx h
  have hh := loewnerLE_conjTranspose_mul_mul hz' (F.kraus k)
  rw [Matrix.mul_smul,Matrix.smul_mul,vecProj,Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul,← Matrix.star_mulVec] at hh
  apply mem_range_of_pos_smul_vecProj_le (F.apply_posSemidef hz) hc
  apply loewnerLE_trans hh
  rw [loewnerLE_iff_le,CPMap.apply]
  exact single_le_sum (f := fun t => F.kraus t * Z * (F.kraus t)ᴴ)
    (fun t _ => (hz.mul_mul_conjTranspose_same _).nonneg) (mem_univ k)

theorem cross_rare (F : CPMap R W)
    (hx : ∀ i, IsQuantumState (X i))
    (hf : ∀ i, RareProj (P i) m l * F.apply (Tens n (X i)) = F.apply (Tens n (X i)))
    (k : Fin F.krausLen) {x : I → ℂ} (h : InCommon X A x) :
    ∀ i ∈ A, F.kraus k *ᵥ wordVec x n ∈ rareSpace (P i) m l := by
  intro i hi
  exact fixed_range _ _ (hf i)
    (cross_cp_mem F (tensorPowerMat_isQuantumState (hx i) n).1 k (wordVec_mem (h i hi) n))

omit [DecidableEq I] in
theorem cross_unit (h : Crosses X A B) :
    ∃ u v : I → ℂ, InCommon X A u ∧ InCommon X B v ∧
      star u ⬝ᵥ u = 1 ∧ star v ⬝ᵥ v = 1 ∧ star u ⬝ᵥ v ≠ 0 := by
  obtain ⟨x,y,hx,hy,he⟩ := h
  obtain ⟨a,ha,_,hu⟩ := unit_scale x (by intro e; simp [e] at he)
  obtain ⟨b,hb,_,hv⟩ := unit_scale y (by intro e; simp [e] at he)
  refine ⟨a • x,b • y,fun i hi => Submodule.smul_mem _ _ (hx i hi),
    fun i hi => Submodule.smul_mem _ _ (hy i hi),hu,hv,?_⟩
  rw [star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  exact mul_ne_zero (star_ne_zero.mpr ha.ne') (mul_ne_zero hb.ne' he)

omit [DecidableEq D] in
theorem cross_original (h : Crosses (fun i => Ortho (LinearMap.range (Y i).mulVecLin)) A B) :
    Crosses Y A B := by
  obtain ⟨x,y,hx,hy,he⟩ := h
  exact ⟨x,y,fun i hi => (ortho_spec _).2.2.le (hx i hi),
    fun i hi => (ortho_spec _).2.2.le (hy i hi),he⟩

end NoncommutingTargetRates
