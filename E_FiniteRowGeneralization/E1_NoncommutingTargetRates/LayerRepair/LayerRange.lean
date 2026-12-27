import OrbitConversion

/-! Support inclusions for product inputs, linear corrections and common channels. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped Kronecker

variable {ι I J : Type} [Fintype I] [Fintype J]

private theorem layer_factor {A B : Sq I}
    (h : LinearMap.range A.mulVecLin ≤ LinearMap.range B.mulVecLin) :
    ∃ R : Sq I, B * R = A := by
  classical
  have hc (j : I) : ∃ v, B *ᵥ v = A.col j := by
    apply h
    exact ⟨Pi.single j 1,Matrix.mulVec_single_one A j⟩
  choose v hv using hc
  exact ⟨Matrix.of fun i j => v j i, Matrix.ext fun i j => congrFun (hv j) i⟩

theorem layer_range_kron {A B : Sq I} {C D : Sq J}
    (h : LinearMap.range A.mulVecLin ≤ LinearMap.range B.mulVecLin)
    (g : LinearMap.range C.mulVecLin ≤ LinearMap.range D.mulVecLin) :
    LinearMap.range (A ⊗ₖ C).mulVecLin ≤ LinearMap.range (B ⊗ₖ D).mulVecLin := by
  obtain ⟨R,hr⟩ := layer_factor h
  obtain ⟨S,hs⟩ := layer_factor g
  rintro _ ⟨v,rfl⟩
  refine ⟨(R ⊗ₖ S) *ᵥ v,?_⟩
  rw [mulVecLin_apply,mulVec_mulVec,← mul_kronecker_mul,hr,hs,mulVecLin_apply]

theorem layer_range_linear {A B C : Sq I}
    (h : LinearMap.range A.mulVecLin ≤ LinearMap.range C.mulVecLin)
    (g : LinearMap.range B.mulVecLin ≤ LinearMap.range C.mulVecLin) (a b : ℝ) :
    LinearMap.range (a • A + b • B).mulVecLin ≤ LinearMap.range C.mulVecLin := by
  rintro _ ⟨v,rfl⟩
  rw [mulVecLin_apply,add_mulVec,smul_mulVec,smul_mulVec,← Complex.coe_smul,← Complex.coe_smul b]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (h ⟨v,rfl⟩))
    (Submodule.smul_mem _ _ (g ⟨v,rfl⟩))

variable [DecidableEq I] [DecidableEq J] {X : ι → Sq I} {Y : ι → Sq J}

theorem layer_exact_range (hx : ∀ i, IsQuantumState (X i)) (he : Exact X Y)
    {i j : ι} (h : LinearMap.range (X i).mulVecLin ≤ LinearMap.range (X j).mulVecLin) :
    LinearMap.range (Y i).mulVecLin ≤ LinearMap.range (Y j).mulVecLin := by
  obtain ⟨Φ,eq⟩ := he
  rw [← eq i,← eq j]
  exact channel_range_mono Φ (hx i).1 (hx j).1 h

/-- Keeping one output copy suffices. The input length can be zero. -/
theorem layer_block_range (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    {n m : ℕ} (hm : 0 < m) (p : plainBlocks X Y n m)
    {i j : ι} (h : LinearMap.range (X i).mulVecLin ≤ LinearMap.range (X j).mulVecLin) :
    LinearMap.range (Y i).mulVecLin ≤ LinearMap.range (Y j).mulVecLin := by
  have he := (plain_one_iff X Y n).mp
    (exact_trans p (discard_power Y (fun k => (hy k).2) hm))
  exact (block_support_tests (fun k => (hx k).1) he).2.1 i j h

end QuantumCommon
