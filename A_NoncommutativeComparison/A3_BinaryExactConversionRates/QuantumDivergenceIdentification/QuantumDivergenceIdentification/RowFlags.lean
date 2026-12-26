import QuantumDivergenceIdentification.Classification
import Blocks
noncomputable section
namespace QuantumDivergenceIdentification
open DivergenceBarycenter NestOrder Matrix QuantumCommon QCert BlockDiagMemory NestTensor
open scoped ENNReal Kronecker MatrixOrder ComplexOrder
open ArcRates WordFixed
set_option maxHeartbeats 900000

def rowFlag (p : ℝ) (hp : p ∈ Set.Ioo (0:ℝ) 1) (x y : Rows) : Rows where
  D := x.D ⊕ y.D
  val i := blk (p • x.val i) ((1-p) • y.val i)
  state i := by
    refine ⟨blk_posSemidef ((x.state i).1.smul hp.1.le)
      ((y.state i).1.smul (sub_nonneg.mpr hp.2.le)),?_⟩
    rw [blk_trace,trace_smul,trace_smul,(x.state i).2,(y.state i).2,← add_smul]
    simp

abbrev Sector (u : Rows) := {x : Rows // profile u ≤ profile x}

variable {I J : Type} [Fintype I] [Fintype J]

private theorem block_inclusion {A B : Sq I} {C D : Sq J} {p q : ℝ}
    (h : LinearMap.range A.mulVecLin ≤ LinearMap.range B.mulVecLin)
    (k : LinearMap.range C.mulVecLin ≤ LinearMap.range D.mulVecLin) :
    LinearMap.range (blk (p • A) (q • C)).mulVecLin ≤
      LinearMap.range (blk (p • B) (q • D)).mulVecLin := by
  rintro _ ⟨v,rfl⟩
  obtain ⟨s,hs⟩ := h (show A.mulVecLin (v ∘ Sum.inl) ∈ LinearMap.range A.mulVecLin from ⟨_,rfl⟩)
  obtain ⟨t,ht⟩ := k (show C.mulVecLin (v ∘ Sum.inr) ∈ LinearMap.range C.mulVecLin from ⟨_,rfl⟩)
  refine ⟨Sum.elim s t,?_⟩
  simp only [mulVecLin_apply] at hs ht
  simp [blk,fromBlocks_mulVec,smul_mulVec,Function.comp_def,hs,ht]

private theorem block_vector {A : Sq I} (B : Sq J) {v : I → ℂ} (p : ℝ) (hp : 0 < p)
    (h : v ∈ LinearMap.range A.mulVecLin) :
    Sum.elim v (0 : J → ℂ) ∈ LinearMap.range (blk (p • A) B).mulVecLin := by
  obtain ⟨a,rfl⟩ := h
  refine ⟨Sum.elim (p⁻¹ • a) 0,?_⟩
  rw [mulVecLin_apply,blk,fromBlocks_mulVec]
  change Sum.elim ((p • A) *ᵥ (p⁻¹ • a) + (0 : Matrix I J ℂ) *ᵥ 0)
    ((0 : Matrix J I ℂ) *ᵥ (p⁻¹ • a) + B *ᵥ 0) = _
  rw [Matrix.zero_mulVec,Matrix.zero_mulVec,Matrix.mulVec_zero,zero_add,add_zero,
    Matrix.smul_mulVec,Matrix.mulVec_smul,smul_inv_smul₀ hp.ne']
  rfl

theorem flag_profile {u x y : Rows} (hx : profile u ≤ profile x) (hy : profile u ≤ profile y)
    {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) : profile u ≤ profile (rowFlag p hp x y) := by
  refine ⟨fun h => ?_,fun h => block_inclusion (hx.2.1 h) (hy.2.1 h),
    fun h => block_inclusion (hx.2.2.1 h) (hy.2.2.1 h),fun h => ?_,fun h => ?_⟩
  · have ex : x.val 0 = x.val 1 := hx.1 h
    have ey : y.val 0 = y.val 1 := hy.1 h
    change blk (p • x.val 0) ((1-p) • y.val 0) = blk (p • x.val 1) ((1-p) • y.val 1)
    rw [ex,ey]
  · obtain ⟨v,n,a,b⟩ := (show HasMeet x.val from hx.2.2.2.1 h)
    have lift (i : Fin 2) (e : binFlagProj (x.val i) *ᵥ v = v) :
        Sum.elim v (0 : y.D → ℂ) ∈ LinearMap.range ((rowFlag p hp x y).val i).mulVecLin :=
      block_vector _ p hp.1 (show v ∈ LinearMap.range (x.val i).mulVecLin from
        e ▸ arcOrbitProj_mem _ v)
    refine ⟨_,fun eq => n ?_,arcOrbitProj_fix (lift 0 a),arcOrbitProj_fix (lift 1 b)⟩
    exact funext fun i => congrFun eq (Sum.inl i)
  · have ne : x.val 0 * x.val 1 ≠ 0 := hx.2.2.2.2 h
    change blk (p • x.val 0) ((1-p) • y.val 0) * blk (p • x.val 1) ((1-p) • y.val 1) ≠ 0
    rw [blk_mul,Matrix.smul_mul,Matrix.mul_smul]
    intro eq
    have ez : p • p • (x.val 0 * x.val 1) = 0 :=
      Matrix.ext fun i j => congrArg (fun A => A (Sum.inl i) (Sum.inl j)) eq
    exact (smul_ne_zero hp.1.ne' (smul_ne_zero hp.1.ne' ne)) ez

end QuantumDivergenceIdentification
