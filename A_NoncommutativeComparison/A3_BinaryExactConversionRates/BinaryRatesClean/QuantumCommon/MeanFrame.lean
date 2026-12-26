import QuantumCommon.MeanBasic
import QuantumCommon.SingularPairTensor
import Blocks

/-! Congruences, tensor products and orthogonal sums act directly on
the common-coordinate witnesses, including their null coordinates. -/
namespace QuantumCommon
open QCert Matrix
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 1300000

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A B M G : Sq I} {C D N : Sq J} {s : ℝ}

theorem pairField_congr (G V : Sq I) (a : I → ℝ) :
    G * pairField V a * Gᴴ = pairField (G * V) a := by
  simp only [pairField,conjTranspose_mul,Matrix.mul_assoc]

theorem hasMean_congr (h : HasMean A B s M) (hG : IsUnit G) :
    HasMean (G*A*Gᴴ) (G*B*Gᴴ) s (G*M*Gᴴ) := by
  obtain ⟨V,a,b,hv,ha,hb,rfl,rfl,rfl⟩ := h
  exact ⟨G*V,a,b,hG.mul hv,ha,hb,pairField_congr G V a,pairField_congr G V b,
    pairField_congr G V _⟩

theorem pairField_tensor (V : Sq I) (W : Sq J) (a : I → ℝ) (b : J → ℝ) :
    pairField V a ⊗ₖ pairField W b = pairField (V ⊗ₖ W) (fun ij => a ij.1 * b ij.2) :=
  diagForm_tensor V W a b

theorem hasMean_tensor (h : HasMean A B s M) (g : HasMean C D s N) :
    HasMean (A ⊗ₖ C) (B ⊗ₖ D) s (M ⊗ₖ N) := by
  obtain ⟨V,a,b,hv,ha,hb,rfl,rfl,rfl⟩ := h
  obtain ⟨W,p,q,hw,hp,hq,rfl,rfl,rfl⟩ := g
  refine ⟨V ⊗ₖ W,fun ij => a ij.1 * p ij.2,fun ij => b ij.1 * q ij.2,
    unit_tensor hv hw,fun ij => mul_nonneg (ha _) (hp _),fun ij => mul_nonneg (hb _) (hq _),
    pairField_tensor V W a p,pairField_tensor V W b q,?_⟩
  rw [operatorPath,operatorPath,operatorPath,pairField_tensor]
  exact congrArg (pairField (V ⊗ₖ W))
    (funext fun ij => edge_seg_mul (ha ij.1) (hb ij.1) (hp ij.2) (hq ij.2) s)

theorem pairField_directSum (V : Sq I) (W : Sq J) (a : I → ℝ) (p : J → ℝ) :
    blk (pairField V a) (pairField W p) = pairField (blk V W) (Sum.elim a p) := by
  change _ = blk V W * realDiag (Sum.elim a p) * (blk V W)ᴴ
  rw [← blk_realDiag,blk_star,blk_mul,blk_mul]
  rfl

theorem frame_directSum_unit {V : Sq I} {W : Sq J} (hv : IsUnit V) (hw : IsUnit W) :
    IsUnit (blk V W) := by
  have hv' := V.isUnit_iff_isUnit_det.mp hv
  have hw' := W.isUnit_iff_isUnit_det.mp hw
  refine ⟨⟨blk V W,blk V⁻¹ W⁻¹,?_,?_⟩,rfl⟩
  · rw [blk_mul,Matrix.mul_nonsing_inv V hv',Matrix.mul_nonsing_inv W hw']
    exact fromBlocks_one
  · rw [blk_mul,Matrix.nonsing_inv_mul V hv',Matrix.nonsing_inv_mul W hw']
    exact fromBlocks_one

theorem hasMean_directSum (h : HasMean A B s M) (g : HasMean C D s N) :
    HasMean (blk A C) (blk B D) s (blk M N) := by
  obtain ⟨V,a,b,hv,ha,hb,rfl,rfl,rfl⟩ := h
  obtain ⟨W,p,q,hw,hp,hq,rfl,rfl,rfl⟩ := g
  refine ⟨blk V W,Sum.elim a p,Sum.elim b q,frame_directSum_unit hv hw,
    ?_,?_,pairField_directSum V W a p,pairField_directSum V W b q,?_⟩
  · exact fun i => Sum.rec ha hp i
  · exact fun i => Sum.rec hb hq i
  · rw [operatorPath,operatorPath,operatorPath,pairField_directSum]
    apply congrArg (pairField (blk V W))
    funext i
    cases i <;> rfl

end QuantumCommon
