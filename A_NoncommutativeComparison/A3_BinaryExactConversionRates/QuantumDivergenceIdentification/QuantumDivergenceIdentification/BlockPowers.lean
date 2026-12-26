import QuantumDivergenceIdentification.Spectral

noncomputable section
namespace QuantumDivergenceIdentification
open DivergenceBarycenter NestOrder Set
open scoped ENNReal

open Matrix QuantumCommon QCert BlockDiagMemory NestTensor
open scoped Kronecker MatrixOrder ComplexOrder

open WordFixed Real
set_option maxHeartbeats 1300000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : Sq I} {B : Sq J}

theorem angle_link (ha : A.PosSemidef) (hb : B.PosSemidef)
    {V : Matrix I J ℂ} (e : A * V = V * B) (x : ℝ) :
    atAnglePower A x * V = V * atAnglePower B x := by
  obtain ⟨U,_,u,P,hp,ep⟩ := atAngle_power_spec ha
  obtain ⟨W,_,v,Q,hq,eq⟩ := atAngle_power_spec hb
  have h : (∑ i, P i) * V = V * (∑ j, Q j) := by
    rw [spectrum_support hp,spectrum_support hq]
    exact support_pull ha.1 hb.1 one_pos (by simpa)
  have l : atAngleEval u P x * V = atAngleEval u P x * V * (∑ j, Q j) := by
    rw [Matrix.mul_assoc,← h,← Matrix.mul_assoc,hp.eval_support_right hp.sumH hp.support]
  have r : V * atAngleEval v Q x = (∑ i, P i) * (V * atAngleEval v Q x) := by
    rw [← Matrix.mul_assoc,h,Matrix.mul_assoc,hq.eval_support hq.support]
  rw [ep,eq,l,r]
  simp only [atAngleEval, Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_assoc]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases z : P i * (V * Q j) = 0
  · rw [z,smul_zero,smul_zero]
  have a := congrArg (fun Z => P i * Z * Q j) e
  simp only [← Matrix.mul_assoc,hp.eigR,Matrix.smul_mul] at a
  rw [Matrix.mul_assoc,Matrix.mul_assoc _ B,hq.eig, Matrix.mul_smul, Matrix.mul_assoc] at a
  have b := Complex.ofReal_injective (smul_left_injective ℂ z a)
  rw [b]

theorem angle_blocks (ha : A.PosSemidef) (hb : B.PosSemidef) (x : ℝ) :
    atAnglePower (blk A B) x = blk (atAnglePower A x) (atAnglePower B x) := by
  let U : Matrix I (I ⊕ J) ℂ := fromCols 1 0
  let V : Matrix J (I ⊕ J) ℂ := fromCols 0 1
  have e : fromRows U V = (1 : Sq (I ⊕ J)) := by
    ext (i|i) (j|j) <;> simp [U,V,Matrix.one_apply]
  have hu : A * U = U * blk A B := by
    simp [U,blk,fromCols_mul_fromBlocks,Matrix.mul_fromCols]
  have hv : B * V = V * blk A B := by
    simp [V,blk,fromCols_mul_fromBlocks,Matrix.mul_fromCols]
  have h := blk_posSemidef ha hb
  rw [← Matrix.one_mul (atAnglePower _ _),← e,fromRows_mul,← angle_link ha h hu,
    ← angle_link hb h hv]
  ext (i|i) (j|j) <;> simp [U,V,blk,Matrix.mul_fromCols]

theorem projection_blocks (ha : A.PosSemidef) (hb : B.PosSemidef)
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    binFlagProj (blk (c • A) (d • B)) = blk (binFlagProj A) (binFlagProj B) := by
  rw [← angle_zero (blk_posSemidef (ha.smul hc.le) (hb.smul hd.le)),
    angle_blocks (ha.smul hc.le) (hb.smul hd.le),angle_scale ha hc,angle_scale hb hd,
    angle_zero ha,angle_zero hb]
  simp

end QuantumDivergenceIdentification
