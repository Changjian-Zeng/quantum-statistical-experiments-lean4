import QuantumDivergenceIdentification.Frames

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

open JointGrid

omit [DecidableEq I] [DecidableEq J] in
theorem meet_sum {P Q T : Sq I} {P' Q' T' : Sq J} (a : CommonProj P Q T)
    (b : CommonProj P' Q' T') : CommonProj (blk P P') (blk Q Q') (blk T T') := by
  refine ⟨by rw [Matrix.IsHermitian,blk_star,a.1.eq,b.1.eq],
    by rw [blk_mul,a.2.1,b.2.1],by rw [blk_mul,a.2.2.1,b.2.2.1],
    by rw [blk_mul,a.2.2.2.1,b.2.2.2.1],?_⟩
  intro x hx hy
  simp only [blk,fromBlocks_mulVec,zero_mulVec,zero_add,add_zero] at hx hy ⊢
  have l := a.2.2.2.2 (x ∘ Sum.inl) (funext fun i => congrFun hx (Sum.inl i))
    (funext fun i => congrFun hy (Sum.inl i))
  have r := b.2.2.2.2 (x ∘ Sum.inr) (funext fun i => congrFun hx (Sum.inr i))
    (funext fun i => congrFun hy (Sum.inr i))
  rw [l,r]
  funext i
  cases i <;> rfl

theorem flag_frame {X : Fin 2 → Sq I} {Y : Fin 2 → Sq J}
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : Charts X) (v : Charts Y)
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (h : ∀ i, IsQuantumState (blk (c • X i) (d • Y i)))
    (w : Charts (fun i => blk (c • X i) (d • Y i))) :
    Iso (frame h w) (((frame hx u).scaled (log c)).sum ((frame hy v).scaled (log d))) := by
  let W := fromBlocks u.H 0 0 v.H
  refine restore_iso _ w _ W ?_ ?_ ?_
  · change Wᴴ * W = (1 : Sq (u.F ⊕ v.F))
    simp [W,fromBlocks_conjTranspose,fromBlocks_multiply,u.hi,v.hi]
  · have e : W * Wᴴ = blk (u.H*u.Hᴴ) (v.H*v.Hᴴ) := by
      simp [W,blk,fromBlocks_conjTranspose,fromBlocks_multiply]
    change CommonProj _ _ (W * Wᴴ)
    rw [e,projection_blocks (hx 0).1 (hy 0).1 hc hd,projection_blocks (hx 1).1 (hy 1).1 hc hd]
    exact meet_sum u.common v.common
  · intro i t
    change blk (exp (-t * log c) • u.form i t) (exp (-t * log d) • v.form i t) =
      Wᴴ * atAnglePower (blk (c • X i) (d • Y i)) (-2*t) * W
    rw [u.form_restore hx,v.form_restore hy,angle_blocks ((hx i).1.smul hc.le)
      ((hy i).1.smul hd.le),angle_scale (hx i).1 hc,angle_scale (hy i).1 hd,
      show -2*t/2 = -t by ring, Real.rpow_def_of_pos hc,Real.rpow_def_of_pos hd,
      mul_comm (log c),mul_comm (log d)]
    simp [W,blk,fromBlocks_conjTranspose,fromBlocks_multiply,Matrix.smul_mul,Matrix.mul_smul]

end QuantumDivergenceIdentification
