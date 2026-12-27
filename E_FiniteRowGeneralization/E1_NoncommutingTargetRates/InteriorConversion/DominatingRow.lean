import CommonRanges

/-! Reversible coordinates for a family supported on one distinguished row. -/

namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder

variable {ι J : Type} [Fintype J] [DecidableEq J] {Y : ι → Sq J}

/-- The dimension is the rank of the anchor. Other rows may have smaller support. -/
theorem anchor_frame_rank (hy : ∀ i, IsQuantumState (Y i)) (j : ι)
    (hs : ∀ i, LinearMap.range (Y i).mulVecLin ≤ LinearMap.range (Y j).mulVecLin) :
    ∃ (d : ℕ) (B : ι → Sq (Fin d)), Exact Y B ∧ Exact B Y ∧
      (∀ i, IsQuantumState (B i)) ∧ 0 < d ∧ IsFaithfulState (B j) ∧ d = (Y j).rank := by
  obtain ⟨H,f,g,a,V,_,he,hp,hc,yc,cy⟩ := frame_rebase_isometry j hy
    (fun i => domain_of_range (hy i).1 (hy j).1 (hs i))
  let C := fun i => Vᴴ * Y i * V
  let e := (Fintype.equivFin H).symm
  let B := fun i => (C i).submatrix e e
  have yb : Exact Y B := (common_relabel_iff (Equiv.refl J) e Y C).mp yc
  have by' : Exact B Y := (common_relabel_iff e (Equiv.refl J) C Y).mp cy
  have hb (i : ι) : IsQuantumState (B i) :=
    ⟨(hc i).1.submatrix e, (e.sum_comp (fun k => C i k k)).trans (hc i).2⟩
  exact ⟨Fintype.card H,B,yb,by',hb,Fintype.card_pos,
    ⟨hp.submatrix e.injective,(hb j).2⟩,index_support_rank hp (he j)⟩

theorem anchor_frame (hy : ∀ i, IsQuantumState (Y i)) (j : ι)
    (hs : ∀ i, LinearMap.range (Y i).mulVecLin ≤ LinearMap.range (Y j).mulVecLin) :
    ∃ (d : ℕ) (B : ι → Sq (Fin d)), Exact Y B ∧ Exact B Y ∧
      (∀ i, IsQuantumState (B i)) ∧ 0 < d ∧ IsFaithfulState (B j) := by
  obtain ⟨d,B,yb,by',hb,hd,hj,_⟩ := anchor_frame_rank hy j hs
  exact ⟨d,B,yb,by',hb,hd,hj⟩

end QuantumCommon
