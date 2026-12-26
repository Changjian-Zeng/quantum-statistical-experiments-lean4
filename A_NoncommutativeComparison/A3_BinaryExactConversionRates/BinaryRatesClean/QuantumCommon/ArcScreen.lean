import QuantumCommon.ArcRows
import QuantumCommon.ArcRootWordMix

/-! A finite test on compressed averages. The matrices on each side
are obtained separately and require no cross-experiment channel. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert Module BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1500000
variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {M : Sq I} {N : Sq J} {p D : ℝ} {S : StarSubalgebra ℂ (Sq I)}
    {R : StarSubalgebra ℂ (Sq J)} {X : τ → Sq I} {Y : τ → Sq J}

theorem arcScreen_frame [Fintype τ] (u : τ) (hx : ∀ i, IsQuantumState (X i)) :
    ∃ (H : Type) (_ : Fintype H) (_ : DecidableEq H) (V : Matrix I H ℂ),
      Vᴴ * V = 1 ∧ Fintype.card H ≤ Fintype.card I ∧
      let Z := fun i => Vᴴ * arcRootMix X i * V
      (∀ i, State (Z i)) ∧ Exact (arcRootMix X) Z ∧ Exact Z (arcRootMix X) := by
  have h := arcRootMix_quantum hx
  have s := arcRootMix_supported hx
  obtain ⟨H,f,d,_,V,hv,he,hp,hz,hf,hg⟩ := frame_rebase_isometry u h (fun i => s i u)
  have hst := index_support_positive u hp hz hf s
  have hr := index_support_rank (hst u).1 (he u)
  exact ⟨H,f,d,V,hv,hr.trans_le (rank_le_card_width _),hst,hf,hg⟩

theorem arcScreen [Fintype τ] (u : τ) (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) :
    ∃ (H : Type) (_ : Fintype H) (_ : DecidableEq H) (V : Matrix I H ℂ)
      (K : Type) (_ : Fintype K) (_ : DecidableEq K) (W : Matrix J K ℂ),
      Vᴴ * V = 1 ∧ Wᴴ * W = 1 ∧ Fintype.card H ≤ Fintype.card I ∧ Fintype.card K ≤ Fintype.card J ∧
      let A := fun i => Vᴴ * arcRootMix X i * V
      let B := fun i => Wᴴ * arcRootMix Y i * W
      (∀ i, State (A i)) ∧ (∀ i, State (B i)) ∧
      (ArcFinite A B u ↔ Exact X Y ∧ Exact Y X) := by
  obtain ⟨H,f,d,V,hv,hi,ha,xa,ax⟩ := arcScreen_frame u hx
  obtain ⟨K,g,c,W,hw,hj,hb,yb,by'⟩ := arcScreen_frame u hy
  refine ⟨H,f,d,V,K,g,c,W,hv,hw,hi,hj,ha,hb,?_⟩
  rw [arcFinite_iff u ha hb,← arcRootMix_exact X Y,← arcRootMix_exact Y X]
  exact ⟨fun h => ⟨exact_trans xa (exact_trans h.1 by'),exact_trans yb (exact_trans h.2 ax)⟩,
    fun h => ⟨exact_trans ax (exact_trans h.1 yb),exact_trans by' (exact_trans h.2 xa)⟩⟩

theorem arcScreen_any (u : τ) (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) :
    ∃ m : ℕ, 0 < m ∧ m ≤ arcBound I J ∧ ∃ e : Fin m → τ,
    ∃ (H : Type) (_ : Fintype H) (_ : DecidableEq H) (V : Matrix I H ℂ)
      (K : Type) (_ : Fintype K) (_ : DecidableEq K) (W : Matrix J K ℂ),
      Vᴴ * V = 1 ∧ Wᴴ * W = 1 ∧ Fintype.card H ≤ Fintype.card I ∧ Fintype.card K ≤ Fintype.card J ∧
      let A := fun i => Vᴴ * arcRootMix (X ∘ e) i * V
      let B := fun i => Wᴴ * arcRootMix (Y ∘ e) i * W
      (∀ i, State (A i)) ∧ (∀ i, State (B i)) ∧
      (∀ a, ArcFinite A B a ↔ Exact X Y ∧ Exact Y X) := by
  obtain ⟨m,hm,hd,e,h,g⟩ := arcRows_exact u hx Y
  let a : Fin m := ⟨0,hm⟩
  obtain ⟨H,f,d,V,K,r,c,W,hv,hw,hi,hj,hA,hB,hk⟩ :=
    arcScreen (X := X ∘ e) (Y := Y ∘ e) a (fun i => hx _) (fun i => hy _)
  refine ⟨m,hm,hd,e,H,f,d,V,K,r,c,W,hv,hw,hi,hj,hA,hB,fun z => ?_⟩
  exact (arcFinite_iff z hA hB).trans ((arcFinite_iff a hA hB).symm.trans
    (hk.trans (and_congr h g)))

end QuantumCommon
