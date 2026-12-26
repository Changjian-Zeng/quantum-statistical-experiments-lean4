import QuantumCommon.OrderSourceSharedFin
import QuantumCommon.OrderSourceGroup
import QuantumCommon.SingularPairWeighBlock
import QuantumCommon.PSDRoot

/-! Grouping a finite multiple and returning the cyclic catalyst gives
a genuine common auxiliary vector, not only a nonzero product. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 1600000

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq J} {k n m : ℕ}

theorem shared_reindex {A B : Sq I} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (h : SharedRange A B) (e : J ≃ I) :
    SharedRange (A.submatrix e e) (B.submatrix e e) := by
  obtain ⟨c,hc,hw⟩ := (positive_common_iff ha hb).mpr h
  apply (positive_common_iff (ha.submatrix e) (hb.submatrix e)).mp
  exact ⟨c,hc,by rwa [common_trace_reindex]⟩

theorem shared_grouping {A B : Sq I} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (h : SharedRange A B) (n : ℕ) :
    SharedRange (tensorPowerMat A n) (tensorPowerMat B n) := by
  obtain ⟨c,hc,hw⟩ := (positive_common_iff ha hb).mpr h
  rw [← tpow_word,← tpow_word]
  exact shared_reindex (tpow_psd ha n) (tpow_psd hb n)
    ((positive_common_iff (tpow_psd ha n) (tpow_psd hb n)).mp
      ⟨c^n,pow_pos hc n,common_trace_tpow hw n⟩) (recursiveWord I n)

omit [DecidableEq I] in
theorem shared_product_ne {A B : Sq I} (ha : A.PosSemidef) (hs : SharedRange A B) :
    A*B ≠ 0 := by
  obtain ⟨w,hw,⟨u,hu⟩,⟨v,hv⟩⟩ := hs
  change A *ᵥ u = w at hu
  change B *ᵥ v = w at hv
  intro he
  have h' : A *ᵥ w = 0 := by rw [← hv,mulVec_mulVec,he,zero_mulVec]
  have hz : star w ⬝ᵥ w = 0 := by
    calc
      _ = star (A *ᵥ u) ⬝ᵥ w := by rw [hu]
      _ = star u ⬝ᵥ (A *ᵥ w) := by rw [star_mulVec,dotProduct_mulVec,ha.1.eq]
      _ = 0 := by rw [h',dotProduct_zero]
  exact hw (dotProduct_star_self_eq_zero.mp hz)

theorem shared_cycle_factor (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hs : SharedRange (X 0) (X 1)) (hny : Y 0 * Y 1 ≠ 0) (hk : 0 < k)
    (h : plainBlocks X Y k k) :
    ∃ (κ : Type) (_f : Fintype κ) (_d : DecidableEq κ) (K L : Sq κ),
      IsQuantumState K ∧ IsQuantumState L ∧ SharedRange K L ∧
      Exact (fun i => X i ⊗ₖ binaryRows K L i) (fun i => Y i ⊗ₖ binaryRows K L i) := by
  let a := (Fintype.equivFin I).symm
  let b := (Fintype.equivFin J).symm
  have hnx := shared_product_ne (hx 0).1 hs
  obtain ⟨d,U,hu,hsU,hU⟩ := shared_cycle_finite (cycle_reindex_pair hx hnx a)
    (cycle_reindex_pair hy hny b) (shared_reindex (hx 0).1 (hx 1).1 hs a)
    hk (cycle_reindex_block a b h)
  refine ⟨Fin d,inferInstance,inferInstance,U 0,U 1,hu.2.1 _,hu.2.1 _,hsU,?_⟩
  have hrow : binaryRows (U 0) (U 1) = U := by
    funext i
    fin_cases i <;> rfl
  rw [hrow]
  exact (common_relabel_iff (a.prodCongr (Equiv.refl (Fin d)))
    (b.prodCongr (Equiv.refl (Fin d))) (fun i => X i ⊗ₖ U i)
    (fun i => Y i ⊗ₖ U i)).mpr hU

theorem shared_group_cycle (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hs : SharedRange (X 0) (X 1)) (hny : Y 0 * Y 1 ≠ 0) (hk : 0 < k)
    (h : plainBlocks X Y (k*n) (k*m)) : sharedBlocks X Y n m := by
  obtain ⟨κ,f,d,K,L,hK,hL,hKL,hF⟩ := shared_cycle_factor (grouped_state hx n)
    (grouped_state hy m) (shared_grouping (hx 0).1 (hx 1).1 hs n)
    (grouped_nonzero hny m) hk ((grouped_blocks X Y k n m).mp h)
  exact ⟨κ,f,d,K,L,hK,hL,hKL,hF⟩

end QuantumCommon
