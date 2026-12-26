import QuantumCommon.OrderSourceSharedBase

/-! The initial slot of the cyclic catalyst contains only source
copies and an empty target word. Its shared range is already enough. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 1600000

variable {a b k : ℕ} {X : Fin 2 → Sq (Fin a)} {Y : Fin 2 → Sq (Fin b)}

open ZeroInterDuality in
theorem shared_cycle_range (hs : SharedRange (X 0) (X 1))
    (Y : Fin 2 → Sq (Fin b)) (hk : 0 < k) :
    SharedRange (cyclicShiftCatalyst X Y k 0) (cyclicShiftCatalyst X Y k 1) := by
  let j : Fin k := ⟨0,hk⟩
  have hp : 0 < 1 / (k:ℝ) := by positivity
  apply shared_direct_slot (cyclicBlockDim a b k) (cyclicSlotState X Y k 0)
    (cyclicSlotState X Y k 1) j _ _ (Complex.ofReal_ne_zero.mpr hp.ne')
  obtain ⟨U,V,he,ht⟩ := shared_factor_iff.mp hs
  let S (Z : Sq (Fin a)) := matTensor (matTensorPow Z (k-1)) (1 : Sq (Fin 1))
  have hS (Z W : Sq (Fin a)) : S Z * S W = S (Z * W) := by
    unfold S
    rw [matTensor_mul,matTensorPow_mul,Matrix.one_mul]
  change SharedRange (S (X 0)) (S (X 1))
  apply shared_factor_iff.mpr
  refine ⟨S U,S V,by rw [hS,hS,he],?_⟩
  rw [hS]
  unfold S
  rw [matTensor_trace,matTensorPow_trace]
  simpa using pow_ne_zero (k-1) ht

private theorem shared_tensor {d : ℕ} (A : Sq (Fin a)) (K : Sq (Fin d)) :
    (ZeroInterDuality.matTensor A K).submatrix finProdFinEquiv finProdFinEquiv = A ⊗ₖ K := by
  ext ⟨i,j⟩ ⟨u,v⟩
  simp only [ZeroInterDuality.matTensor,submatrix_apply,Matrix.of_apply,
    Equiv.symm_apply_apply,kronecker_apply]

theorem shared_cycle_finite (hx : PairwiseAux X) (hy : PairwiseAux Y)
    (hs : SharedRange (X 0) (X 1)) (hk : 0 < k) (h : plainBlocks X Y k k) :
    ∃ (d : ℕ) (U : Fin 2 → Sq (Fin d)), PairwiseAux U ∧ SharedRange (U 0) (U 1) ∧
      Exact (fun i => X i ⊗ₖ U i) (fun i => Y i ⊗ₖ U i) := by
  let U := ZeroInterDuality.cyclicShiftCatalyst X Y k
  have hc := ZeroInterDuality.exactBlockConvertible_imp_cyclicShift_catalytic
    ((zero_pairwise_iff X).mpr hx) ((zero_pairwise_iff Y).mpr hy) hk
    ((zero_block_iff X Y k k).mpr h)
  obtain ⟨Φ,hΦ⟩ := hc.2.2.1
  refine ⟨_,U,(zero_pairwise_iff U).mp hc.2.1,shared_cycle_range hs Y hk,?_⟩
  let d := ZeroInterDuality.cyclicCatalystDim a b k
  have h' := common_relabel_iff (finProdFinEquiv (m := a) (n := d))
    (finProdFinEquiv (m := b) (n := d))
    (ZeroInterDuality.expTensor X U) (ZeroInterDuality.expTensor Y U)
  simp only [ZeroInterDuality.expTensor,shared_tensor] at h'
  exact h'.mp ⟨{ krausLen := Φ.r, kraus := Φ.K, trace_preserving := Φ.trace_preserving },hΦ⟩

end QuantumCommon
