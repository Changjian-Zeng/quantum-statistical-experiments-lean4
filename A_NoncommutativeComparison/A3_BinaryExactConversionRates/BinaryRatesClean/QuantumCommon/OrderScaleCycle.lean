import QuantumCommon.OrderScaleCycleBase
import ZeroInterDuality.ZeroInterRateAndCyclicCatalyst

/-! A single finite multiple gives a catalyst for one copy by the
cyclic-shift theorem. The same physical channel acts on both rows. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 1700000

private theorem cycle_tensor {a d : ℕ} (A : Sq (Fin a)) (K : Sq (Fin d)) :
    (ZeroInterDuality.matTensor A K).submatrix finProdFinEquiv finProdFinEquiv = A ⊗ₖ K := by
  ext ⟨i,j⟩ ⟨u,v⟩
  simp only [ZeroInterDuality.matTensor,submatrix_apply,Matrix.of_apply,
    Equiv.symm_apply_apply,kronecker_apply]

theorem cycle_finite {a b : ℕ} {X : Fin 2 → Sq (Fin a)} {Y : Fin 2 → Sq (Fin b)}
    (hx : PairwiseAux X) (hy : PairwiseAux Y) {k : ℕ} (hk : 0 < k) (h : plainBlocks X Y k k) :
    ∃ (d : ℕ) (U : Fin 2 → Sq (Fin d)), PairwiseAux U ∧
      Exact (fun i => X i ⊗ₖ U i) (fun i => Y i ⊗ₖ U i) := by
  have hs := ZeroInterDuality.exactBlockConvertible_imp_cyclicShift_catalytic
    ((zero_pairwise_iff X).mpr hx) ((zero_pairwise_iff Y).mpr hy) hk
    ((zero_block_iff X Y k k).mpr h)
  obtain ⟨d,U,hu,Φ,hΦ⟩ := hs.2.2.2
  refine ⟨d,U,(zero_pairwise_iff U).mp hu,?_⟩
  have h' := common_relabel_iff (finProdFinEquiv (m := a) (n := d))
    (finProdFinEquiv (m := b) (n := d))
    (ZeroInterDuality.expTensor X U) (ZeroInterDuality.expTensor Y U)
  simp only [ZeroInterDuality.expTensor,cycle_tensor] at h'
  exact h'.mp ⟨{ krausLen := Φ.r, kraus := Φ.K, trace_preserving := Φ.trace_preserving },hΦ⟩

theorem cycle_factor {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq J}
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hnx : X 0 * X 1 ≠ 0) (hny : Y 0 * Y 1 ≠ 0) {k : ℕ} (hk : 0 < k)
    (h : plainBlocks X Y k k) :
    ∃ (κ : Type) (_f : Fintype κ) (_d : DecidableEq κ) (K L : Sq κ),
      IsQuantumState K ∧ IsQuantumState L ∧ K*L ≠ 0 ∧
      Exact (fun i => X i ⊗ₖ binaryRows K L i) (fun i => Y i ⊗ₖ binaryRows K L i) := by
  let a := (Fintype.equivFin I).symm
  let b := (Fintype.equivFin J).symm
  obtain ⟨d,U,hu,hU⟩ := cycle_finite (cycle_reindex_pair hx hnx a)
    (cycle_reindex_pair hy hny b) hk (cycle_reindex_block a b h)
  refine ⟨Fin d,inferInstance,inferInstance,U 0,U 1,hu.2.1 _,hu.2.1 _,?_,?_⟩
  · intro he
    have hp := hu.2.2 0 1
    simp [he] at hp
  · have hrow : binaryRows (U 0) (U 1) = U := by
      funext i
      fin_cases i <;> rfl
    rw [hrow]
    exact (common_relabel_iff (a.prodCongr (Equiv.refl (Fin d)))
      (b.prodCongr (Equiv.refl (Fin d))) (fun i => X i ⊗ₖ U i)
        (fun i => Y i ⊗ₖ U i)).mpr hU

end QuantumCommon
