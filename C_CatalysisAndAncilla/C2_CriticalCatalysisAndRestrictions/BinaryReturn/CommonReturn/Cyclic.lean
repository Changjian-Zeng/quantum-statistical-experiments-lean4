import SymmetricReturn
import ZeroInterDuality.ZeroInterRateAndCyclicCatalyst

noncomputable section
namespace CommonReturn
open Matrix QuantumCommon BlockDiagMemory FlagCriteria.Radius LatticeReturn
open scoped Kronecker ComplexOrder MatrixOrder

namespace Cycle
variable {h a b c t : ℕ}

theorem tensor_pair (A : Matrix (Fin a) (Fin a) ℂ) (B : Matrix (Fin c) (Fin c) ℂ) :
    (ZeroInterDuality.matTensor A B).submatrix finProdFinEquiv finProdFinEquiv = A ⊗ₖ B := by
  ext ⟨i,j⟩ ⟨u,v⟩
  simp only [ZeroInterDuality.matTensor,submatrix_apply,Matrix.of_apply,
    Equiv.symm_apply_apply,kronecker_apply]

theorem cyclic_fin {X : ZeroInterDuality.Experiment h a} {Y : ZeroInterDuality.Experiment h b}
    (hx : PairwiseAux X) (hy : PairwiseAux Y) (ht : 0 < t) (e : plainBlocks X Y t t) :
    ∃ r : ℕ, ∃ K : Fin h → Matrix (Fin r) (Fin r) ℂ,
      PairwiseAux K ∧ Exact (fun i => X i ⊗ₖ K i) (fun i => Y i ⊗ₖ K i) := by
  have h := ZeroInterDuality.exactBlockConvertible_imp_cyclicShift_catalytic
    ((zero_pairwise_iff _).mpr hx) ((zero_pairwise_iff _).mpr hy) ht
    ((zero_block_iff X Y t t).mpr e)
  obtain ⟨r,K,hK,Φ,hΦ⟩ := h.2.2.2
  refine ⟨r,K,(zero_pairwise_iff _).mp hK,?_⟩
  have eq := common_relabel_iff (finProdFinEquiv (m := a) (n := r))
    (finProdFinEquiv (m := b) (n := r))
    (ZeroInterDuality.expTensor X K) (ZeroInterDuality.expTensor Y K)
  simp only [ZeroInterDuality.expTensor,tensor_pair] at eq
  exact eq.mp ⟨{ krausLen := Φ.r, kraus := Φ.K, trace_preserving := Φ.trace_preserving },hΦ⟩

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

omit [DecidableEq I] in
theorem reindex_aux [Nonempty I] {X : Fin h → Matrix I I ℂ}
    (hx : ∀ i, IsFaithfulState (X i)) (a : Fin (Fintype.card I) ≃ I) :
    PairwiseAux (fun i => (X i).submatrix a a) := by
  apply faithful_aux_pairwise
  exact ⟨Fintype.card_pos,fun i => ⟨(hx i).1.submatrix a.injective,
    (a.sum_comp (fun j => X i j j)).trans (hx i).2⟩⟩

theorem cyclic_exact [Nonempty I] [Nonempty O] {X : Fin h → Matrix I I ℂ}
    {Y : Fin h → Matrix O O ℂ} (hx : ∀ i, IsFaithfulState (X i))
    (hy : ∀ i, IsFaithfulState (Y i)) (ht : 0 < t) (e : plainBlocks X Y t t) :
    ∃ r : ℕ, ∃ K : Fin h → Matrix (Fin r) (Fin r) ℂ,
      PairwiseAux K ∧ Exact (fun i => X i ⊗ₖ K i) (fun i => Y i ⊗ₖ K i) := by
  let a := (Fintype.equivFin I).symm
  let b := (Fintype.equivFin O).symm
  let u := Equiv.arrowCongr (Equiv.refl (Fin t)) a
  let v := Equiv.arrowCongr (Equiv.refl (Fin t)) b
  have he := (common_relabel_iff u v (fun i => tensorPowerMat (X i) t)
    (fun i => tensorPowerMat (Y i) t)).mp e
  obtain ⟨r,K,hK,conv⟩ := cyclic_fin (reindex_aux hx a) (reindex_aux hy b) ht he
  refine ⟨r,K,hK,?_⟩
  exact (common_relabel_iff (a.prodCongr (Equiv.refl _)) (b.prodCongr (Equiv.refl _))
    (fun i => X i ⊗ₖ K i) (fun i => Y i ⊗ₖ K i)).mpr conv

def flatten (I : Type) (n t : ℕ) : (Fin t → Fin n → I) ≃ (Fin (t*n) → I) where
  toFun x i := x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  invFun x i j := x (finProdFinEquiv (i,j))
  left_inv x := by funext i j; simp
  right_inv x := funext fun i => congrArg x (finProdFinEquiv.apply_symm_apply i)

omit [Fintype I] [DecidableEq I] in
theorem flatten_power (X : Matrix I I ℂ) (n t : ℕ) :
    (tensorPowerMat X (t*n)).submatrix (flatten I n t) (flatten I n t) =
      tensorPowerMat (tensorPowerMat X n) t := by
  ext x y
  rw [submatrix_apply,tensorPowerMat_apply,← finProdFinEquiv.prod_comp,Fintype.prod_prod_type]
  simp only [flatten,Equiv.coe_fn_mk,Equiv.symm_apply_apply,tensorPowerMat_apply]

theorem cyclic_blocks [Nonempty I] [Nonempty O] {X : Fin h → Matrix I I ℂ}
    {Y : Fin h → Matrix O O ℂ} (hx : ∀ i, IsFaithfulState (X i))
    (hy : ∀ i, IsFaithfulState (Y i)) {n m : ℕ} (ht : 0 < t)
    (e : plainBlocks X Y (t*n) (t*m)) :
    ∃ r : ℕ, ∃ K : Fin h → Matrix (Fin r) (Fin r) ℂ,
      PairwiseAux K ∧ fixedBlocks X Y K n m := by
  have he := (common_relabel_iff (flatten I n t) (flatten O m t)
    (fun i => tensorPowerMat (X i) (t*n)) (fun i => tensorPowerMat (Y i) (t*m))).mp e
  simp only [flatten_power] at he
  exact cyclic_exact (fun i => tensorPowerMat_isFaithfulState (hx i) n)
    (fun i => tensorPowerMat_isFaithfulState (hy i) m) ht he

theorem faithful (E : Step) (i : Fin 2) : IsFaithfulState (E.diagonal i) :=
  ⟨PosDef.diagonal (fun j => Complex.zero_lt_real.mpr (E.prob_pos _ j)),(E.diagonal_state i).2⟩

end Cycle

theorem cyclic_block {C D : Step} {n m t : ℕ} (ht : 0 < t)
    (h : plainBlocks C.diagonal D.diagonal (t*n) (t*m)) :
    ∃ (r : ℕ) (K : Register r), PairwiseAux K ∧ fixedBlocks C.diagonal D.diagonal K n m := by
  let _ : Nonempty C.I := C.zero.nonempty
  let _ : Nonempty D.I := D.zero.nonempty
  exact Cycle.cyclic_blocks (Cycle.faithful C) (Cycle.faithful D) ht h

end CommonReturn
