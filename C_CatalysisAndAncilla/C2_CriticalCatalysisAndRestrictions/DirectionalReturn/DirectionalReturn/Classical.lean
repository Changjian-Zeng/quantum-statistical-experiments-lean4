import DirectionalReturn.ClassicShape

noncomputable section
namespace DirectionalReturn
open Matrix QuantumCommon BlockDiagMemory FlagCriteria.Radius LatticeReturn CommonReturn.Cycle QuantumFlags
open scoped Kronecker ComplexOrder MatrixOrder

namespace Classic

variable {h a b t : ℕ}

theorem cyclic_fin_shape {X : ZeroInterDuality.Experiment h a} {Y : ZeroInterDuality.Experiment h b}
    (hx : PairwiseAux X) (hy : PairwiseAux Y) (dx : ∀ i, Shape (X i)) (dy : ∀ i, Shape (Y i))
    (ht : 0 < t) (e : plainBlocks X Y t t) :
    ∃ r : ℕ, ∃ K : Fin h → Matrix (Fin r) (Fin r) ℂ,
      PairwiseAux K ∧ (∀ i, Shape (K i)) ∧
      Exact (fun i => X i ⊗ₖ K i) (fun i => Y i ⊗ₖ K i) := by
  let r := ZeroInterDuality.cyclicCatalystDim a b t
  let K := ZeroInterDuality.cyclicShiftCatalyst X Y t
  have hc := ZeroInterDuality.exactBlockConvertible_imp_cyclicShift_catalytic
    ((zero_pairwise_iff _).mpr hx) ((zero_pairwise_iff _).mpr hy) ht
    ((zero_block_iff X Y t t).mpr e)
  obtain ⟨Φ,hΦ⟩ := hc.2.2.1
  refine ⟨r,K,(zero_pairwise_iff _).mp hc.2.1,catalyst dx dy ht,?_⟩
  have eq := common_relabel_iff (finProdFinEquiv (m := a) (n := r))
    (finProdFinEquiv (m := b) (n := r))
    (ZeroInterDuality.expTensor X K) (ZeroInterDuality.expTensor Y K)
  simp only [ZeroInterDuality.expTensor,tensor_pair] at eq
  exact eq.mp ⟨{ krausLen := Φ.r, kraus := Φ.K, trace_preserving := Φ.trace_preserving },hΦ⟩

theorem cyclic_shape {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Nonempty I] [Nonempty O] {X : Fin h → Matrix I I ℂ} {Y : Fin h → Matrix O O ℂ}
    (hx : ∀ i, IsFaithfulState (X i)) (hy : ∀ i, IsFaithfulState (Y i))
    (dx : ∀ i, Shape (X i)) (dy : ∀ i, Shape (Y i)) (ht : 0 < t) (e : plainBlocks X Y t t) :
    ∃ r : ℕ, ∃ K : Fin h → Matrix (Fin r) (Fin r) ℂ,
      PairwiseAux K ∧ (∀ i, Shape (K i)) ∧
      Exact (fun i => X i ⊗ₖ K i) (fun i => Y i ⊗ₖ K i) := by
  let a := (Fintype.equivFin I).symm
  let b := (Fintype.equivFin O).symm
  let u := Equiv.arrowCongr (Equiv.refl (Fin t)) a
  let v := Equiv.arrowCongr (Equiv.refl (Fin t)) b
  have he := (common_relabel_iff u v (fun i => tensorPowerMat (X i) t)
    (fun i => tensorPowerMat (Y i) t)).mp e
  obtain ⟨r,K,hK,dK,conv⟩ := cyclic_fin_shape (reindex_aux hx a) (reindex_aux hy b)
    (fun i => (dx i).reindex a) (fun i => (dy i).reindex b) ht he
  refine ⟨r,K,hK,dK,?_⟩
  exact (common_relabel_iff (a.prodCongr (Equiv.refl _)) (b.prodCongr (Equiv.refl _))
    (fun i => X i ⊗ₖ K i) (fun i => Y i ⊗ₖ K i)).mpr conv

theorem step_shape (C : Step) (n : ℕ) (i : Fin 2) :
    Shape (tensorPowerMat (C.diagonal i) n) := by
  rw [Step.diagonal, diagLaw, law_diag]
  refine ⟨fun _ _ h => diagonal_apply_ne _ h, fun x => ?_⟩
  rw [diagonal_apply_eq]
  exact Complex.ofReal_ne_zero.mpr (Finset.prod_pos fun _ _ => C.prob_pos _ _).ne'

theorem shape_block {C D : Step} {n m t : ℕ} (ht : 0 < t)
    (h : plainBlocks C.diagonal D.diagonal (t*n) (t*m)) :
    ∃ (r : ℕ) (K : Register r), PairwiseAux K ∧ (∀ i, Shape (K i)) ∧
      fixedBlocks C.diagonal D.diagonal K n m := by
  let _ : Nonempty C.I := C.zero.nonempty
  let _ : Nonempty D.I := D.zero.nonempty
  have he := (common_relabel_iff (flatten C.I n t) (flatten D.I m t)
    (fun i => tensorPowerMat (C.diagonal i) (t*n))
    (fun i => tensorPowerMat (D.diagonal i) (t*m))).mp h
  simp only [flatten_power] at he
  exact cyclic_shape (fun i => tensorPowerMat_isFaithfulState (faithful C i) n)
    (fun i => tensorPowerMat_isFaithfulState (faithful D i) m)
    (step_shape C n) (step_shape D m) ht he

theorem rows {r : ℕ} {K : Register r} (hk : PairwiseAux K) (hs : ∀ i, Shape (K i)) :
    ∃ w : Fin 2 → Fin r → ℝ, positiveRows w ∧ K = classicalRegister w := by
  let w := fun i j => (K i j j).re
  have hp (i j) := Complex.nonneg_iff.mp ((hk.2.1 i).1.diag_nonneg (i := j))
  refine ⟨w,⟨hk.1,fun i j => ?_,fun i => ?_⟩,?_⟩
  · refine lt_of_le_of_ne (hp i j).1 fun e => (hs i).2 j ?_
    exact Complex.ext e.symm (hp i j).2.symm
  · have e := congrArg Complex.re (hk.2.1 i).2
    simpa only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Complex.one_re] using e
  funext i
  ext x y
  by_cases h : x = y
  · subst y
    rw [classicalRegister, labelState, diagonal_apply_eq]
    exact Complex.ext rfl (hp i x).2.symm
  rw [(hs i).1 x y h, classicalRegister, labelState, diagonal_apply_ne _ h]

end Classic

theorem classical_block {C D : Step} {n m t : ℕ} (ht : 0 < t)
    (h : plainBlocks C.diagonal D.diagonal (t*n) (t*m)) :
    ∃ (r : ℕ) (K : Register r), PairwiseAux K ∧
      (∀ i : Fin 2, ∀ x y, x ≠ y → K i x y = 0) ∧ fixedBlocks C.diagonal D.diagonal K n m := by
  obtain ⟨r,K,hk,hs,hb⟩ := Classic.shape_block ht h
  exact ⟨r,K,hk,fun i => (hs i).1,hb⟩

theorem classical_rows {C D : Step} {n m t : ℕ} (ht : 0 < t)
    (h : plainBlocks C.diagonal D.diagonal (t*n) (t*m)) :
    ∃ (r : ℕ) (w : Fin 2 → Fin r → ℝ), positiveRows w ∧
      fixedBlocks C.diagonal D.diagonal (classicalRegister w) n m := by
  obtain ⟨r,K,hk,hs,hb⟩ := Classic.shape_block ht h
  obtain ⟨w,hw,rfl⟩ := Classic.rows hk hs
  exact ⟨r,w,hw,hb⟩

theorem nonnegative_rows {C D : Step} {n m t : ℕ} (ht : 0 < t)
    (h : plainBlocks C.diagonal D.diagonal (t*n) (t*m)) :
    ∃ (r : ℕ) (w : Fin 2 → Fin r → ℝ), (∀ i j, 0 ≤ w i j) ∧ (∀ i, ∑ j, w i j = 1) ∧
      PairwiseAux (classicalRegister w) ∧
      fixedBlocks C.diagonal D.diagonal (classicalRegister w) n m := by
  obtain ⟨r,w,hw,hb⟩ := classical_rows ht h
  exact ⟨r,w,fun i j => (hw.2.1 i j).le,hw.2.2,classical_pair hw,hb⟩

end DirectionalReturn
