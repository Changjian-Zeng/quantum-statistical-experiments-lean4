import SymmetricReturn

noncomputable section
namespace CommonReturn
open Matrix BlockDiagMemory QuantumCommon FlagCriteria.Radius
open scoped Kronecker ComplexOrder MatrixOrder
set_option maxHeartbeats 1200000

variable {I O U : Type} {n r s : ℕ}

def groupWord (I : Type) (e : Fin s ≃ ((Fin n → U) × Fin r)) :
    ((Fin n → I) × Fin s) ≃ ((Fin n → I × U) × Fin r) where
  toFun x := (fun j => (x.1 j, (e x.2).1 j), (e x.2).2)
  invFun y := (fun j => (y.1 j).1, e.symm (fun j => (y.1 j).2, y.2))
  left_inv x := by simp
  right_inv y := by simp

theorem group_row (A : Matrix I I ℂ) (B : Matrix U U ℂ) (K : Matrix (Fin r) (Fin r) ℂ)
    (e : Fin s ≃ ((Fin n → U) × Fin r)) :
    (tensorPowerMat (A ⊗ₖ B) n ⊗ₖ K).submatrix (groupWord I e) (groupWord I e) =
      tensorPowerMat A n ⊗ₖ (tensorPowerMat B n ⊗ₖ K).submatrix e e := by
  ext x y
  simp only [submatrix_apply, kroneckerMap_apply, groupWord, Equiv.coe_fn_mk,
    tensorPowerMat_apply, Finset.prod_mul_distrib, mul_assoc]

theorem trace_group [Fintype U] (A : Matrix U U ℂ) (e : Fin s ≃ U) :
    (A.submatrix e e).trace = A.trace := by
  exact e.sum_comp (fun j => A j j)

theorem trace_product_real [Fintype U] {A B : Matrix U U ℂ}
    (ha : A.IsHermitian) (hb : B.IsHermitian) :
    (A * B).trace = ((A * B).trace.re : ℂ) := by
  have h : star (A * B).trace = (A * B).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, ha.eq, hb.eq, trace_mul_comm]
  have h' := congrArg Complex.im h
  rw [Complex.star_def, Complex.conj_im] at h'
  exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)

variable [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype U] [DecidableEq U]
  {X : Fin 2 → Matrix I I ℂ} {Y : Fin 2 → Matrix O O ℂ} {T : Fin 2 → Matrix U U ℂ}

theorem grouped_pairwise (ht : ∀ i, IsQuantumState (T i))
    (ho : ∀ i j, 0 < ((T i * T j).trace).re) {K : Register r} (hk : PairwiseAux K)
    (e : Fin s ≃ ((Fin n → U) × Fin r)) :
    PairwiseAux (fun i => (tensorPowerMat (T i) n ⊗ₖ K i).submatrix e e) := by
  have state (i : Fin 2) : IsQuantumState ((tensorPowerMat (T i) n ⊗ₖ K i).submatrix e e) := by
    have h := tensorPowerMat_isQuantumState (ht i) n
    refine ⟨(h.1.kronecker (hk.2.1 i).1).submatrix e, ?_⟩
    rw [trace_group, trace_kronecker, h.2, (hk.2.1 i).2, one_mul]
  refine ⟨?_,state,fun i j => ?_⟩
  · by_contra! hs
    obtain rfl := Nat.eq_zero_of_le_zero hs
    have h := (state 0).2
    simp [trace] at h
  rw [submatrix_mul_equiv, trace_group, ← mul_kronecker_mul, tensorPowerMat_mul,
    trace_kronecker, tensorPowerMat_trace,
    trace_product_real (ht i).1.isHermitian (ht j).1.isHermitian,
    ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  exact mul_pos (pow_pos (ho i j) n) (hk.2.2 i j)

theorem absorb (ht : ∀ i, IsQuantumState (T i))
    (ho : ∀ i j, 0 < ((T i * T j).trace).re) {n r : ℕ} {K : Register r} (hk : PairwiseAux K)
    (hf : fixedBlocks (fun i => X i ⊗ₖ T i) (fun i => Y i ⊗ₖ T i) K n n) :
    ∃ (s : ℕ) (L : Register s), PairwiseAux L ∧ fixedBlocks X Y L n n := by
  let e := (Fintype.equivFin ((Fin n → U) × Fin r)).symm
  refine ⟨_,_,grouped_pairwise ht ho hk e,?_⟩
  obtain ⟨Φ,hΦ⟩ := hf
  refine ⟨relabel (groupWord I e) (groupWord O e) Φ,fun i => ?_⟩
  dsimp only at hΦ ⊢
  rw [← group_row, relabel_apply, hΦ i, group_row]

end CommonReturn
