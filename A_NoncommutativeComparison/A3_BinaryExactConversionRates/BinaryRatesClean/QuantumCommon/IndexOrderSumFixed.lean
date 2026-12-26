import QuantumCommon.IndexOrderSumSupport

/-! Reindex the direct sum of local product systems and normalize each
auxiliary row. All labels use the same channel after this transformation. -/

namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 800000

variable {E τ I J : Type} [Fintype E] [DecidableEq E] {K : E → Type}

private def indexOrder_split (I : Type) (K : E → Type) :
    I × (Σ e, K e) ≃ (Σ e, I × K e) where
  toFun p := ⟨p.2.1,p.1,p.2.2⟩
  invFun q := (q.2.1,⟨q.1,q.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype E] in
private theorem indexOrder_split_tensor (A : Sq I) (P : ∀ e, Sq (K e)) :
    (blockDiagonal' (fun e => A ⊗ₖ P e)).submatrix (indexOrder_split I K) (indexOrder_split I K) =
      A ⊗ₖ blockDiagonal' P := by
  ext ⟨x,⟨e,i⟩⟩ ⟨y,⟨f,j⟩⟩
  by_cases he : e = f
  · subst f
    simp only [submatrix_apply,indexOrder_split,Equiv.coe_fn_mk,blockDiagonal'_apply_eq,
      kronecker_apply]
  · simp only [submatrix_apply,indexOrder_split,Equiv.coe_fn_mk,blockDiagonal'_apply_ne _ _ _ he,
      kronecker_apply,mul_zero]

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [∀ e, Fintype (K e)] [∀ e, DecidableEq (K e)]
    {X : τ → Sq I} {Y : τ → Sq J} {n m : ℕ}

theorem indexOrder_sum_fixed (D : ∀ e, τ → Sq (K e))
    (h : ∀ e, fixedBlocks X Y (D e) n m) (r : τ → ℂ) :
    fixedBlocks X Y (fun i => r i • blockDiagonal' (fun e => D e i)) n m := by
  let P := fun e i => tensorPowerMat (X i) n ⊗ₖ D e i
  let Q := fun e i => tensorPowerMat (Y i) m ⊗ₖ D e i
  have ht := indexOrder_sum_exact (I := fun e => (Fin n → I) × K e)
    (J := fun e => (Fin m → J) × K e) P Q h
  have hg := (common_relabel_iff (indexOrder_split (Fin n → I) K)
    (indexOrder_split (Fin m → J) K)
    (fun i => blockDiagonal' (fun e => P e i))
    (fun i => blockDiagonal' (fun e => Q e i))).mp ht
  obtain ⟨T,hT⟩ := hg
  simp only [P,Q,indexOrder_split_tensor] at hT
  refine ⟨T,fun i => ?_⟩
  dsimp only
  rw [kronecker_smul,kronecker_smul,T.apply_smul,hT]

theorem indexOrder_sum_all (D : ∀ e, τ → Sq (K e))
    (hp : ∀ e i, (D e i).PosSemidef) (hn : ∀ i, ∃ e, (D e i).trace ≠ 0)
    (hs : ∀ i j, ∃ e, SharedRange (D e i) (D e j))
    (h : ∀ e, fixedBlocks X Y (D e) n m) : indexAllPairs X Y n m := by
  have he (i : τ) : ∃ z : ℂ, z ≠ 0 ∧
      IsQuantumState (z • blockDiagonal' (fun e => D e i)) := by
    obtain ⟨e,he⟩ := hn i
    exact indexOrder_sum_state (fun f => D f i) (fun f => hp f i) e he
  choose z hz hd using he
  refine Or.inr ⟨Σ e, K e,inferInstance,inferInstance,
    fun i => z i • blockDiagonal' (fun e => D e i),hd,?_,indexOrder_sum_fixed D h z⟩
  intro i j
  obtain ⟨e,he⟩ := hs i j
  exact indexOrder_sum_shared (fun f => D f i) (fun f => D f j) e he (hz i) (hz j)

end QuantumCommon
