import QuantumCommon.IndexOrderAllPairs

/-! Finite direct sums of exact channels with arbitrary block dimensions.
The channel first resolves the direct summand, then uses its Kraus family. -/

namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 800000

variable {E τ : Type} [Fintype E] [DecidableEq E]
    {I J : E → Type} [∀ e, Fintype (I e)] [∀ e, DecidableEq (I e)]
    [∀ e, Fintype (J e)] [∀ e, DecidableEq (J e)]

omit [∀ e, Fintype (I e)] [∀ e, DecidableEq (I e)] in
private theorem indexOrder_sum_diag {R : E → Type} [∀ e, Fintype (R e)]
    (A : ∀ e, R e → ∀ i, Sq (I i)) (h : ∀ e t i, e ≠ i → A e t i = 0) :
    (∑ z : Σ e, R e, blockDiagonal' (A z.1 z.2)) =
      blockDiagonal' (fun i => ∑ t, A i t i) := by
  rw [Fintype.sum_sigma]
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases he : i = j
  · subst j
    simp only [Matrix.sum_apply,blockDiagonal'_apply_eq]
    refine Finset.sum_eq_single i ?_ (fun hi => (hi (Finset.mem_univ i)).elim)
    intro e _ hne
    exact Finset.sum_eq_zero fun t _ => by rw [h e t i hne,Matrix.zero_apply]
  · simp only [Matrix.sum_apply,blockDiagonal'_apply_ne _ _ _ he,Finset.sum_const_zero]

theorem indexOrder_sum_exact (X : ∀ e, τ → Sq (I e)) (Y : ∀ e, τ → Sq (J e))
    (h : ∀ e, Exact (X e) (Y e)) :
    Exact (fun i => blockDiagonal' (fun e => X e i))
      (fun i => blockDiagonal' (fun e => Y e i)) := by
  choose T ht using h
  let R := fun e => Fin (T e).krausLen
  let L (e : E) (t : R e) : ∀ i, Matrix (J i) (I i) ℂ := Pi.single e ((T e).kraus t)
  let K := fun z : Σ e, R e => blockDiagonal' (L z.1 z.2)
  let f := Fintype.equivFin (Σ e, R e)
  have hK : ∑ t, (K (f.symm t))ᴴ * K (f.symm t) = 1 := by
    rw [← f.sum_comp]
    simp only [Equiv.symm_apply_apply,K,blockDiagonal'_conjTranspose,← blockDiagonal'_mul]
    rw [indexOrder_sum_diag (fun e t i => (L e t i)ᴴ * L e t i)]
    · simp only [L,Pi.single_eq_same]
      have hId : (fun e => ∑ t : R e, ((T e).kraus t)ᴴ * (T e).kraus t) =
          (1 : ∀ e, Sq (I e)) := funext fun e => (T e).trace_preserving
      rw [hId,blockDiagonal'_one]
    · intro e t i hne
      simp [L,Pi.single_eq_of_ne hne.symm]
  refine ⟨⟨⟨_,fun t => K (f.symm t)⟩,hK⟩,fun i => ?_⟩
  change ∑ t, K (f.symm t) * blockDiagonal' (fun e => X e i) * (K (f.symm t))ᴴ = _
  rw [← f.sum_comp]
  simp only [Equiv.symm_apply_apply,K,blockDiagonal'_conjTranspose,← blockDiagonal'_mul]
  rw [indexOrder_sum_diag (I := J) (fun e t j => L e t j * X j i * (L e t j)ᴴ)]
  · apply congrArg blockDiagonal'
    funext e
    simp only [L,Pi.single_eq_same]
    exact ht e i
  · intro e t j hne
    simp [L,Pi.single_eq_of_ne hne.symm]

end QuantumCommon
