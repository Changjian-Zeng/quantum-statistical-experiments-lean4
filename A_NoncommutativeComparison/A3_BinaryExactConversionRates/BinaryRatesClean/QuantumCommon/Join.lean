import QuantumCommon.Core
import QuantumCommon.Transport

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped Kronecker

/-- Reindex a long word as a pair of words, also when a length is zero. -/
def splitWord (ι : Type) (n k : ℕ) :
    (Fin (n+k) → ι) ≃ ((Fin n → ι) × (Fin k → ι)) :=
  (Fin.appendEquiv n k).symm

theorem tensor_split {ι : Type} (A : Matrix ι ι ℂ) (n k : ℕ) :
    tensorPowerMat A (n+k) =
      (tensorPowerMat A n ⊗ₖ tensorPowerMat A k).submatrix (splitWord ι n k) (splitWord ι n k) := by
  ext x y
  rw [tensorPowerMat_apply, Fin.prod_univ_add]
  rfl

private theorem kron_sums {ι α : Type} {s t : ℕ} (A : Fin s → Matrix ι ι ℂ)
    (B : Fin t → Matrix α α ℂ) :
    (∑ i, ∑ j, A i ⊗ₖ B j) = (∑ i, A i) ⊗ₖ (∑ j, B j) := by
  ext ⟨u,v⟩ ⟨w,z⟩
  simp only [Matrix.sum_apply, kronecker_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

variable {ι ο α β τ : Type} [Fintype ι] [Fintype ο] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq ο] [DecidableEq α] [DecidableEq β]

/-- Each pair of Kraus labels acts independently on the two registers. -/
def kronChannel (Φ : CPTPMap ι ο) (Ψ : CPTPMap α β) : CPTPMap (ι × α) (ο × β) where
  krausLen := Φ.krausLen * Ψ.krausLen
  kraus := fun r =>
    Φ.kraus (finProdFinEquiv.symm r).1 ⊗ₖ Ψ.kraus (finProdFinEquiv.symm r).2
  trace_preserving := by
    rw [← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, conjTranspose_kronecker,
      ← mul_kronecker_mul]
    rw [kron_sums, Φ.trace_preserving, Ψ.trace_preserving, one_kronecker_one]

theorem kron_apply (Φ : CPTPMap ι ο) (Ψ : CPTPMap α β) (A : Matrix ι ι ℂ) (B : Matrix α α ℂ) :
    (kronChannel Φ Ψ).apply (A ⊗ₖ B) = Φ.apply A ⊗ₖ Ψ.apply B := by
  unfold kronChannel CPTPMap.apply CPMap.apply
  dsimp only
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, conjTranspose_kronecker,
    ← mul_kronecker_mul]
  exact kron_sums _ _

theorem exact_kron {X : τ → Matrix ι ι ℂ} {Y : τ → Matrix ο ο ℂ}
    {Z : τ → Matrix α α ℂ} {W : τ → Matrix β β ℂ} (h : Exact X Y) (g : Exact Z W) :
    Exact (fun i => X i ⊗ₖ Z i) (fun i => Y i ⊗ₖ W i) := by
  obtain ⟨Φ,hΦ⟩ := h
  obtain ⟨Ψ,hΨ⟩ := g
  exact ⟨kronChannel Φ Ψ, fun i => by rw [kron_apply, hΦ i, hΨ i]⟩

/-- Both blocks use the same unknown row label. -/
theorem exact_add {X : τ → Matrix ι ι ℂ} {Y : τ → Matrix ο ο ℂ} {n m k l : ℕ}
    (h : Exact (fun i => tensorPowerMat (X i) n) (fun i => tensorPowerMat (Y i) m))
    (g : Exact (fun i => tensorPowerMat (X i) k) (fun i => tensorPowerMat (Y i) l)) :
    Exact (fun i => tensorPowerMat (X i) (n+k)) (fun i => tensorPowerMat (Y i) (m+l)) := by
  obtain ⟨Φ,hΦ⟩ := exact_kron h g
  refine ⟨relabel (splitWord ι n k) (splitWord ο m l) Φ, fun i => ?_⟩
  dsimp only at hΦ ⊢
  rw [tensor_split, tensor_split (Y i), relabel_apply, hΦ i]

end QuantumCommon

