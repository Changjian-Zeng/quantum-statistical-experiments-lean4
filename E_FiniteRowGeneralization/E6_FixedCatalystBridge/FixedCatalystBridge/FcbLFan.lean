import FcbLGlue

namespace FixedCatalystBridge
open Matrix Finset QuantumCommon BlockDiagMemory QCert CriticalBlockStructure CatalyticStructure
open scoped MatrixOrder ComplexOrder Kronecker

variable {a : ℕ} {D : Fin a → Type} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]

variable {I : Type} [Fintype I] [DecidableEq I]

def frontCol (I : Type) [DecidableEq I] (D : Fin a → Type) [∀ j, DecidableEq (D j)]
    (j : Fin a) : Matrix (I × Σ j, D j) (I × D j) ℂ :=
  (1 : Sq I) ⊗ₖ insertCol (δ := D) j

theorem front_gram (I : Type) [Fintype I] [DecidableEq I]
    (D : Fin a → Type) [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] (j : Fin a) :
    (frontCol I D j)ᴴ * frontCol I D j = 1 := by
  rw [frontCol, conjTranspose_kronecker, ← mul_kronecker_mul, fiber_gram,
    conjTranspose_one, Matrix.one_mul, one_kronecker_one]

omit [Fintype I] [DecidableEq I] in
theorem tensor_sum_fibers {J : Type} (A : Sq I) (B : Fin a → Sq J) :
    A ⊗ₖ (∑ j, B j) = ∑ j, A ⊗ₖ B j := by
  ext x y : 1
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

theorem front_total (I : Type) [Fintype I] [DecidableEq I]
    (D : Fin a → Type) [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] :
    ∑ j, frontCol I D j * (frontCol I D j)ᴴ = 1 := by
  simp only [frontCol, conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one,
    Matrix.one_mul, ← tensor_sum_fibers, fiber_total, one_kronecker_one]

theorem front_extract (A : Sq I) (B : ∀ j, Sq (D j)) (c : ℂ) (j : Fin a) :
    (frontCol I D j)ᴴ * (A ⊗ₖ (c • fiberSum B)) * frontCol I D j = c • (A ⊗ₖ B j) := by
  rw [frontCol, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
    conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, Matrix.smul_mul,
    fiber_right, Matrix.mul_smul, ← Matrix.mul_assoc, fiber_gram, Matrix.one_mul, kronecker_smul]

theorem front_pack (A : Sq I) (B : ∀ j, Sq (D j)) (c : ℂ) :
    ∑ j, frontCol I D j * (c • (A ⊗ₖ B j)) * (frontCol I D j)ᴴ = A ⊗ₖ (c • fiberSum B) := by
  simp only [frontCol, conjTranspose_kronecker, Matrix.mul_smul, Matrix.smul_mul,
    ← mul_kronecker_mul, conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
    ← Finset.smul_sum, ← tensor_sum_fibers, kronecker_smul, fiberSum]

theorem fan_exact {T J : Type} [Fintype J] [DecidableEq J] (X : T → Sq I) (Y : T → Sq J)
    (B : ∀ j, T → Sq (D j)) (c : ℂ) (e : Equiv.Perm (Fin a))
    (h : ∀ j, Exact (fun i => X i ⊗ₖ B j i) (fun i => Y i ⊗ₖ B (e j) i)) :
    Exact (fun i => X i ⊗ₖ (c • fiberSum (fun j => B j i)))
      (fun i => Y i ⊗ₖ (c • fiberSum (fun j => B j i))) := by
  choose Φ hΦ using h
  obtain ⟨Ψ, hΨ⟩ := glue_channels (frontCol I D) (fun j => frontCol J D (e j))
    (front_total I D) (fun j => front_gram J D (e j)) Φ
  refine ⟨Ψ, fun i => ?_⟩
  dsimp only at hΦ ⊢
  rw [hΨ, ← front_pack (Y i)]
  simp only [front_extract, apply_scale, hΦ]
  exact Equiv.sum_comp e (fun j => frontCol J D j * (c • (Y i ⊗ₖ B j i)) * (frontCol J D j)ᴴ)

end FixedCatalystBridge
