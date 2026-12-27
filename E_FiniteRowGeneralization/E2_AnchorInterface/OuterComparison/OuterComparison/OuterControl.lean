import Base
import BlockDiagMemory.Basic

/-! A channel selected by a classical register preserves the register
and acts on each diagonal block by its prescribed Kraus family. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped Kronecker

variable {I J G : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype G] [DecidableEq G]

theorem outer_control_blocks (T : G → CPTPMap I J) :
    ∃ Φ : CPTPMap (I × G) (J × G), ∀ (W : Sq I) (U : Sq G),
      Φ.apply (W ⊗ₖ U) = ∑ a, (T a).apply W ⊗ₖ single a a (U a a) := by
  let K := fun z : Σ a, Fin (T a).krausLen =>
    (T z.1).kraus z.2 ⊗ₖ single z.1 z.1 (1 : ℂ)
  let e := Fintype.equivFin (Σ a, Fin (T a).krausLen)
  have sum_left {L H : Type} [Fintype H] (A : H → Sq L) (B : Sq G) :
      (∑ j, A j ⊗ₖ B) = (∑ j, A j) ⊗ₖ B := by
    ext ⟨i,a⟩ ⟨j,b⟩ : 1
    simp only [Matrix.sum_apply, kronecker_apply, Finset.sum_mul]
  have hk : ∑ j, (K (e.symm j))ᴴ * K (e.symm j) = 1 := by
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sigma, K, conjTranspose_kronecker,
      ← mul_kronecker_mul, conjTranspose_single, star_one, single_mul_single_same, one_mul,
      sum_left, CPTPMap.trace_preserving]
    rw [← one_kronecker_one (α := ℂ) (m := I) (n := G)]
    conv_rhs => rw [← Matrix.sum_single_one (m := G)]
    ext ⟨i,a⟩ ⟨j,b⟩ : 1
    simp only [Matrix.sum_apply, kronecker_apply, Finset.mul_sum]
  refine ⟨⟨⟨_,fun j => K (e.symm j)⟩,hk⟩,fun W U => ?_⟩
  change ∑ j, K (e.symm j) * (W ⊗ₖ U) * (K (e.symm j))ᴴ = _
  rw [← e.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_sigma, K, conjTranspose_kronecker,
    ← mul_kronecker_mul, conjTranspose_single, star_one, single_mul_mul_single, one_mul,
    mul_one, sum_left, CPTPMap.apply, CPMap.apply]

theorem outer_control (T : G → CPTPMap I J) :
    ∃ Φ : CPTPMap (I × G) (J × G),
      (∀ (W : Sq I) (a : G),
        Φ.apply (W ⊗ₖ diagonal (fun b => if b = a then (1 : ℂ) else 0)) =
          (T a).apply W ⊗ₖ diagonal (fun b => if b = a then (1 : ℂ) else 0)) ∧
      ∀ (W : Sq I) (Z : Sq J), (∀ a, (T a).apply W = Z) → ∀ u : G → ℂ,
        Φ.apply (W ⊗ₖ diagonal u) = Z ⊗ₖ diagonal u := by
  obtain ⟨Φ,hΦ⟩ := outer_control_blocks T
  have diag (Z : Sq J) (u : G → ℂ) :
      Z ⊗ₖ diagonal u = ∑ a, Z ⊗ₖ single a a (u a) := by
    rw [← Matrix.sum_single_eq_diagonal]
    ext ⟨i,a⟩ ⟨j,b⟩ : 1
    simp only [Matrix.sum_apply, kronecker_apply, Finset.mul_sum]
  refine ⟨Φ,?_,?_⟩
  · intro W a
    rw [hΦ,diag]
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : b = a
    · subst b
      rw [diagonal_apply_eq]
    · simp [h]
  · intro W Z h u
    simp only [hΦ,diagonal_apply_eq,h,diag Z]

end QuantumCommon
