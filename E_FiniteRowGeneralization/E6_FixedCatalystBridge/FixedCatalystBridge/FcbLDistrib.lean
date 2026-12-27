import FcbLift

namespace FixedCatalystBridge
open Matrix Finset QuantumCommon BlockDiagMemory QCert CriticalBlockStructure CatalyticStructure
open scoped MatrixOrder ComplexOrder Kronecker

variable {a : ℕ} {D : Fin a → Type} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]

theorem fiber_cross (A : ∀ j, Sq (D j)) (j k : Fin a) (x : D j) (y : D k) :
    fiberSum A ⟨j,x⟩ ⟨k,y⟩ =
      ((insertCol (δ := D) j)ᴴ * insertCol (δ := D) k * A k) x y := by
  rw [Matrix.mul_assoc, ← fiber_right, ← Matrix.mul_assoc, times_insert]
  simp only [columns, submatrix_apply, id_eq]
  rw [← conjTranspose_conjTranspose ((insertCol (δ := D) j)ᴴ * fiberSum A),
    conjTranspose_mul, conjTranspose_conjTranspose, times_insert]
  simp [columns]

theorem fiber_diag (A : ∀ j, Sq (D j)) (j : Fin a) (x y : D j) :
    fiberSum A ⟨j,x⟩ ⟨j,y⟩ = A j x y := by
  rw [fiber_cross, fiber_gram, Matrix.one_mul]

theorem fiber_off (A : ∀ j, Sq (D j)) {j k : Fin a} (h : j ≠ k) (x : D j) (y : D k) :
    fiberSum A ⟨j,x⟩ ⟨k,y⟩ = 0 := by
  rw [fiber_cross, fiber_orthogonal D h, Matrix.zero_mul, Matrix.zero_apply]

theorem fiber_distrib {H : Type} [Fintype H] [DecidableEq H]
    (A : ∀ j, Sq (D j)) (B : Sq H) (c : ℂ) :
    ((c • fiberSum A) ⊗ₖ B) =
      (c • fiberSum (D := fun j => D j × H) (fun j => A j ⊗ₖ B)).submatrix
        (Equiv.sigmaProdDistrib D H) (Equiv.sigmaProdDistrib D H) := by
  ext ⟨⟨j, x⟩, w⟩ ⟨⟨k, y⟩, z⟩ : 1
  change (c • fiberSum A ⟨j,x⟩ ⟨k,y⟩) * B w z =
    c • fiberSum (D := fun j => D j × H) (fun j => A j ⊗ₖ B) ⟨j,x,w⟩ ⟨k,y,z⟩
  by_cases h : j = k
  · subst k
    rw [fiber_diag, fiber_diag, kroneckerMap_apply, smul_mul_assoc]
  · rw [fiber_off A h, fiber_off _ h, smul_zero, zero_mul]

theorem twin_fixed {I J H G T : Type} [Fintype I] [Fintype J] [Fintype H] [Fintype G]
    [DecidableEq I] [DecidableEq J] [DecidableEq H] [DecidableEq G]
    {X : T → Sq I} {Y : T → Sq J} {K : T → Sq H} {L : T → Sq G}
    (h : Exact K L ∧ Exact L K) {n m : ℕ} (g : fixedBlocks X Y K n m) :
    fixedBlocks X Y L n m :=
  exact_trans (exact_kron (exact_id (fun i => tensorPowerMat (X i) n)) h.2)
    (exact_trans g (exact_kron (exact_id (fun i => tensorPowerMat (Y i) m)) h.1))

theorem strip_trivial {I J T : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Unique J] (X : T → Sq I) :
    Exact (fun i => X i ⊗ₖ (1 : Sq J)) X ∧ Exact X (fun i => X i ⊗ₖ (1 : Sq J)) := by
  apply relabel_pair (Equiv.prodUnique I J)
  intro i
  ext x y : 1
  rw [kroneckerMap_apply, Matrix.one_apply, ite_eq_left (Subsingleton.elim _ _), mul_one]
  rfl

end FixedCatalystBridge
