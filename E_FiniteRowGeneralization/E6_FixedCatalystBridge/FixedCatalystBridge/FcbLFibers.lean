import CriticalBlockStructure

namespace FixedCatalystBridge
open Matrix Finset QuantumCommon BlockDiagMemory QCert CriticalBlockStructure CatalyticStructure
open scoped MatrixOrder ComplexOrder Kronecker

variable {a : ℕ} {D : Fin a → Type} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]

theorem fiber_gram (D : Fin a → Type) [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
    (j : Fin a) :
    (insertCol (δ := D) j)ᴴ * insertCol (δ := D) j = 1 := by
  rw [times_insert]
  ext x y : 1
  simp [columns, insertCol, Matrix.one_apply, id]

theorem fiber_orthogonal (D : Fin a → Type) [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
    {j k : Fin a} (h : j ≠ k) :
    (insertCol (δ := D) j)ᴴ * insertCol (δ := D) k = 0 := by
  rw [times_insert]
  ext x y : 1
  have g : (Sigma.mk k y : Σ j, D j) ≠ Sigma.mk j x :=
    fun u => h (congrArg Sigma.fst u.symm)
  simp [columns, insertCol, id, g.symm]

theorem fiber_total (D : Fin a → Type) [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] :
    ∑ j, insertCol (δ := D) j * (insertCol (δ := D) j)ᴴ = 1 := by
  let U : Sq (Σ j, D j) := 1
  have eq : U * Uᴴ = 1 := by simp [U]
  refine Eq.trans ?_ eq
  ext x y : 1
  rw [Matrix.mul_apply, Fintype.sum_sigma, Matrix.sum_apply]
  rfl

def fiberSum (A : ∀ j, Sq (D j)) : Sq (Σ j, D j) :=
  ∑ j, insertCol (δ := D) j * A j * (insertCol (δ := D) j)ᴴ

theorem fiber_right (A : ∀ j, Sq (D j)) (j : Fin a) :
    fiberSum A * insertCol (δ := D) j = insertCol (δ := D) j * A j := by
  unfold fiberSum
  rw [Matrix.sum_mul, Finset.sum_eq_single j]
  · rw [Matrix.mul_assoc, fiber_gram, Matrix.mul_one]
  · intro k _ h
    rw [Matrix.mul_assoc, fiber_orthogonal D h, Matrix.mul_zero]
  · simp

theorem fiber_mul (A B : ∀ j, Sq (D j)) :
    fiberSum A * fiberSum B = fiberSum (fun j => A j * B j) := by
  change fiberSum A * (∑ j, insertCol (δ := D) j * B j * (insertCol (δ := D) j)ᴴ) = _
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, fiber_right, Matrix.mul_assoc (insertCol (δ := D) j) (A j)]

theorem fiber_identity (D : Fin a → Type) [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] :
    fiberSum (fun j => (1 : Sq (D j))) = 1 := by
  simp only [fiberSum, Matrix.mul_one, fiber_total]

theorem fiber_positive {A : ∀ j, Sq (D j)} (h : ∀ j, (A j).PosSemidef) :
    (fiberSum A).PosSemidef :=
  Matrix.posSemidef_sum univ fun j _ => (h j).mul_mul_conjTranspose_same (insertCol (δ := D) j)

theorem fiber_definite {A : ∀ j, Sq (D j)} (h : ∀ j, (A j).PosDef) :
    (fiberSum A).PosDef := by
  apply (fiber_positive (fun j => (h j).posSemidef)).posDef_iff_isUnit.mpr
  refine IsUnit.of_mul_eq_one (fiberSum (fun j => (A j)⁻¹)) ?_
  have hu (j : Fin a) := Matrix.mul_nonsing_inv (A j) ((Matrix.isUnit_iff_isUnit_det _).mp (h j).isUnit)
  rw [fiber_mul]
  simp only [hu, fiber_identity]

end FixedCatalystBridge
