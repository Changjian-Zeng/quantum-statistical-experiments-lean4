import QuantumCommon.JdDiag
import QuantumCommon.MaskPrepareBase

/-! Counterexamples to dropping the cross-row conditions. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 2200000

theorem jdAct_cross_same {I : Type} [Fintype I] [DecidableEq I]
    {X : Fin 2 → Matrix I I ℂ} (hx : X 0 = X 1) :
    ¬ Exact X (fun i => letterState i) := by
  rintro ⟨D,h⟩
  have he : letterState (0 : Fin 2) = letterState (1 : Fin 2) :=
    (h 0).symm.trans ((congrArg D.apply hx).trans (h 1))
  have h0 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) he
  simp [letterState] at h0

/-- Even a globally positive Gram remainder cannot replace off-block equality.
    Both rows use the same one-dimensional input and have unit trace. -/
theorem jdAct_cross_diag :
    ∃ A : Matrix (Fin 1) (Σ _ : Fin 2, Fin 1) ℂ,
    ∃ T : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ,
    ∃ Y : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ,
    ∃ L : Fin 0 → Matrix (Fin 2) (Σ _ : Fin 2, Fin 1) ℂ,
      let D := Aᴴ*A - ∑ e, (L e)ᴴ * L e
      (∀ j, IsQuantumState (columns A j * T j * (columns A j)ᴴ)) ∧
      (∀ j, IsQuantumState (Y j)) ∧
      D.PosSemidef ∧
      (∀ j, (D.submatrix (Sigma.mk j) (Sigma.mk j)).PosSemidef) ∧
      (∀ j, (Y j - ∑ e, columns (L e) j * T j * (columns (L e) j)ᴴ).PosSemidef) ∧
      (∃ x y, x.1 ≠ y.1 ∧ D x y ≠ 0) ∧
      ¬ Exact (fun j => columns A j * T j * (columns A j)ᴴ) Y := by
  let A : Matrix (Fin 1) (Σ _ : Fin 2, Fin 1) ℂ := Matrix.of fun _ _ => 1
  have hA (j : Fin 2) : columns A j = 1 := by
    ext x y
    simp [columns, A, Matrix.one_apply, Subsingleton.elim x y]
  have hid : IsQuantumState (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
    ⟨PosSemidef.one, by simp⟩
  refine ⟨A, fun _ => 1, letterState, fun _ => 0, ?_⟩
  dsimp only
  simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
  refine ⟨fun j => ?_, letter_state, posSemidef_conjTranspose_mul_self A,
    fun j => (posSemidef_conjTranspose_mul_self A).submatrix _, fun j => (letter_state j).1,
    ⟨⟨0,0⟩, ⟨1,0⟩, by decide, ?_⟩, jdAct_cross_same ?_⟩
  · simpa only [hA, conjTranspose_one, Matrix.mul_one] using hid
  · simp [A, Matrix.mul_apply]
  · simp [hA]

/-- A complete sum of positive effects need not route each residual to
    its own row. The first effect also reads the other state with mass one. -/
theorem jdAct_cross_residual :
    ∃ A : Matrix (Fin 1) (Fin 1) ℂ,
    ∃ T : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ,
    ∃ Y : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ,
    ∃ L : Fin 0 → Matrix (Fin 2) (Fin 1) ℂ,
    ∃ G : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ,
      (∀ j, IsQuantumState (A * T j * Aᴴ)) ∧
      (∀ j, IsQuantumState (Y j)) ∧
      ((∑ e, (L e)ᴴ * L e) + ∑ j, G j = Aᴴ*A) ∧
      (∀ j, (G j).PosSemidef) ∧
      (∀ j, (Y j - ∑ e, L e * T j * (L e)ᴴ).PosSemidef) ∧
      (G 0 * T 1).trace = 1 ∧
      ¬ Exact (fun j => A * T j * Aᴴ) Y := by
  have hid : IsQuantumState (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
    ⟨PosSemidef.one, by simp⟩
  refine ⟨1, fun _ => 1, letterState, fun _ => 0, fun j => if j = 0 then 1 else 0,
    fun _ => by simpa using hid, letter_state, ?_, ?_, ?_, ?_, jdAct_cross_same rfl⟩
  · simp
  · intro j
    dsimp only
    split
    · exact PosSemidef.one
    · exact PosSemidef.zero
  · intro j
    simpa using (letter_state j).1
  · simp

end QuantumCommon
