import QuantumCommon.FcRows

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G U : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [Fintype U] [DecidableEq U] {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}
  {p r : Fin 2 → ℝ}

/-- Inclusion of the unmarked block. -/
def fcLeft (I U : Type) [DecidableEq I] : Matrix (I ⊕ U) I ℂ :=
  fromRows (1 : Sq I) 0

/-- Inclusion of the flag block. -/
def fcRight (I U : Type) [DecidableEq U] : Matrix (I ⊕ U) U ℂ :=
  fromRows 0 (1 : Sq U)

omit [DecidableEq U] in
theorem fcLeft_iso : (fcLeft I U)ᴴ * fcLeft I U = 1 := by
  simp [fcLeft, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]

omit [DecidableEq I] in
theorem fcRight_iso : (fcRight I U)ᴴ * fcRight I U = 1 := by
  simp [fcRight, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]

theorem fcLeft_right : (fcLeft I U)ᴴ * fcRight I U = 0 := by
  simp [fcLeft, fcRight, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]

theorem fcRight_left : (fcRight I U)ᴴ * fcLeft I U = 0 := by
  simp [fcLeft, fcRight, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]

theorem fcLeft_add_right :
    fcLeft I U * (fcLeft I U)ᴴ + fcRight I U * (fcRight I U)ᴴ = 1 := by
  simp only [fcLeft, fcRight, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromRows_mul_fromCols, conjTranspose_one, conjTranspose_zero, Matrix.one_mul,
    Matrix.zero_mul, Matrix.mul_zero, fromBlocks_add, zero_add, add_zero]
  ext (i|i) (j|j) <;> simp [Matrix.one_apply]

theorem fcRows_split (X : Fin 2 → Sq I) (p : Fin 2 → ℝ) (i : Fin 2) :
    fcRows X p i =
    (p i : ℂ) • (fcLeft I (Fin 2) * X i * (fcLeft I (Fin 2))ᴴ) +
    ((1-p i : ℝ) : ℂ) • (fcRight I (Fin 2) * letterState i * (fcRight I (Fin 2))ᴴ) := by
  have hs : letterState i = Matrix.single i i 1 := by
    ext a b
    by_cases h : a = b
    · subst b
      simp [letterState, Matrix.single_apply]
    · simp [letterState, Matrix.single_apply, Matrix.diagonal_apply_ne _ h]
      grind
  simp only [fcLeft, fcRight, fcRows, hs, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromRows_mul, conjTranspose_one, conjTranspose_zero, Matrix.one_mul,
    Matrix.zero_mul]
  ext (a|a) (b|b) <;> simp [Matrix.single_apply, mul_ite]

/-- Restriction of a channel along an isometry on its input. -/
theorem fcRestrict (T : CPTPMap I G) (V : Matrix I U ℂ) (hv : Vᴴ * V = 1) :
    ∃ S : CPTPMap U G, ∀ A, S.apply A = T.apply (V * A * Vᴴ) := by
  refine ⟨⟨⟨T.krausLen, fun j => T.kraus j * V⟩, (kraus_gram T V).trans hv⟩, fun A => ?_⟩
  exact (kraus_outputs T V A).symm

omit [DecidableEq I] in
/-- A state can be embedded without changing normalization. -/
theorem fcEmbed_state {V : Matrix I U ℂ} (hv : Vᴴ * V = 1)
    {A : Sq U} (ha : IsQuantumState A) : IsQuantumState (V * A * Vᴴ) := by
  refine ⟨ha.1.mul_mul_conjTranspose_same V, ?_⟩
  rw [trace_mul_cycle, hv, Matrix.one_mul, ha.2]

theorem fcRows_state (hx : ∀ i, IsQuantumState (X i)) (hp : ∀ i, 0 ≤ p i)
    (hu : ∀ i, p i ≤ 1) (i : Fin 2) : IsQuantumState (fcRows X p i) := by
  rw [fcRows_split]
  have hA := fcEmbed_state (U := I) (I := I ⊕ Fin 2)
    (V := fcLeft I (Fin 2)) fcLeft_iso (hx i)
  have hB := fcEmbed_state (V := fcRight I (Fin 2)) fcRight_iso (letter_state i)
  refine ⟨(hA.1.smul (show (0 : ℂ) ≤ (p i : ℂ) by exact_mod_cast hp i)).add
    (hB.1.smul (show (0 : ℂ) ≤ ((1-p i : ℝ) : ℂ) by exact_mod_cast sub_nonneg.mpr (hu i))), ?_⟩
  simp [trace_add, trace_smul, hA.2, hB.2]

end QuantumCommon
