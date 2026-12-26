import QuantumCommon.FcOneBlocks

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G U : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [Fintype U] [DecidableEq U] {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}
  {p r : Fin 2 → ℝ}

/-- Combine channels on orthogonal sectors by a single trace-preserving operation. -/
theorem fcJoin (T : CPTPMap I G) (S : CPTPMap U G) :
    ∃ L : CPTPMap (I ⊕ U) G, ∀ A,
      L.apply A = T.apply ((fcLeft I U)ᴴ * A * fcLeft I U) +
        S.apply ((fcRight I U)ᴴ * A * fcRight I U) := by
  let P : CPMap (I ⊕ U) G := ⟨T.krausLen, fun j => T.kraus j * (fcLeft I U)ᴴ⟩
  let Q : CPMap (I ⊕ U) G := ⟨S.krausLen, fun j => S.kraus j * (fcRight I U)ᴴ⟩
  have hp : P.krausSum = fcLeft I U * (fcLeft I U)ᴴ := by
    simpa only [P, Q, CPMap.krausSum, CPMap.apply, conjTranspose_conjTranspose] using kraus_gram T (fcLeft I U)ᴴ
  have hq : Q.krausSum = fcRight I U * (fcRight I U)ᴴ := by
    simpa only [P, Q, CPMap.krausSum, CPMap.apply, conjTranspose_conjTranspose] using kraus_gram S (fcRight I U)ᴴ
  obtain ⟨L,hL⟩ := merge_cp_branches P Q (by rw [hp,hq,fcLeft_add_right])
  refine ⟨L, fun A => ?_⟩
  rw [hL]
  congr 1
  · simpa only [P, Q, CPMap.krausSum, CPMap.apply, conjTranspose_conjTranspose] using (kraus_outputs T (fcLeft I U)ᴴ A).symm
  · simpa only [P, Q, CPMap.krausSum, CPMap.apply, conjTranspose_conjTranspose] using (kraus_outputs S (fcRight I U)ᴴ A).symm

theorem fcRows_left (X : Fin 2 → Sq I) (p : Fin 2 → ℝ) (i : Fin 2) :
    (fcLeft I (Fin 2))ᴴ * fcRows X p i * fcLeft I (Fin 2) = (p i : ℂ) • X i := by
  rw [fcRows_split, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, fcLeft_iso,
    ← Matrix.mul_assoc _ (fcRight _ _ * _), ← Matrix.mul_assoc _ (fcRight _ _),
    fcLeft_right, Matrix.zero_mul, Matrix.zero_mul, smul_zero, add_zero,
    Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc, fcLeft_iso, Matrix.mul_one]

theorem fcRows_right (X : Fin 2 → Sq I) (p : Fin 2 → ℝ) (i : Fin 2) :
    (fcRight I (Fin 2))ᴴ * fcRows X p i * fcRight I (Fin 2) =
      ((1-p i : ℝ) : ℂ) • letterState i := by
  rw [fcRows_split, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, fcRight_left,
    Matrix.zero_mul, Matrix.zero_mul, smul_zero, zero_add,
    ← Matrix.mul_assoc _ (fcRight _ _ * _), ← Matrix.mul_assoc _ (fcRight _ _),
    fcRight_iso, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc, fcRight_iso, Matrix.mul_one]

/-- One preparation channel for the whole family of flags. -/
theorem fcLetters (R : Fin 2 → Sq G) (hr : ∀ i, IsQuantumState (R i)) :
    ∃ U : CPTPMap (Fin 2) G, ∀ i, U.apply (letterState i) = R i := by
  apply (diagonal_exact_iff (fun i j : Fin 2 => if i = j then 1 else 0) R).mpr
  exact ⟨R, hr, fun i => by simp [ite_smul]⟩

/-- The same extension works for all choices of rows and weights. -/
theorem fcRows_extend_all (T : CPTPMap I G) (R : Fin 2 → Sq G)
    (hr : ∀ i, IsQuantumState (R i)) :
    ∃ L : CPTPMap (I ⊕ Fin 2) G, ∀ (X : Fin 2 → Sq I) (p : Fin 2 → ℝ) (i : Fin 2),
      L.apply (fcRows X p i) =
        (p i : ℂ) • T.apply (X i) + ((1-p i : ℝ) : ℂ) • R i := by
  obtain ⟨S,hS⟩ := fcLetters R hr
  obtain ⟨L,hL⟩ := fcJoin T S
  refine ⟨L, fun X p i => ?_⟩
  rw [hL, fcRows_left, fcRows_right, T.apply_smul, S.apply_smul, hS]

theorem fcRows_extend (T : CPTPMap I G) (R : Fin 2 → Sq G)
    (hr : ∀ i, IsQuantumState (R i)) (X : Fin 2 → Sq I) (p : Fin 2 → ℝ) :
    ∃ L : CPTPMap (I ⊕ Fin 2) G, ∀ i, L.apply (fcRows X p i) =
      (p i : ℂ) • T.apply (X i) + ((1-p i : ℝ) : ℂ) • R i := by
  obtain ⟨L,hL⟩ := fcRows_extend_all T R hr
  exact ⟨L,hL X p⟩

/-- A fixed physical channel induces one common channel and two fixed flag states. -/
theorem fcRows_restrict_all (L : CPTPMap (I ⊕ Fin 2) G) :
    ∃ (T : CPTPMap I G) (R : Fin 2 → Sq G), (∀ i, IsQuantumState (R i)) ∧
      ∀ (X : Fin 2 → Sq I) (p : Fin 2 → ℝ) (i : Fin 2),
        L.apply (fcRows X p i) =
          (p i : ℂ) • T.apply (X i) + ((1-p i : ℝ) : ℂ) • R i := by
  obtain ⟨T,hT⟩ := fcRestrict L (fcLeft I (Fin 2)) fcLeft_iso
  obtain ⟨S,hS⟩ := fcRestrict L (fcRight I (Fin 2)) fcRight_iso
  refine ⟨T, fun i => S.apply (letterState i), fun i =>
    ⟨S.apply_posSemidef (letter_state i).1, (S.apply_trace _).trans (letter_state i).2⟩, ?_⟩
  intro X p i
  rw [fcRows_split, L.apply_add, L.apply_smul, L.apply_smul, hT, ← hS]

end QuantumCommon
