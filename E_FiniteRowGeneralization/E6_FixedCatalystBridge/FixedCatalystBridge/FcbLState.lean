import FcbLFibers

namespace FixedCatalystBridge
open Matrix Finset QuantumCommon BlockDiagMemory QCert CriticalBlockStructure CatalyticStructure
open scoped MatrixOrder ComplexOrder Kronecker

variable {a : ℕ} {D : Fin a → Type} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]

theorem fiber_state (ha : 0 < a) {A : ∀ j, Sq (D j)} (h : ∀ j, IsQuantumState (A j)) :
    IsQuantumState (((1 / (a : ℝ) : ℝ) : ℂ) • fiberSum A) := by
  constructor
  · exact (fiber_positive (fun j => (h j).1)).smul (α := ℝ)
      (show 0 ≤ 1 / (a : ℝ) by positivity)
  · have eq (j : Fin a) : (insertCol (δ := D) j * A j * (insertCol (δ := D) j)ᴴ).trace = 1 := by
      rw [trace_mul_cycle, fiber_gram, Matrix.one_mul, (h j).2]
    rw [trace_smul, fiberSum, Matrix.trace_sum]
    simp [eq, (show (a : ℂ) ≠ 0 by exact_mod_cast ha.ne')]

theorem fiber_faithful (ha : 0 < a) {A : ∀ j, Sq (D j)} (h : ∀ j, IsFaithfulState (A j)) :
    IsFaithfulState (((1 / (a : ℝ) : ℝ) : ℂ) • fiberSum A) := by
  refine ⟨?_, (fiber_state ha (fun j => (h j).isQuantumState)).2⟩
  exact (fiber_definite (fun j => (h j).1)).smul (α := ℝ)
    (show 0 < 1 / (a : ℝ) by positivity)

theorem lift_columns {G : Type} [Fintype G] [DecidableEq G] {A B : Sq G}
    (h : LinearMap.range A.mulVecLin ≤ LinearMap.range B.mulVecLin) :
    ∃ C : Sq G, A = B * C := by
  have hc (j : G) : ∃ v, B.mulVecLin v = A.col j :=
    h ⟨Pi.single j 1, mulVec_single_one A j⟩
  choose v hv using hc
  exact ⟨Matrix.of (fun i j => v j i), Matrix.ext_col_iff.mpr fun j => (hv j).symm⟩

theorem fiber_range_le (c : ℂ) {A B : ∀ j, Sq (D j)}
    (h : ∀ j, LinearMap.range (A j).mulVecLin ≤ LinearMap.range (B j).mulVecLin) :
    LinearMap.range (c • fiberSum A).mulVecLin ≤ LinearMap.range (c • fiberSum B).mulVecLin := by
  choose C hc using fun j => lift_columns (h j)
  have e : c • fiberSum A = (c • fiberSum B) * fiberSum C := by
    rw [Matrix.smul_mul, fiber_mul, funext hc]
  rw [e, mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

theorem power_range_le {G : Type} [Fintype G] [DecidableEq G] {A B : Sq G}
    (h : LinearMap.range A.mulVecLin ≤ LinearMap.range B.mulVecLin) (n : ℕ) :
    LinearMap.range (tensorPowerMat A n).mulVecLin ≤
      LinearMap.range (tensorPowerMat B n).mulVecLin := by
  obtain ⟨C, rfl⟩ := lift_columns h
  rw [← tensorPowerMat_mul, mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

theorem power_state {G : Type} [Fintype G] [DecidableEq G] {A : Sq G} (h : IsQuantumState A) (n : ℕ) :
    IsQuantumState (tensorPowerMat A n) :=
  ⟨tensorPowerMat_posSemidef h.1 _, by rw [tensorPowerMat_trace, h.2, one_pow]⟩

end FixedCatalystBridge
