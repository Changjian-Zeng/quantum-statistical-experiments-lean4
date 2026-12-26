import VectorConclusion

noncomputable section
namespace TargetForms
open Matrix QCert QuantumCommon BlockDiagMemory CongruentForms RayForms
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 900000

variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
theorem full_gram {J : Matrix E D ℂ} (hj : J ≠ 0) :
    0 < (J * Jᴴ).trace.re ∧ Jᴴ * J ≤ (J * Jᴴ).trace.re • (1 : Sq D) := by
  rw [Matrix.trace_mul_comm J Jᴴ]
  have p := Matrix.posSemidef_conjTranspose_mul_self J
  have nn := (Complex.nonneg_iff.mp p.trace_nonneg).1
  have le : Jᴴ * J ≤ (Jᴴ * J).trace.re • (1 : Sq D) := by
    simpa only [Complex.coe_smul] using (loewnerLE_iff_le _ _).mp (psd_le_trace_re_smul_one p)
  refine ⟨nn.lt_of_ne ?_, le⟩
  intro e
  rw [← e, zero_smul] at le
  exact hj (Matrix.conjTranspose_mul_self_eq_zero.mp (le_antisymm le p.nonneg))

theorem full_trace_order {A : Sq D} {B : Sq E} (ha : A.PosDef) (hb : B.PosDef)
    {J : Matrix E D ℂ} (hj : J ≠ 0) :
    0 < (J * A * Jᴴ * B⁻¹).trace.re ∧
      J * A * Jᴴ ≤ (J * A * Jᴴ * B⁻¹).trace.re • B := by
  rw [Matrix.trace_mul_comm (J * A * Jᴴ) B⁻¹]
  obtain ⟨nn, le⟩ := trace_bound ha hb J
  refine ⟨nn.lt_of_ne ?_, le⟩
  intro e
  rw [← e, zero_smul] at le
  have zero := le_antisymm le (ha.posSemidef.mul_mul_conjTranspose_same J).nonneg
  have p := (Matrix.le_iff.mp (trace_dominate Matrix.PosSemidef.one ha).2).mul_mul_conjTranspose_same J
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.le_iff, Matrix.mul_one, Matrix.mul_smul,
    Matrix.smul_mul, zero, smul_zero] at p
  have eq := le_antisymm p (Matrix.posSemidef_self_mul_conjTranspose J).nonneg
  exact (full_gram hj).1.ne' (by rw [eq, trace_zero, Complex.zero_re])

end TargetForms

#print axioms TargetForms.full_gram
#print axioms TargetForms.full_trace_order
