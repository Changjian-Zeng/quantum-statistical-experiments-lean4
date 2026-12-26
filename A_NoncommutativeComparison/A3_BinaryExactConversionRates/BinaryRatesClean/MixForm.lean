import ReadMatrix

noncomputable section
namespace CircleRead
open Matrix QCert JointGrid ExteriorPowers
open scoped MatrixOrder ComplexOrder

variable {L : Type} [Fintype L]

theorem mix_form (W : Packet L) (i j : PhaseLabel L) (a b : ℝ)
    (p : 0 ≤ a) (q : 0 ≤ b) (u : a + b = 1) :
    (a • (readOp i W)⁻¹ + b • (readOp j W)⁻¹).PosDef := by
  rcases p.eq_or_lt with e | e
  · rw [← e, zero_smul, zero_add, show b = 1 by linarith, one_smul]
    exact (read_pos j W).inv
  · exact ((read_pos i W).inv.smul e).add_posSemidef ((read_pos j W).inv.posSemidef.smul q)

theorem mix_eval (W : Packet L) (i j : PhaseLabel L) (a b : ℝ) (x : W.D → ℂ) :
    (star x ⬝ᵥ (a • (readOp i W)⁻¹ + b • (readOp j W)⁻¹) *ᵥ x).re =
      a * low i W x + b * low j W x := by
  simp only [← read_value, inverseForm, add_mulVec, smul_mulVec, dotProduct_add,
    dotProduct_smul, Complex.add_re, Complex.smul_re, smul_eq_mul]

end CircleRead

#print axioms CircleRead.mix_form
#print axioms CircleRead.mix_eval
