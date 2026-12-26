import PairLimit

noncomputable section
namespace CircleRead
open Matrix JointGrid QCert RegularBridge CongruentForms
open scoped MatrixOrder ComplexOrder

theorem sandwich_swap {D : Type} [Fintype D] [DecidableEq D] {M N : Sq D}
    (m : M.PosDef) (n : N.PosDef) (q : ℝ) :
    (massPower (CFC.sqrt M * N * CFC.sqrt M) q).trace.re =
      (massPower (CFC.sqrt N * M * CFC.sqrt N) q).trace.re := by
  let U := CFC.sqrt N * CFC.sqrt M
  have u : IsUnit U := (form_sqrt_pos n).isUnit.mul (form_sqrt_pos m).isUnit
  have l : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp u)
  have a : Uᴴ * U = CFC.sqrt M * N * CFC.sqrt M := by
    unfold U
    rw [conjTranspose_mul, form_root_self, form_root_self, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ (CFC.sqrt N) (CFC.sqrt N), CFC.sqrt_mul_sqrt_self _ n.posSemidef.nonneg]
  have b : U * Uᴴ = CFC.sqrt N * M * CFC.sqrt N := by
    unfold U
    rw [conjTranspose_mul, form_root_self, form_root_self, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ (CFC.sqrt M) (CFC.sqrt M), CFC.sqrt_mul_sqrt_self _ m.posSemidef.nonneg]
  have e := mass_intertwine (Matrix.posSemidef_conjTranspose_mul_self U)
    (Matrix.posSemidef_self_mul_conjTranspose U) (Matrix.mul_assoc U Uᴴ U).symm q
  have t := congrArg (fun A : Sq D => (U⁻¹ * A).trace.re) e
  rw [← a, ← b]
  rw [← Matrix.mul_assoc U⁻¹, l, Matrix.one_mul, ← Matrix.mul_assoc U⁻¹, Matrix.trace_mul_cycle,
    mul_eq_one_comm.mp l, Matrix.one_mul] at t
  exact t

end CircleRead
#print axioms CircleRead.sandwich_swap
