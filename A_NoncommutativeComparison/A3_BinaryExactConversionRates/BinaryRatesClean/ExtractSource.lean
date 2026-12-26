import LiftDefs

noncomputable section
namespace AnchorLift
open Matrix QuantumCommon QCert BlockDiagMemory WordFixed
open scoped MatrixOrder ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {Z : Fin 2 → Sq I}
    (hz : ∀ i, IsQuantumState (Z i))
    (hZ : LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)

include hz hZ

theorem base_restore (w : Charts Z) :
    w.H * baseState w * w.Hᴴ = Z 0 := by
  have hit : binFlagProj (Z 1) * Z 0 = Z 0 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec]
    exact arcOrbitProj_fix (hZ (show Z 0 *ᵥ Pi.single i 1 ∈ LinearMap.range (Z 0).mulVecLin
      from ⟨Pi.single i 1, rfl⟩))
  have a := meet_columns w.common (binFlagProj_fix (Z 0)) hit
  have b : Z 0 * (w.H * w.Hᴴ) = Z 0 := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, (hz 0).1.isHermitian.eq]
      using congrArg Matrix.conjTranspose a
  rw [baseState, ← Matrix.mul_assoc, ← Matrix.mul_assoc, a, Matrix.mul_assoc, b]

theorem extract_source (w : Charts Z) :
    Exact Z ![w.J 1 * baseState w * (w.J 1)ᴴ, w.X 1] := by
  have c : (1 - (w.A 1)ᴴ * ((w.A 1)ᴴ)ᴴ).PosSemidef := by
    rw [conjTranspose_conjTranspose, w.iso, sub_self]
    exact PosSemidef.zero
  obtain ⟨Φ,hΦ⟩ := binChannel_fill c (w.state hz 1)
  have act (X : Sq (w.D 1)) : Φ.apply (w.A 1 * X * (w.A 1)ᴴ) = X := by
    obtain ⟨e,t⟩ := binChannel_intersection (w.iso 1) (by rw [w.iso]; simp) X
    rw [hΦ, e, t, sub_self, zero_smul, add_zero, conjTranspose_one, Matrix.one_mul,
      Matrix.mul_one]
  refine ⟨Φ, ?_⟩
  intro i
  fin_cases i
  · have e : w.A 1 * (w.J 1 * baseState w * (w.J 1)ᴴ) * (w.A 1)ᴴ = Z 0 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, w.factor, Matrix.mul_assoc,
        ← conjTranspose_mul, w.factor, base_restore hz hZ]
    exact (congrArg Φ.apply e.symm).trans (act _)
  · exact (congrArg Φ.apply (w.restore hz 1).symm).trans (act _)

end AnchorLift
#print axioms AnchorLift.base_restore
#print axioms AnchorLift.extract_source
