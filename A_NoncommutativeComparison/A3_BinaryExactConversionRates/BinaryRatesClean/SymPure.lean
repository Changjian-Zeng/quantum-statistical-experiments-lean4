import RayBase
noncomputable section
namespace RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

theorem pure_expand (x : D → ℂ) (n : ℕ) :
    symColumn D n *ᵥ pureCoord n x = fun w => ∏ j, x (w j) := by
  funext w
  let t : ↥(typeSet D n) := ⟨wordType w,Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩⟩
  rw [Matrix.mulVec,dotProduct,Finset.sum_eq_single t]
  · have pos : 0 < (multiplicity n t.val : ℝ) := Nat.cast_pos.mpr (multiplicity_pos t.property)
    have nz : ((Real.sqrt (multiplicity n t.val) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr pos).ne'
    rw [symColumn,Matrix.of_apply,ite_eq_left (show wordType w = t.val from rfl),
      pureCoord,inv_mul_cancel_left₀ nz,word_prod]
  · intro u _ ne
    have no : wordType w ≠ u.val := fun e => ne (Subtype.ext e.symm)
    simp [symColumn,no]
  · simp

end RayForms
#print axioms RayForms.pure_expand
