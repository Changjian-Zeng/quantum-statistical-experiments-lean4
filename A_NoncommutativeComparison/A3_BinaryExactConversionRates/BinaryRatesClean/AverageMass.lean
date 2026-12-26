import PhaseData

noncomputable section
namespace SphereMoments
open Matrix CongruentForms CircleLimits RayForms MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {D : Type} [Fintype D] [Nonempty D]

theorem average_int (x : D → ℂ) (n : ℕ) :
    Integrable (fun z => axisCoord x z ^ n) (directions D) := by
  have c : Continuous (fun z => axisCoord x z ^ n) := by
    unfold axisCoord dotProduct
    fun_prop
  exact shell_int fun _ _ => c.continuousAt

theorem average_mass [DecidableEq D] {x : D → ℂ} (u : star x ⬝ᵥ x = 1)
    {n : ℕ} (hn : 0 < n) :
    sizeAt D n * (∫ z, axisCoord x z ^ n ∂directions D) = 1 := by
  have eq := (frame_integral ((angular_measure D).integrable n hn)
    ((angular_measure D).frame n hn) (j := symColumn D n *ᵥ pureCoord n x)
    ⟨pureCoord n x, rfl⟩).2
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, sym_iso, one_mulVec,
    pure_unit_coord u, Complex.one_re] at eq
  simpa only [constant_amplitude, axisCoord, pow_mul] using eq.symm

end SphereMoments

#print axioms SphereMoments.average_int
#print axioms SphereMoments.average_mass
