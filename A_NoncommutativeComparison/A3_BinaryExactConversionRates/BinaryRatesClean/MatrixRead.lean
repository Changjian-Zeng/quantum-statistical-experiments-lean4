import SourceConclusion

noncomputable section
namespace CommonForms
open Matrix QCert RayForms NearForms CongruentForms

set_option maxHeartbeats 700000

variable {D : Type} [Fintype D] [DecidableEq D]

theorem pure_read_zero (n : ℕ) (A : Sq ↥(typeSet D n))
    (h : ∀ x y : D → ℂ, bilinearForm (pureCoord n x) (pureCoord n y) A = 0) :
    A = 0 := by
  obtain ⟨J, fj, t, x, e⟩ := sym_frame D n
  let P := fun i => RayForms.effect (pureCoord n (x i))
  have zero (i j : J) : P i * A * P j = 0 := by
    have z : star (pureCoord n (x i)) ⬝ᵥ (A *ᵥ pureCoord n (x j)) = 0 := h _ _
    unfold P RayForms.effect
    rw [vecMulVec_mul, vecMulVec_mul_vecMulVec, vecMulVec_smul, ← dotProduct_mulVec, z, zero_smul]
  have eq : (∑ i, t i • P i) * A * (∑ i, t i • P i) = A := by
    unfold P
    rw [e, Matrix.one_mul, Matrix.mul_one]
  rw [← eq]
  simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, zero,
    smul_zero, Finset.sum_const_zero]

end CommonForms

#print axioms CommonForms.pure_read_zero
