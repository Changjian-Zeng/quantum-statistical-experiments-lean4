import PhaseData

noncomputable section

namespace SphereMoments

open Matrix CongruentForms RayForms

theorem average_kernel {D : Type} [Fintype D] [DecidableEq D]
    (m n : ℕ) (f : FieldSpace D) (x z : D → ℂ) :
    ((axisCoord x z ^ n : ℝ) : ℂ) * ((star z ⬝ᵥ x) ^ m * f z) =
      ∑ i : ↥(typeSet D (n + m)), ∑ j : ↥(typeSet D n),
        (star (pureCoord (n + m) z i) * pureCoord n z j * f z) *
        (pureCoord (n + m) x i * star (pureCoord n x j)) := by
  have a : (axisCoord x z : ℂ) = (star x ⬝ᵥ z) * (star z ⬝ᵥ x) := by
    rw [axisCoord, star_dotProduct z x, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_pow, a, mul_pow]
  calc
    _ = (star z ⬝ᵥ x) ^ (n + m) * (star x ⬝ᵥ z) ^ n * f z := by
      rw [pow_add]
      ring
    _ = _ := by
      rw [← pure_inner, ← pure_inner, dotProduct, dotProduct]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.star_apply]
      ring

end SphereMoments

#print axioms SphereMoments.average_kernel
