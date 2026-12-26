import EnergyPair

noncomputable section
namespace SphereMoments
open Matrix QCert

variable {D : Type} [Fintype D]

def mixedSquare (M : Sq D) : ℝ :=
  ∑ i, ∑ j, (M i j * star (M j i)).re

theorem mixed_decomposition {z v : D → ℂ} {M : Sq D}
    (u : star z ⬝ᵥ z = 1)
    (a : ∀ i j, M i j - M j i = z i * v j - z j * v i)
    (b : ∀ i, star z ⬝ᵥ M i = -v i) :
    mixedSquare M = (∑ i, ∑ j, ‖M i j + v i * z j‖^2) + ‖star z ⬝ᵥ v‖^2 := by
  let W := fun i j => v i * z j
  let P := fun i j => M i j + W i j
  have sym (i j) : P i j = P j i := by
    unfold P W
    linear_combination a i j
  have row (i) : ∑ j, P i j * star (z j) = 0 := by
    have d : star z ⬝ᵥ P i = 0 := by
      change star z ⬝ᵥ (M i + v i • z) = 0
      rw [dotProduct_add, b i, dotProduct_smul, u, smul_eq_mul, mul_one, neg_add_cancel]
    simpa only [dotProduct, Pi.star_apply, mul_comm] using d
  have cross : (∑ i, ∑ j, P i j * star (W j i)) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    simp only [W, star_mul, ← mul_assoc, ← Finset.sum_mul]
    conv_lhs => enter [1, 2, i]; rw [sym i j]
    rw [row, zero_mul]
  have rev : (∑ i, ∑ j, W i j * star (P j i)) = 0 := by
    rw [Finset.sum_comm]
    simpa only [star_sum, star_mul, star_star, star_zero] using congrArg star cross
  have tail : (∑ i, ∑ j, W i j * star (W j i)) =
      (star z ⬝ᵥ v) * star (star z ⬝ᵥ v) := by
    rw [Finset.sum_comm]
    simp only [W, dotProduct, Pi.star_apply, star_sum, star_mul, star_star,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have total : (∑ i, ∑ j, M i j * star (M j i)) =
      (∑ i, ∑ j, P i j * star (P j i)) + (star z ⬝ᵥ v) * star (star z ⬝ᵥ v) := by
    have e (i j) : M i j = P i j - W i j := (add_sub_cancel_right _ _).symm
    simp only [e, star_sub, sub_mul, mul_sub, Finset.sum_sub_distrib]
    rw [cross, rev, tail, sub_zero, zero_sub, sub_neg_eq_add]
  unfold mixedSquare
  simp only [← Complex.re_sum]
  rw [total, Complex.add_re, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]
  congr 1
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [sym j i, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem mixed_nonneg {z v : D → ℂ} {M : Sq D} (u : star z ⬝ᵥ z = 1)
    (a : ∀ i j, M i j - M j i = z i * v j - z j * v i)
    (b : ∀ i, star z ⬝ᵥ M i = -v i) : 0 ≤ mixedSquare M := by
  rw [mixed_decomposition u a b]
  exact add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (sq_nonneg _)

end SphereMoments

#print axioms SphereMoments.mixedSquare
#print axioms SphereMoments.mixed_decomposition
#print axioms SphereMoments.mixed_nonneg
