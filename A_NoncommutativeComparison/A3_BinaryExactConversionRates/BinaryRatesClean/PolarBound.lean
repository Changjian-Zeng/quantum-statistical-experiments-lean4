import VectorConclusion

noncomputable section
namespace TargetForms
open Matrix QCert
set_option maxHeartbeats 1200000

variable {D : Type} [Fintype D] {T : Sq D}

theorem polar_pair (h : ∀ x : D → ℂ, ‖star x ⬝ᵥ (T *ᵥ x)‖ ≤ (star x ⬝ᵥ x).re)
    (x y : D → ℂ) :
    (star x ⬝ᵥ (T *ᵥ y)).re + (star y ⬝ᵥ (T *ᵥ x)).re ≤
      (star x ⬝ᵥ x).re + (star y ⬝ᵥ y).re ∧
    -(star x ⬝ᵥ (T *ᵥ y)).im - (star y ⬝ᵥ (T *ᵥ x)).im ≤
      (star x ⬝ᵥ x).re + (star y ⬝ᵥ y).re := by
  have a := (Complex.re_le_norm _).trans (h (x+y))
  have b := ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans (h (x-y))
  have c := ((neg_le_abs _).trans (Complex.abs_im_le_norm _)).trans (h (x+y))
  have d := (Complex.im_le_norm _).trans (h (x-y))
  simp only [star_add, star_sub, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct,
    dotProduct_add, dotProduct_sub, Complex.add_re, Complex.sub_re, Complex.add_im,
    Complex.sub_im] at a b c d
  exact ⟨by linarith only [a, b], by linarith only [c, d]⟩

theorem polar_cross (h : ∀ x : D → ℂ, ‖star x ⬝ᵥ (T *ᵥ x)‖ ≤ (star x ⬝ᵥ x).re)
    (x y : D → ℂ) :
    (star y ⬝ᵥ (T *ᵥ x)).re ≤ (star x ⬝ᵥ x).re + (star y ⬝ᵥ y).re := by
  have e : star (Complex.I • y) = (-Complex.I) • star y := by
    funext i
    simp
  have a := (polar_pair h x y).1
  have b := (polar_pair h x (Complex.I • y)).2
  simp only [e, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im] at b
  linarith only [a, b]

theorem polar_norm (h : ∀ x : D → ℂ, ‖star x ⬝ᵥ (T *ᵥ x)‖ ≤ (star x ⬝ᵥ x).re)
    (x : D → ℂ) :
    (star (T *ᵥ x) ⬝ᵥ (T *ᵥ x)).re ≤ 4 * (star x ⬝ᵥ x).re := by
  have a := polar_cross h (x+x) (T *ᵥ x)
  simp only [mulVec_add, star_add, add_dotProduct, dotProduct_add, Complex.add_re] at a
  linarith only [a]

end TargetForms
#print axioms TargetForms.polar_pair
#print axioms TargetForms.polar_cross
#print axioms TargetForms.polar_norm
