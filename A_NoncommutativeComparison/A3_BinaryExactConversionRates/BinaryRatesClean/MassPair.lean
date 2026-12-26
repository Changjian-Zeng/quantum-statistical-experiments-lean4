import FormMass

noncomputable section

namespace SphereMoments

open Matrix MeasureTheory

variable {D : Type} [Fintype D] {B : (D → ℂ) → ℝ}

def pairing (B : (D → ℂ) → ℝ) (m : ℕ) (f g : C(D → ℂ, ℂ)) : ℝ :=
  ∫ z, (star (f z) * g z).re / B z ^ m ∂directions D

theorem pairing_comm (B : (D → ℂ) → ℝ) (m : ℕ) (f g : C(D → ℂ, ℂ)) :
    pairing B m f g = pairing B m g f := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring

variable [Nonempty D]

theorem pairing_int (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (m : ℕ) (f g : C(D → ℂ, ℂ)) :
    Integrable (fun z => (star (f z) * g z).re / B z ^ m) (directions D) := by
  refine shell_int fun z u => ?_
  exact (Complex.continuous_re.comp (f.continuous.star.mul g.continuous)).continuousAt.div
    (b.pow m).continuousAt
    (pow_ne_zero m (p z u).ne')

theorem pairing_sub (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (m : ℕ) (f g h : C(D → ℂ, ℂ)) :
    pairing B m f (g - h) = pairing B m f g - pairing B m f h := by
  unfold pairing
  rw [← integral_sub (pairing_int b p m f g) (pairing_int b p m f h)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    simp only [ContinuousMap.sub_apply, mul_sub, Complex.sub_re, sub_div]

theorem mass_expand (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (m : ℕ) (f g : C(D → ℂ, ℂ)) :
    mass B m (f - g) = mass B m f - 2 * pairing B m f g + mass B m g := by
  have i := mass_int b p m f
  have j := (pairing_int b p m f g).const_mul (2 : ℝ)
  have k : Integrable (fun z => ‖f z‖ ^ 2 / B z ^ m -
      2 * ((star (f z) * g z).re / B z ^ m)) (directions D) := i.sub j
  unfold mass pairing
  rw [← integral_const_mul, ← integral_sub i j, ← integral_add k (mass_int b p m g)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    simp only [ContinuousMap.sub_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring

theorem mass_distance (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    {m : ℕ} {f g k : C(D → ℂ, ℂ)} {R : ℝ} (o : pairing B m g k = 0)
    (a : 2 * pairing B m g f ≤ mass B m g + R) :
    mass B m (f - k) ≤ R + mass B m (f - (g + k)) := by
  rw [show f - (g + k) = f - k - g by abel, mass_expand b p m (f - k) g,
    pairing_comm B m (f - k), pairing_sub b p, o]
  linarith

end SphereMoments

#print axioms SphereMoments.pairing
#print axioms SphereMoments.pairing_comm
#print axioms SphereMoments.pairing_int
#print axioms SphereMoments.pairing_sub
#print axioms SphereMoments.mass_expand
#print axioms SphereMoments.mass_distance
