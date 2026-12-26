import SphereData

noncomputable section
namespace CircleLimits
open Matrix QCert

variable {D : Type}

theorem quad_scale [Fintype D] (A : Sq D) (v : D → ℂ) (t : ℝ) :
    quad A (t • v) = t ^ 2 * quad A v := by
  rw [quad, star_smul, star_trivial, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_smul, ← Complex.coe_smul, smul_eq_mul, Complex.re_ofReal_mul, sq, quad]

theorem amplitude_scale [Fintype D] (v : D → ℂ) (t : ℝ) (m : ℕ)
    (j : (Fin m → D) → ℂ) :
    amplitude (t • v) m j = (t ^ 2) ^ m * amplitude v m j := by
  have e : wordVector (t • v) m = t ^ m • wordVector v m := by
    funext x
    simp only [wordVector, Pi.smul_apply, Complex.real_smul, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Complex.ofReal_pow]
  rw [amplitude, e, dotProduct_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    ← pow_mul, Nat.mul_comm, pow_mul, amplitude]

theorem direction_scale [Fintype D] [DecidableEq D] (A : Sq D)
    {v : D → ℂ} (q : quad A v = 1) {t : ℝ} (p : 0 < t) (m : ℕ)
    (j : (Fin m → D) → ℂ) :
    amplitude (t • v) m j / quad A (t • v) ^ m = amplitude v m j := by
  rw [amplitude_scale, quad_scale, q, mul_one, mul_div_cancel_left₀ _ (by positivity)]

end CircleLimits

#print axioms CircleLimits.quad_scale
#print axioms CircleLimits.amplitude_scale
#print axioms CircleLimits.direction_scale
