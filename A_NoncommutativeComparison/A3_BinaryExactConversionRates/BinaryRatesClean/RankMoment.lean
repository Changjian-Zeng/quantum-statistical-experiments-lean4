import VectorTest

noncomputable section
namespace CircleLimits
open Matrix QCert QuantumCommon BlockDiagMemory

theorem rank_moment {D : Type} [Fintype D] [DecidableEq D]
    (x : D → ℂ) (m : ℕ) (j : (Fin m → D) → ℂ) :
    component (vecMulVec x (star x)) m j = amplitude x m j := by
  let y := wordVector x m
  have e : tensorPowerMat (vecMulVec x (star x)) m = vecMulVec y (star y) := by
    ext u v : 1
    simp only [tensorPowerMat_apply, vecMulVec_apply, Pi.star_apply, y, wordVector,
      Finset.prod_mul_distrib, RCLike.star_def, map_prod]
  have f : vecMulVec y (star y) *ᵥ j = star (star j ⬝ᵥ y) • y := by
    funext u
    simp only [mulVec, dotProduct, vecMulVec_apply, Pi.star_apply, star_sum, star_mul,
      star_star, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm _ (y u), Finset.mul_sum]
    simp only [mul_assoc]
  rw [component, e, f, dotProduct_smul, smul_eq_mul, mul_comm, Complex.star_def,
    Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rfl

theorem scale_component {D : Type} [Fintype D] [DecidableEq D]
    (A : Sq D) (a : ℝ) (m : ℕ) (j : (Fin m → D) → ℂ) :
    component (a • A) m j = a^m * component A m j := by
  have e : tensorPowerMat (a • A) m = a^m • tensorPowerMat A m := by
    ext u v : 1
    simp only [tensorPowerMat_apply, Matrix.smul_apply, Complex.real_smul,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Complex.ofReal_pow]
  rw [component, e, smul_mulVec, dotProduct_smul, ← Complex.coe_smul, smul_eq_mul,
    Complex.re_ofReal_mul, component]

end CircleLimits

#print axioms CircleLimits.rank_moment
#print axioms CircleLimits.scale_component
