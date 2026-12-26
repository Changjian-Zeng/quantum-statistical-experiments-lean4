import AmbientLevi

noncomputable section
namespace SphereCalculus
open MvPolynomial Matrix QCert CircleLimits SphereMoments
set_option maxHeartbeats 1200000

variable {D : Type} [Fintype D]

theorem overlap_power_dz (z : D → ℂ) (n : ℕ) (j : D) :
    dz j (overlapPoly z ^ (n+1)) =
      ((n+1 : ℕ) : Poly D) * linearPoly z ^ n * conjPoly (linearPoly z) ^ (n+1) *
        C (star (z j)) := by
  have e : dz j (conjPoly (linearPoly z)) = 0 := by
    classical
    simp [linearPoly, map_sum, conjPoly_X, conjPoly_C, dz, pderiv_X]
  have a : dz j (overlapPoly z) = C (star (z j)) * conjPoly (linearPoly z) := by
    rw [overlapPoly, dz, pderiv_mul, show pderiv (Sum.inl j) (linearPoly z) = _ from
      linear_dz z j, show pderiv (Sum.inl j) (conjPoly (linearPoly z)) = 0 from e, mul_zero,
      add_zero]
  rw [dz, pderiv_pow, Nat.add_sub_cancel, show pderiv (Sum.inl j) (overlapPoly z) = _ from a,
    overlapPoly, mul_pow, pow_succ]
  ring

theorem overlap_power_rz (z : D → ℂ) (n : ℕ) :
    rz (overlapPoly z ^ (n+1)) = ((n+1 : ℕ) : Poly D) * overlapPoly z ^ (n+1) := by
  let a := ((n+1 : ℕ) : Poly D) * linearPoly z ^ n * conjPoly (linearPoly z) ^ (n+1)
  have e : rz (overlapPoly z ^ (n+1)) = a * linearPoly z := by
    rw [rz]
    conv_rhs => rw [linearPoly, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [overlap_power_dz]
    change _ * (a * _) = _
    ring
  rw [e, overlapPoly, mul_pow, pow_succ (linearPoly z)]
  unfold a
  ring

theorem overlap_power_mixed (z : D → ℂ) (n : ℕ) (i j : D) :
    db i (dz j (overlapPoly z ^ (n+1))) =
      ((n+1 : ℕ) : Poly D)^2 * overlapPoly z ^ n * (C (z i) * C (star (z j))) := by
  have a : db i (conjPoly (linearPoly z)) = C (z i) := by
    rw [db_conj, linear_dz, conjPoly_C, star_star]
  have c : db i ((n+1 : ℕ) : Poly D) = 0 := by
    rw [← map_natCast (C : ℂ →+* Poly D)]
    exact pderiv_C
  have b := linear_db z i
  unfold db at a b c
  rw [overlap_power_dz, db]
  simp only [pderiv_mul, pderiv_C, pderiv_pow, Nat.add_sub_cancel, a, b, c, mul_zero,
    zero_mul, add_zero, zero_add, overlapPoly, mul_pow]
  ring

theorem overlap_ambient (x z : D → ℂ) (n : ℕ) :
    ambient (overlapPoly z ^ (n+1)) x =
      (((n : ℝ) + 1)^2 * axisCoord x z ^ n) • vecMulVec z (star z) := by
  ext i j : 1
  simp only [ambient, Matrix.of_apply, overlap_power_mixed, map_mul, map_pow, map_natCast,
    map_add, map_one,
    ev_C, overlap_ev, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_natCast,
    Complex.ofReal_one, Nat.cast_succ]
  rw [axisCoord, axisCoord, star_dotProduct z x, norm_star]

theorem overlap_levi [DecidableEq D] {x y : D → ℂ} (_u : star x ⬝ᵥ x = 1)
    (o : star x ⬝ᵥ y = 0) (v : star y ⬝ᵥ y = 1) (z : D → ℂ) (n : ℕ) :
    quad (levi ((overlapPoly z)^(n+1)) x) y =
      ((n : ℝ) + 1) * axisCoord x z ^ n * (((n : ℝ) + 1) * axisCoord y z - axisCoord x z) := by
  have eq : axisCoord z x = axisCoord x z := by
    rw [axisCoord, axisCoord, star_dotProduct z x, norm_star]
  rw [levi_restrict o v, overlap_ambient, quad, smul_mulVec, dotProduct_smul,
    ← Complex.coe_smul, smul_eq_mul, Complex.re_ofReal_mul, outer_form, overlap_power_rz,
    map_mul, map_natCast, map_pow, overlap_ev, eq, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, Complex.ofReal_re, Nat.cast_succ, pow_succ]
  unfold axisCoord
  ring

end SphereCalculus

#print axioms SphereCalculus.overlap_power_dz
#print axioms SphereCalculus.overlap_power_rz
#print axioms SphereCalculus.overlap_power_mixed
#print axioms SphereCalculus.overlap_ambient
#print axioms SphereCalculus.overlap_levi
