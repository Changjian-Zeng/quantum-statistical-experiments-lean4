import SphereWordSymbol

noncomputable section

namespace SphereCalculus

open Matrix MvPolynomial SphereMoments

variable {D : Type} [Fintype D]

def linearPoly (x : D → ℂ) : Poly D := ∑ i, C (star (x i)) * X (Sum.inl i)

def overlapPoly (x : D → ℂ) : Poly D := linearPoly x * conjPoly (linearPoly x)

def driftPoly (x : D → ℂ) (m : ℕ) (j : (Fin m → D) → ℂ) : Poly D :=
  (Fintype.card D : Poly D) * (1 - overlapPoly x) * wordPoly m j

theorem linear_ev (x z : D → ℂ) : ev z (linearPoly x) = star x ⬝ᵥ z := by
  simp only [linearPoly, map_sum, map_mul, ev_C, ev_X, dotProduct, Pi.star_apply]

theorem overlap_ev (x z : D → ℂ) : ev z (overlapPoly x) = (axisCoord x z : ℂ) := by
  rw [overlapPoly, map_mul, ev_conj, linear_ev, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, axisCoord]

theorem linear_dz (x : D → ℂ) (i : D) : dz i (linearPoly x) = C (star (x i)) := by
  classical
  simp [linearPoly, dz, pderiv_X, Pi.single_apply]

theorem linear_db (x : D → ℂ) (i : D) : db i (linearPoly x) = 0 := by
  classical
  simp [linearPoly, db, pderiv_X]

theorem linear_rz (x : D → ℂ) : rz (linearPoly x) = linearPoly x := by
  simp only [rz, linear_dz]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem overlap_tang (x : D → ℂ) (i : D) :
    tang i (overlapPoly x) = linearPoly x *
      (C (x i) - X (Sum.inl i) * conjPoly (linearPoly x)) := by
  have e : tang i (linearPoly x) = 0 := by simp [tang, rb, linear_db]
  rw [overlapPoly, tang_mul, e, zero_mul, zero_add, tang_conj, tangL, linear_dz,
    linear_rz, map_sub, map_mul, conjPoly_C, star_star, conjPoly_X, Sum.swap_inr]

theorem drift_field (x : D → ℂ) (m : ℕ) (j : (Fin m → D) → ℂ) :
    field (driftPoly x m j) = driftEval x m j := by
  ext z : 1
  change ev z (driftPoly x m j) = drift (Fintype.card D) (axisCoord x z) 0 • wordEval m j z
  rw [driftPoly, map_mul, map_mul, map_natCast, map_sub, map_one, overlap_ev, word_ev,
    drift, show height (axisCoord x z) 0 = 1 by simp [height], Real.exp_zero, mul_one,
    div_one, ← Complex.coe_smul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_sub, Complex.ofReal_one]

theorem drift_grad (x : D → ℂ) (m : ℕ) (j : (Fin m → D) → ℂ) :
    ⇑(column (grad (driftPoly x m j))) = slopeVector x m j := by
  funext z i
  have a : tang i (1 : Poly D) = 0 := by simp [tang, db, rb]
  have e : (star x ⬝ᵥ z) * star (star x ⬝ᵥ z) = (axisCoord x z : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, axisCoord]
  change ev z (tang i (driftPoly x m j)) = _
  rw [driftPoly, tang_mul, word_tang, mul_zero, add_zero, tang_mul, tang_natCast,
    zero_mul, zero_add, tang_sub, a, zero_sub, overlap_tang]
  simp only [map_mul, map_natCast, map_neg, map_sub, linear_ev, ev_C, ev_X, ev_conj,
    word_ev, slopeVector, driftVector, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← e]
  ring

end SphereCalculus

#print axioms SphereCalculus.linearPoly
#print axioms SphereCalculus.overlapPoly
#print axioms SphereCalculus.driftPoly
#print axioms SphereCalculus.linear_ev
#print axioms SphereCalculus.overlap_ev
#print axioms SphereCalculus.linear_dz
#print axioms SphereCalculus.linear_db
#print axioms SphereCalculus.linear_rz
#print axioms SphereCalculus.overlap_tang
#print axioms SphereCalculus.drift_field
#print axioms SphereCalculus.drift_grad
