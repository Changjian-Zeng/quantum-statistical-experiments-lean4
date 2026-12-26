import KernelTests

noncomputable section
namespace SphereCalculus
open MvPolynomial SphereMoments MeasureTheory Matrix

variable {D : Type} [Fintype D] {x y : D → ℂ}

def axisTang (y : D → ℂ) (f : Poly D) : Poly D := ∑ i, C (star (y i)) * tang i f

theorem axis_tang_mul (y : D → ℂ) (f g : Poly D) :
    axisTang y (f * g) = axisTang y f * g + f * axisTang y g := by
  simp only [axisTang, tang_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem axis_tang_conj (x y : D → ℂ) :
    axisTang y (conjPoly (linearPoly x)) =
      C (star y ⬝ᵥ x) - linearPoly y * conjPoly (linearPoly x) := by
  conv_rhs => rw [linearPoly]
  simp only [axisTang, tang_conj, tangL, linear_dz, linear_rz, map_sub, map_mul,
    conjPoly_C, star_star, conjPoly_X, Sum.swap_inr, dotProduct, map_sum,
    Pi.star_apply, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem axis_tang_power (h : FramePair x y) (n : ℕ) :
    axisTang y (overlapPoly x ^ n) = -(n : Poly D) * linearPoly y * overlapPoly x ^ n := by
  have z : axisTang y (linearPoly x) = 0 := by
    simp [axisTang, tang, rb, linear_db]
  have o : star y ⬝ᵥ x = 0 := by rw [star_dotProduct y x, h.2.1, star_zero]
  have e : axisTang y (overlapPoly x) = -linearPoly y * overlapPoly x := by
    rw [overlapPoly, axis_tang_mul, z, axis_tang_conj, o, map_zero]
    ring
  induction n with
  | zero => simp [axisTang, tang, db, rb]
  | succ n ih =>
    rw [pow_succ, axis_tang_mul, e, ih, Nat.cast_succ]
    ring

theorem axis_parts [Nonempty D] (y : D → ℂ) (f : Poly D) :
    sphereMean (axisTang y f) =
      ((Fintype.card D - 1 : ℕ) : ℂ) * sphereMean (linearPoly y * f) := by
  have s (g : D → Poly D) : sphereMean (∑ i, g i) = ∑ i, sphereMean (g i) := by
    simp only [sphereMean, map_sum]
    exact integral_finsetSum _ fun i _ => mean_int (g i)
  have a (c : ℂ) (g : Poly D) : sphereMean (C c * g) = c * sphereMean g := by
    simp only [sphereMean, map_mul, ev_C, integral_const_mul]
  rw [axisTang, s, linearPoly, Finset.sum_mul, s, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [a, sphere_parts, mul_assoc, a, mul_left_comm]

theorem axis_mean [Nonempty D] (h : FramePair x y) (n : ℕ) :
    ((n : ℂ) + Fintype.card D) * sphereMean (overlapPoly x ^ n * overlapPoly y) =
      sphereMean (overlapPoly x ^ n) := by
  let G := overlapPoly x ^ n
  let f := G * conjPoly (linearPoly y)
  have l : linearPoly y * f = G * overlapPoly y := by
    unfold f overlapPoly
    ring
  have e : axisTang y f = G - ((n+1 : ℕ) : Poly D) * (G * overlapPoly y) := by
    unfold f G
    rw [axis_tang_mul, axis_tang_power h, axis_tang_conj, h.2.2, map_one, Nat.cast_succ]
    unfold overlapPoly
    ring
  have a := axis_parts y f
  rw [e, l, mean_sub, mean_mul_nat, Nat.cast_succ,
    Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr Fintype.card_pos.ne'), Nat.cast_one] at a
  change ((n : ℂ) + Fintype.card D) * sphereMean (G * overlapPoly y) = sphereMean G
  linear_combination -a

theorem orthogonal_moment [Nonempty D] (h : FramePair x y) (n : ℕ) :
    ((n : ℝ) + Fintype.card D) *
      (∫ z, axisCoord x z ^ n * axisCoord y z ∂directions D) =
      ∫ z, axisCoord x z ^ n ∂directions D := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_natCast,
    ← integral_complex_ofReal, ← integral_complex_ofReal]
  simpa only [sphereMean, map_mul, map_pow, overlap_ev,
    Complex.ofReal_pow, Complex.ofReal_mul] using axis_mean h n

end SphereCalculus

#print axioms SphereCalculus.axisTang
#print axioms SphereCalculus.axis_tang_mul
#print axioms SphereCalculus.axis_tang_conj
#print axioms SphereCalculus.axis_tang_power
#print axioms SphereCalculus.axis_parts
#print axioms SphereCalculus.axis_mean
#print axioms SphereCalculus.orthogonal_moment
