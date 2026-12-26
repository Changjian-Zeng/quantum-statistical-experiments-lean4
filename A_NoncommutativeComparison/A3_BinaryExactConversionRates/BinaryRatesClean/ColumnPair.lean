import FieldOps

noncomputable section

namespace SphereCalculus

open SphereMoments MeasureTheory Matrix

variable {D : Type} [Fintype D] [Nonempty D] {P : Poly D}

theorem field_int (P : Poly D) (m : ℕ) (t : ℝ) (f g : Poly D) :
    Integrable (fun z => (star (ev z f) * ev z g).re / weightPower (realWeight P) t z ^ m)
      (directions D) := by
  have c : Continuous (weightPower (realWeight P) t) :=
    (real_continuous P).rpow_const (fun z => Or.inl (real_pos P z).ne')
  exact pairing_int c (fun z _ => Real.rpow_pos_of_pos (real_pos P z) t) m (field f) (field g)

theorem column_pair (h : RealSymbol P) (m : ℕ) (t : ℝ) (v w : D → Poly D) :
    dualEnergy (weightPower (realWeight P) t) m (column v) (column w) =
      ∑ i, (weightedMean (exponent P m t) (conjPoly (v i) * w i)).re := by
  simp only [dualEnergy, dotProduct, column, ContinuousMap.coe_mk, Pi.star_apply,
    Complex.re_sum, Finset.sum_div]
  rw [integral_finsetSum _ (fun i _ => field_int P m t (v i) (w i))]
  exact Finset.sum_congr rfl fun i _ => field_pair h m t (v i) (w i)

omit [Nonempty D] in
theorem row_integrand (P : Poly D) (m : ℕ) (t : ℝ) (f : Poly D) (z : D → ℂ) :
    mixedSquare (rows f z) / weightPower (realWeight P) t z ^ m =
      ∑ i, ∑ j, (star (ev z (tang j (tang i f))) * ev z (tang i (tang j f))).re /
        weightPower (realWeight P) t z ^ m := by
  simp only [mixedSquare, rows, of_apply, Finset.sum_div, mul_comm (ev z _)]

theorem row_part_int (P : Poly D) (m : ℕ) (t : ℝ) (f : Poly D) (i : D) :
    Integrable (fun z => ∑ j, (star (ev z (tang j (tang i f))) * ev z (tang i (tang j f))).re /
      weightPower (realWeight P) t z ^ m) (directions D) :=
  integrable_finsetSum _ fun j _ => field_int P m t (tang j (tang i f)) (tang i (tang j f))

theorem row_int (_h : RealSymbol P) (m : ℕ) (t : ℝ) (f : Poly D) :
    Integrable (fun z => mixedSquare (rows f z) / weightPower (realWeight P) t z ^ m)
      (directions D) := by
  simp_rw [row_integrand]
  exact integrable_finsetSum _ fun i _ => row_part_int P m t f i

theorem row_pair (h : RealSymbol P) (m : ℕ) (t : ℝ) (f : Poly D) :
    (∫ z, mixedSquare (rows f z) / weightPower (realWeight P) t z ^ m ∂directions D) =
      ∑ i, ∑ j, (weightedMean (exponent P m t)
        (conjPoly (tang j (tang i f)) * tang i (tang j f))).re := by
  simp_rw [row_integrand]
  rw [integral_finsetSum _ (fun i _ => row_part_int P m t f i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => field_int P m t (tang j (tang i f)) (tang i (tang j f)))]
  exact Finset.sum_congr rfl fun j _ => field_pair h m t (tang j (tang i f)) (tang i (tang j f))

end SphereCalculus

#print axioms SphereCalculus.field_int
#print axioms SphereCalculus.column_pair
#print axioms SphereCalculus.row_integrand
#print axioms SphereCalculus.row_part_int
#print axioms SphereCalculus.row_int
#print axioms SphereCalculus.row_pair
