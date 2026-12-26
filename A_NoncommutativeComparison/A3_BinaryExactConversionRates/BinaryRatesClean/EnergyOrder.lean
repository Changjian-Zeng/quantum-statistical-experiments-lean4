import EnergyPair

noncomputable section
namespace SphereMoments
open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {D : Type} [Fintype D] {B : (D → ℂ) → ℝ}

theorem energy_order [Nonempty D] (b : Continuous B)
    (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z) (m : ℕ) (v w r : C(D → ℂ, D → ℂ))
    (h : ∀ z, star z ⬝ᵥ z = 1 → (Fintype.card D : ℝ) * (star (v z) ⬝ᵥ v z).re ≤
      (star (v z) ⬝ᵥ w z).re - (star (v z) ⬝ᵥ r z).re) :
    (Fintype.card D : ℝ) * energy B m v ≤ dualEnergy B m v w - dualEnergy B m v r := by
  have i := (energy_int b p m v.continuous).const_mul (Fintype.card D : ℝ)
  have j := energy_pair_int b p m v.continuous w.continuous
  have k := energy_pair_int b p m v.continuous r.continuous
  unfold dualEnergy energy
  rw [← integral_const_mul, ← integral_sub j k]
  refine integral_mono_ae i (j.sub' k) ?_
  filter_upwards [directions_unit D] with z hz
  rw [← mul_div_assoc, ← sub_div]
  exact div_le_div_of_nonneg_right (h z hz) (pow_nonneg (p z hz).le m)

theorem dualEnergy_zero (B : (D → ℂ) → ℝ) (m : ℕ) (v : C(D → ℂ, D → ℂ)) :
    dualEnergy B m v (fun _ => 0) = 0 := by
  simp [dualEnergy]

theorem mass_pair_zero (_b : Continuous B) (_p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (m : ℕ) (f : C(D → ℂ, ℂ)) (v : C(D → ℂ, D → ℂ)) (k : C(D → ℂ, ℂ))
    (o : pairing B m f k = dualEnergy B m v (fun _ => 0)) :
    pairing B m f k = 0 :=
  o.trans (dualEnergy_zero B m v)

end SphereMoments

#print axioms SphereMoments.energy_order
#print axioms SphereMoments.dualEnergy_zero
#print axioms SphereMoments.mass_pair_zero
