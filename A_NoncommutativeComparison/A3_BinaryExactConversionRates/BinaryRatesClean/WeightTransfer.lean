import FormMass
import StaticValue

noncomputable section

namespace SphereMoments

open Matrix CircleLimits MeasureTheory

variable {D : Type} [Fintype D] [Nonempty D] {B A : (D → ℂ) → ℝ} {r : ℝ}

theorem mass_transfer (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (a : Continuous A) (h : ∀ z, star z ⬝ᵥ z = 1 → 0 < A z) (m : ℕ)
    (e : ∀ z, star z ⬝ᵥ z = 1 → (B z ^ m)⁻¹ ≤ r * (A z ^ m)⁻¹) (f : C(D → ℂ, ℂ)) :
    mass B m f ≤ r * mass A m f := by
  unfold mass
  rw [← integral_const_mul]
  apply integral_mono_ae (mass_int b p m f) ((mass_int a h m f).const_mul r)
  filter_upwards [directions_unit D] with z v
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_left_comm r]
  exact mul_le_mul_of_nonneg_left (e z v) (sq_nonneg _)

theorem bend_transfer (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (a : Continuous A) (h : ∀ z, star z ⬝ᵥ z = 1 → 0 < A z) (m : ℕ)
    (e : ∀ z, star z ⬝ᵥ z = 1 → (B z ^ m)⁻¹ ≤ r * (A z ^ m)⁻¹)
    {x : D → ℂ} (u : star x ⬝ᵥ x = 1) (j : (Fin m → D) → ℂ) :
    (∫ z, bendValue B x m j z ∂directions D) ≤
      r * ∫ z, bendValue A x m j z ∂directions D := by
  rw [← integral_const_mul]
  apply integral_mono_ae (bend_int b p x m j) ((bend_int a h x m j).const_mul r)
  filter_upwards [directions_unit D] with z v
  obtain ⟨lo, hi⟩ := axis_mem u v
  have pos : 0 ≤ bend (Fintype.card D) (axisCoord x z) 0 :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Real.exp_pos _).le) (sub_nonneg.mpr hi)) lo) (sq_nonneg _)
  rw [bendValue, bendValue, mul_left_comm r, div_eq_mul_inv, div_eq_mul_inv, mul_left_comm r]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (e z v) (sq_nonneg _)) pos

end SphereMoments

#print axioms SphereMoments.mass_transfer
#print axioms SphereMoments.bend_transfer
