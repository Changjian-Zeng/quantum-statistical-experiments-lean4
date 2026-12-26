import EnergyPair
import StaticClosure

noncomputable section
namespace SphereMoments
open Matrix QCert QuantumCommon MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {D : Type} [Fintype D] [Nonempty D] {B A : (D → ℂ) → ℝ} {r : ℝ}

theorem energy_transfer (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (a : Continuous A) (h : ∀ z, star z ⬝ᵥ z = 1 → 0 < A z) (m : ℕ)
    (e : ∀ z, star z ⬝ᵥ z = 1 → (B z ^ m)⁻¹ ≤ r * (A z ^ m)⁻¹)
    (v : C(D → ℂ, D → ℂ)) :
    energy B m v ≤ r * energy A m v := by
  unfold energy
  rw [← integral_const_mul]
  apply integral_mono_ae (energy_int b p m v.continuous)
    ((energy_int a h m v.continuous).const_mul r)
  filter_upwards [directions_unit D] with z u
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_left_comm r]
  exact mul_le_mul_of_nonneg_left (e z u) (by rw [jdGram_size_sq]; exact sq_nonneg _)

theorem energy_compare {m : ℕ} (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (a : Continuous A) (h : ∀ z, star z ⬝ᵥ z = 1 → 0 < A z)
    (r0 : 0 ≤ r) (e : WeightClose B A m r)
    {f g k : C(D → ℂ, ℂ)} {v : C(D → ℂ, D → ℂ)} {C : ℝ}
    (c : 0 ≤ C) (t : mass B m f ≤ C * energy B m v)
    (l : (Fintype.card D : ℝ) * energy A m v ≤ mass A m g) (o : pairing A m g k = 0) :
    mass B m f ≤ C * r * r * mass B m (g + k) := by
  have neg : pairing A m g (-k) = 0 := by
    rw [← zero_sub k, pairing_sub a h, o]
    simp [pairing]
  have inc : mass A m g ≤ mass A m (g + k) := by
    have d := mass_expand a h m g (-k)
    rw [sub_neg_eq_add, neg, mul_zero, sub_zero] at d
    exact (le_add_of_nonneg_right (mass_nn h m (-k))).trans_eq d.symm
  have dim : (1 : ℝ) ≤ Fintype.card D := by exact_mod_cast Fintype.card_pos (α := D)
  have up := (le_mul_of_one_le_left (energy_nn h m v) dim).trans (l.trans inc)
  have z := energy_transfer b p a h m (fun z u => (e z u).1) v
  have d := mass_transfer a h b p m (fun z u => (e z u).2) (g + k)
  rw [mul_assoc, mul_assoc]
  exact t.trans (mul_le_mul_of_nonneg_left
    (z.trans (mul_le_mul_of_nonneg_left (up.trans d) r0)) c)

end SphereMoments

#print axioms SphereMoments.energy_transfer
#print axioms SphereMoments.energy_compare
