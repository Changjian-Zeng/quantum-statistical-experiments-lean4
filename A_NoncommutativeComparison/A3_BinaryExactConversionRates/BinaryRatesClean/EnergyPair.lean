import MassPair
import StaticValue

noncomputable section
namespace SphereMoments
open Matrix MeasureTheory QCert QuantumCommon
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {D : Type} [Fintype D] {B : (D → ℂ) → ℝ}

def energy (B : (D → ℂ) → ℝ) (m : ℕ) (v : C(D → ℂ, D → ℂ)) : ℝ :=
  ∫ z, (star (v z) ⬝ᵥ v z).re / B z ^ m ∂directions D

def dualEnergy (B : (D → ℂ) → ℝ) (m : ℕ) (v : C(D → ℂ, D → ℂ))
    (w : (D → ℂ) → D → ℂ) : ℝ :=
  ∫ z, (star (v z) ⬝ᵥ w z).re / B z ^ m ∂directions D

theorem energy_nn (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (m : ℕ) (v : C(D → ℂ, D → ℂ)) : 0 ≤ energy B m v := by
  apply integral_nonneg_of_ae
  filter_upwards [directions_unit D] with z hz
  exact div_nonneg (by rw [jdGram_size_sq]; exact sq_nonneg _) (pow_nonneg (p z hz).le m)

theorem energy_point (v w : D → ℂ) {r : ℝ} (h : 0 < r) :
    2 * (star v ⬝ᵥ w).re ≤ r * (star v ⬝ᵥ v).re + r⁻¹ * (star w ⬝ᵥ w).re := by
  have c := (Complex.re_le_norm _).trans (jdGram_cauchy v w)
  refine (mul_le_mul_of_nonneg_left c (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  apply (mul_le_mul_iff_of_pos_left h).mp
  rw [mul_add, ← mul_assoc r r⁻¹, mul_inv_cancel₀ h.ne', one_mul,
    jdGram_size_sq, jdGram_size_sq]
  linarith only [sq_nonneg (r * jdGramSize v - jdGramSize w)]

variable [Nonempty D]

theorem energy_pair_int (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (m : ℕ) {v w : (D → ℂ) → D → ℂ} (a : Continuous v) (c : Continuous w) :
    Integrable (fun z => (star (v z) ⬝ᵥ w z).re / B z ^ m) (directions D) := by
  refine shell_int fun z hz => ?_
  exact (Complex.continuous_re.comp (a.star.dotProduct c)).continuousAt.div
    (b.pow m).continuousAt (pow_ne_zero m (p z hz).ne')

theorem energy_int (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (m : ℕ) {w : (D → ℂ) → D → ℂ} (c : Continuous w) :
    Integrable (fun z => (star (w z) ⬝ᵥ w z).re / B z ^ m) (directions D) :=
  energy_pair_int b p m c c

theorem energy_young (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (m : ℕ) (v : C(D → ℂ, D → ℂ)) {w : (D → ℂ) → D → ℂ} (c : Continuous w) :
    2 * dualEnergy B m v w ≤ (Fintype.card D : ℝ) * energy B m v +
      (Fintype.card D : ℝ)⁻¹ * ∫ z, (star (w z) ⬝ᵥ w z).re / B z ^ m ∂directions D := by
  let r := (Fintype.card D : ℝ)
  have hr : 0 < r := Nat.cast_pos.mpr Fintype.card_pos
  have i := (energy_pair_int b p m v.continuous c).const_mul (2 : ℝ)
  have j := (energy_int b p m v.continuous).const_mul r
  have k := (energy_int b p m c).const_mul r⁻¹
  unfold dualEnergy energy
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add j k]
  refine integral_mono_ae i (j.add k) ?_
  filter_upwards [directions_unit D] with z hz
  change 2 * ((star (v z) ⬝ᵥ w z).re / B z ^ m) ≤
    r * ((star (v z) ⬝ᵥ v z).re / B z ^ m) + r⁻¹ * ((star (w z) ⬝ᵥ w z).re / B z ^ m)
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (energy_point _ _ hr) (pow_nonneg (p z hz).le m)

end SphereMoments

#print axioms SphereMoments.energy
#print axioms SphereMoments.dualEnergy
#print axioms SphereMoments.energy_nn
#print axioms SphereMoments.energy_point
#print axioms SphereMoments.energy_pair_int
#print axioms SphereMoments.energy_int
#print axioms SphereMoments.energy_young
