import PeakVector
import ContactError

noncomputable section
namespace CircleLimits
open Matrix QCert JointGrid PeakForms ExteriorPowers
open scoped MatrixOrder ComplexOrder

theorem peak_control {L : Type} {M : ∀ W : Packet L, Sq W.D} {X Y : Packet L}
    [Nonempty X.D] [Nonempty Y.D] {a b K u : ℝ} (m : Compatible M)
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u)
    (test : a * topValue M 1 Y ≤ u * (b * topValue M 1 X))
    (bd : topValue M 1 X • (M X)⁻¹ ≤ K • (1 : Sq X.D))
    {x y : X.D → ℂ} (vx : star x ⬝ᵥ x = 1) (vy : star y ⬝ᵥ y = 1)
    (e : (topValue M 1 X • (M X)⁻¹) *ᵥ y = y) :
    (a / b) * pureValue (M X) (M Y) x ≤ u * (1 + K * (star (x-y) ⬝ᵥ (x-y)).re) := by
  have h : (topValue M 1 X • (M X)⁻¹).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_smul, star_trivial, (m.pos X).inv.1.eq]
  have q := contact_error h bd vx vy e
  rw [smul_mulVec, dotProduct_smul, ← Complex.coe_smul, smul_eq_mul, Complex.re_ofReal_mul] at q
  have p : 0 ≤ inverseForm (M X) x :=
    (Complex.nonneg_iff.mp ((m.pos X).inv.posSemidef.dotProduct_mulVec_nonneg x)).1
  have d : 0 < (Fintype.card Y.D : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have t : (M Y).trace.re / (Fintype.card Y.D : ℝ) ≤ topValue M 1 Y := by
    rw [div_le_iff₀ d, mul_comm]
    exact trace_top m Y
  have c : a / b * topValue M 1 Y ≤ u * topValue M 1 X := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hb]
    exact test.trans_eq (by ring)
  rw [pure_value (m.pos X), mul_div_assoc]
  calc
    _ ≤ a / b * (inverseForm (M X) x * topValue M 1 Y) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t p) (div_pos ha hb).le
    _ = (a / b * topValue M 1 Y) * inverseForm (M X) x := by ring
    _ ≤ (u * topValue M 1 X) * inverseForm (M X) x := mul_le_mul_of_nonneg_right c p
    _ = u * (topValue M 1 X * inverseForm (M X) x) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left q hu.le

end CircleLimits

#print axioms CircleLimits.peak_control
