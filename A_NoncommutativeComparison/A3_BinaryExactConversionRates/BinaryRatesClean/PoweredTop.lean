import DimensionBound

noncomputable section
namespace ExteriorPowers
open PeakForms JointGrid CongruentForms QCert Real
open scoped ComplexOrder

variable {L : Type} {v : L → ℝ} {g : Packet L → ℝ} {M : ∀ X : Packet L, Sq X.D}

theorem raised_radius [Fintype L] (r : Ordinary v g) (X : Packet L) [Nonempty X.D] (n : ℕ) :
    symRadius v g (symPacket X n) ^ (∑ i, v i) = (symRadius v g X ^ (∑ i, v i)) ^ n := by
  rw [ordinary_symmetric_top r, ← rpow_natCast_mul (sym_nonneg r X),
    mul_comm (n : ℝ) (∑ i, v i), rpow_mul_natCast (sym_nonneg r X)]

theorem raised_top (m : Compatible M) {q : ℝ} (hq : 0 < q) (X : Packet L)
    [Nonempty X.D] (n : ℕ) :
    topValue M q (symPacket X n) = (topValue M q X) ^ n := by
  have hp (Y : Packet L) := (m.pos Y).posSemidef
  have h := top_nonneg hp one_pos X
  rw [top_power hp hq (symPacket X n), top_power hp hq X, matrix_symmetric_top m,
    ← rpow_natCast_mul h, mul_comm (n : ℝ) q, rpow_mul_natCast h]

theorem unpower {x y z w u q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hw : 0 ≤ w) (hu : 0 < u) (hq : 0 < q)
    (h : x^q * y^q ≤ u^q * (z^q * w^q)) : x*y ≤ u*(z*w) := by
  apply (rpow_le_rpow_iff (mul_nonneg hx hy) (mul_nonneg hu.le (mul_nonneg hz hw)) hq).mp
  rw [mul_rpow hx hy, mul_rpow hu.le (mul_nonneg hz hw), mul_rpow hz hw]
  exact h

end ExteriorPowers

#print axioms ExteriorPowers.raised_radius
#print axioms ExteriorPowers.raised_top
#print axioms ExteriorPowers.unpower
