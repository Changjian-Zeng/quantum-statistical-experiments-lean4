import DimensionLoss

noncomputable section
namespace ExteriorPowers
open JointGrid CongruentForms

theorem remove_dimension {I : Type*} {R S : ℝ} {p q : I → ℝ}
    (hr : 0 ≤ R) (hs : 0 ≤ S) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (d : ℕ)
    (h : ∀ n : ℕ, 0 < n → ∃ i, R ^ n * q i ^ n ≤
      (2 * ((n : ℝ) + 1) ^ d) * (S ^ n * p i ^ n))
    (u : ℝ) (hu : 1 < u) : ∃ i, R * q i ≤ u * (S * p i) := by
  obtain ⟨n, hn, bound⟩ := dimension_loss (d := d) hu
  obtain ⟨i, hi⟩ := h n hn
  refine ⟨i, real_absorb (mul_nonneg hr (hq i)) (mul_nonneg hs (hp i))
    (one_pos.trans hu) hn ?_⟩
  rw [mul_pow, mul_pow]
  exact hi.trans (mul_le_mul_of_nonneg_right bound.le
    (mul_nonneg (pow_nonneg hs n) (pow_nonneg (hp i) n)))

variable {L : Type}

theorem sym_dim (X : Packet L) (n : ℕ) :
    (Fintype.card (symPacket X n).D : ℝ) ≤ ((n : ℝ) + 1) ^ Fintype.card X.D := by
  change (Fintype.card ↥(typeSet X.D n) : ℝ) ≤ _
  rw [Fintype.card_coe]
  exact_mod_cast type_card X.D n

theorem sym_inhabited (X : Packet L) [Nonempty X.D] (n : ℕ) :
    Nonempty (symPacket X n).D :=
  (type_nonempty X.D n).to_subtype

end ExteriorPowers
#print axioms ExteriorPowers.remove_dimension
#print axioms ExteriorPowers.sym_dim
#print axioms ExteriorPowers.sym_inhabited
