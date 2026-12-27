import OrbitConversion

namespace QuantumCommon
open Filter Topology
open scoped ENNReal

/-- Each strict lower bound is eventually exceeded by one finite block size.
Only that lower bound is converted to a real number, so the limit may be infinite. -/
theorem layer_limit {D : Type} {l : Filter D} {f : D → ℝ≥0∞} {L : ℝ≥0∞}
    (upper : ∀ b, L < b → ∀ᶠ x in l, f x < b)
    (lower : 0 < L → ∃ t : ℕ, ∀ k : ℕ, 0 < k → ∀ r : ℝ, 0 < r →
      ENNReal.ofReal r < L → ∀ᶠ x in l, ENNReal.ofReal (r*k / ((k:ℝ)+t*r)) ≤ f x) :
    Tendsto f l (𝓝 L) := by
  refine tendsto_order.mpr ⟨?_,upper⟩
  intro b hb
  obtain ⟨t,h⟩ := lower (bot_le.trans_lt hb)
  obtain ⟨r,_,hbr,hrL⟩ := ENNReal.lt_iff_exists_real_btwn.mp hb
  have hf : b ≠ ∞ := (hb.trans_le le_top).ne
  have p := (ENNReal.lt_ofReal_iff_toReal_lt hf).mp hbr
  have hr := ENNReal.toReal_nonneg.trans_lt p
  have he := sub_pos.mpr p
  obtain ⟨k,hk⟩ := exists_nat_gt (b.toReal * t * r / (r - b.toReal))
  have hk' : (0:ℝ) < k :=
    (div_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg t))
      hr.le) he.le).trans_lt hk
  have bound : b < ENNReal.ofReal (r*k / ((k:ℝ)+t*r)) := by
    apply (ENNReal.lt_ofReal_iff_toReal_lt hf).mpr
    apply (lt_div_iff₀ (by positivity : 0 < (k:ℝ)+t*r)).mpr
    linarith [(div_lt_iff₀ he).mp hk]
  exact (h k (Nat.cast_pos.mp hk') r hr hrL).mono fun _ hle => bound.trans_le hle

end QuantumCommon
