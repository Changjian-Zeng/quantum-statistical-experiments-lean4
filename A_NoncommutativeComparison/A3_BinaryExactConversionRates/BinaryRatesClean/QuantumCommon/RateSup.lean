import QuantumCommon.BlockRate
import CatalystCenterPetz.CatalystCenterReduction

/-! Comparison of the strict-test convention and the all-large floor convention.
The comparison of suprema does not identify their feasible endpoints. -/

namespace QuantumCommon

open scoped ENNReal

variable {F : ℕ → ℕ → Prop} {r : ℝ}

/-- A one-copy loss is immaterial at every strictly lower test rate. -/
theorem floor_to_strict_rate (hr : r ∈ eventualRates F) :
    CatalystCenterPetz.EventuallyAchievesRate F r := by
  obtain ⟨hr, N, hN⟩ := hr
  refine ⟨hr, fun s hs => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (r - s))
  refine ⟨max N k, fun n hn => ⟨⌊r * n⌋₊, ?_, hN n (le_max_left _ _ |>.trans hn)⟩⟩
  have hkn : k ≤ n := le_trans (le_max_right _ _) hn
  have hgap := (div_lt_iff₀ (sub_pos.mpr hs)).mp (hk.trans_le (Nat.cast_le.mpr hkn))
  linarith [Nat.lt_floor_add_one (r * n)]

/-- Empty output and output disposal suffice for the strict-test comparison. -/
theorem strict_upper_eq_of_down (hz : ∀ n, F n 0)
    (hd : ∀ {n m k}, F n m → k ≤ m → F n k) :
    upperBounds {r : ℝ | CatalystCenterPetz.EventuallyAchievesRate F r} =
      upperBounds (eventualRates F) := by
  ext b
  constructor
  · exact fun hb _ hr => hb (floor_to_strict_rate hr)
  · intro hb r hr
    have hb0 : 0 ≤ b := hb ⟨le_rfl, 0, fun n _ => by simpa using hz n⟩
    by_contra! hlt
    obtain ⟨s, hbs, hsr⟩ := exists_between hlt
    obtain ⟨N, hN⟩ := hr.2 s hsr
    have hs := hb0.trans hbs.le
    apply hbs.not_ge
    apply hb
    refine ⟨hs, N, fun n hn => ?_⟩
    obtain ⟨m, hm, hf⟩ := hN n hn
    apply hd hf
    exact_mod_cast (Nat.floor_le (mul_nonneg hs (Nat.cast_nonneg n))).trans hm

/-- Extended suprema of real images are determined by real upper bounds,
including when both sets are unbounded. -/
theorem ofReal_sup_eq_of_upper_eq {S T : Set ℝ} (h : upperBounds S = upperBounds T) :
    sSup (ENNReal.ofReal '' S) = sSup (ENNReal.ofReal '' T) := by
  have aux : ∀ (A B : Set ℝ), upperBounds A = upperBounds B →
      sSup (ENNReal.ofReal '' A) ≤ sSup (ENNReal.ofReal '' B) := by
    intro A B e
    let x : ℝ≥0∞ := sSup (ENNReal.ofReal '' B)
    change _ ≤ x
    by_cases ht : x = ⊤
    · rw [ht]
      exact le_top
    have test (r : ℝ) : ENNReal.ofReal r ≤ x ↔ r ≤ x.toReal := by
      have hiff : ENNReal.ofReal r ≤ ENNReal.ofReal x.toReal ↔ r ≤ x.toReal :=
        ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg
      rw [ENNReal.ofReal_toReal ht] at hiff
      exact hiff
    have hx : x.toReal ∈ upperBounds A := by
      rw [e]
      exact fun r hr => (test r).mp (le_sSup ⟨r, hr, rfl⟩)
    apply sSup_le
    rintro _ ⟨r, hr, rfl⟩
    exact (test r).mpr (hx hr)
  exact le_antisymm (aux S T h) (aux T S h.symm)

/-- Only the suprema are identified, with no assumption of a finite rate. -/
theorem rate_eq_floor_of_down (hz : ∀ n, F n 0)
    (hd : ∀ {n m k}, F n m → k ≤ m → F n k) :
    CatalystCenterPetz.asymptoticRateOf F = sSup (ENNReal.ofReal '' eventualRates F) := by
  have he : {x : ℝ≥0∞ | ∃ r : ℝ, CatalystCenterPetz.EventuallyAchievesRate F r ∧
      x = ENNReal.ofReal r} =
      ENNReal.ofReal '' {r : ℝ | CatalystCenterPetz.EventuallyAchievesRate F r} := by
    ext x
    exact ⟨fun ⟨r, hr, he⟩ => ⟨r, hr, he.symm⟩, fun ⟨r, hr, he⟩ => ⟨r, hr, he.symm⟩⟩
  rw [CatalystCenterPetz.asymptoticRateOf, he]
  exact ofReal_sup_eq_of_upper_eq (strict_upper_eq_of_down hz hd)

theorem rate_eq_floor (h : BlockStable F) :
    CatalystCenterPetz.asymptoticRateOf F = sSup (ENNReal.ofReal '' eventualRates F) :=
  rate_eq_floor_of_down h.empty h.down

/-- Concatenation also allows passing from eventual rates to finite slopes. -/
theorem rate_eq_blocks (h : BlockStable F) :
    CatalystCenterPetz.asymptoticRateOf F = sSup (ENNReal.ofReal '' blockSlopes F) :=
  (rate_eq_floor h).trans (ofReal_sup_eq_of_upper_eq (block_upper_eq h).symm)

end QuantumCommon
