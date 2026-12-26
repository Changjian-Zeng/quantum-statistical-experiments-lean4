import QuantumCommon.BlockRate
import CatalystCenterPetz.CatalystCenterReduction

/-! Endpoint and extended-value tests for strict asymptotic feasibility. -/
namespace QuantumCommon

open CatalystCenterPetz

/-- A loss of at most one copy on odd lengths is invisible at every
strictly smaller rate, but breaks exact floor feasibility at one. -/
theorem parity_strict_not_floor :
    EventuallyAchievesRate parityBlocks 1 ∧ ¬ EventuallyFloor parityBlocks 1 := by
  refine ⟨⟨zero_le_one, ?_⟩, endpoint_counterexample.2.2⟩
  intro t ht
  have hd : 0 < 1 - t := sub_pos.mpr ht
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / (1-t))
  refine ⟨N+1, fun n hn => ⟨n-1, ?_, ?_⟩⟩
  · have h : (N:ℝ) ≤ n := Nat.cast_le.mpr (by omega)
    have hbig := (div_lt_iff₀ hd).mp (hN.trans_le h)
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    linarith
  · unfold parityBlocks
    omega

/-- Arbitrarily large output at any input gives an infinite rate. -/
theorem unrestricted_rate_top : asymptoticRateOf (fun _ _ => True) = ⊤ := by
  by_contra h
  let b := asymptoticRateOf (fun _ _ => True)
  have hb : 0 ≤ b.toReal := ENNReal.toReal_nonneg
  have hm : EventuallyAchievesRate (fun _ _ => True) (b.toReal + 1) := by
    refine ⟨by positivity, fun t _ => ⟨0, fun n _ => ?_⟩⟩
    obtain ⟨m, hm⟩ := exists_nat_gt (t*n)
    exact ⟨m, hm.le, trivial⟩
  have hu : ENNReal.ofReal (b.toReal + 1) ≤ b := ofReal_le_asymptoticRateOf hm
  have hl : b.toReal + 1 ≤ b.toReal :=
    (ENNReal.ofReal_le_ofReal_iff hb).mp (hu.trans_eq (ENNReal.ofReal_toReal h).symm)
  linarith

/-- If only empty outputs are feasible, the strict rate is zero. -/
theorem empty_output_rate_zero : asymptoticRateOf (fun _ m => m = 0) = 0 := by
  refine le_antisymm (sSup_le ?_) bot_le
  rintro _ ⟨r, hr, rfl⟩
  apply le_of_eq
  apply ENNReal.ofReal_eq_zero.mpr
  by_contra! h
  obtain ⟨t,ht,htr⟩ := exists_between h
  obtain ⟨N,hN⟩ := hr.2 t htr
  obtain ⟨m,hlo,hm⟩ := hN (N+1) (by omega)
  have hpos : 0 < t * (↑(N+1 : ℕ) : ℝ) := by positivity
  rw [hm, Nat.cast_zero] at hlo
  exact hpos.not_ge hlo

/-- Strict achievability uses exactly the floor tests for lower rates
in the downward closure. This needs no concatenation or normalization.
Negative test rates matter when r = 0 and feasibility can be empty. -/
theorem strict_iff_lower_floors {F : ℕ → ℕ → Prop} {r : ℝ} :
    EventuallyAchievesRate F r ↔
      0 ≤ r ∧ ∀ t : ℝ, t < r →
        EventuallyFloor (fun n k => ∃ m, k ≤ m ∧ F n m) t := by
  constructor
  · rintro ⟨hr,h⟩
    refine ⟨hr, fun t ht => ?_⟩
    obtain ⟨N,hN⟩ := h t ht
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨m,hlo,hm⟩ := hN n hn
    refine ⟨m, ?_, hm⟩
    rcases le_total 0 (t*n) with hpos | hneg
    · exact_mod_cast (Nat.floor_le hpos).trans hlo
    · rw [Nat.floor_of_nonpos hneg]
      exact Nat.zero_le _
  · rintro ⟨hr,h⟩
    refine ⟨hr, fun t ht => ?_⟩
    obtain ⟨u,htu,hur⟩ := exists_between ht
    obtain ⟨N,hN⟩ := h u hur
    obtain ⟨q,hq⟩ := exists_nat_gt (1 / (u-t))
    refine ⟨max N q, fun n hn => ?_⟩
    obtain ⟨m,hlo,hm⟩ := hN n (le_of_max_le_left hn)
    refine ⟨m, ?_, hm⟩
    have hl := (div_lt_iff₀ (sub_pos.mpr htu)).mp
      (hq.trans_le (Nat.cast_le.mpr (le_of_max_le_right hn)))
    have hu : (⌊u*n⌋₊ : ℝ) ≤ m := Nat.cast_le.mpr hlo
    linarith [Nat.lt_floor_add_one (u*n)]

/-- A downward-closed relation needs no additional closure before testing. -/
theorem strict_iff_lower_floors_of_down {F : ℕ → ℕ → Prop} {r : ℝ}
    (hd : ∀ {n m k}, F n m → k ≤ m → F n k) :
    EventuallyAchievesRate F r ↔
      0 ≤ r ∧ ∀ t : ℝ, t < r → EventuallyFloor F t := by
  have heq : (fun n k => ∃ m, k ≤ m ∧ F n m) = F := by
    funext n k
    exact propext ⟨fun ⟨_,hk,h⟩ => hd h hk, fun h => ⟨k,le_rfl,h⟩⟩
  rw [strict_iff_lower_floors, heq]

/-- Dropping the negative tests at zero would let the empty relation pass. -/
theorem empty_strict_zero_fails : ¬ EventuallyAchievesRate (fun _ _ => False) 0 := by
  intro h
  obtain ⟨N,hN⟩ := h.2 (-1) (by norm_num)
  obtain ⟨_,_,hf⟩ := hN N le_rfl
  exact hf

end QuantumCommon
