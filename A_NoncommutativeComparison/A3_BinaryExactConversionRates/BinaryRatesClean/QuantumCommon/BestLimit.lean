import Converse
import QuantumCommon.BlockRate

/-! Relating the optimum at an individual block length to the rate achievable
at every sufficiently large length. All suprema in this module are real. -/
namespace QuantumCommon
open Filter

variable {F : ℕ → ℕ → Prop}

theorem block_sup_lub (hs : BlockStable F) (hb : BddAbove (blockSlopes F)) :
    IsLUB (blockSlopes F) (sSup (blockSlopes F)) :=
  isLUB_csSup ⟨_,1,0,by decide,hs.empty 1,rfl⟩ hb

theorem eventual_sup_eq (hs : BlockStable F) (hb : BddAbove (blockSlopes F)) :
    sSup (eventualRates F) = sSup (blockSlopes F) := by
  have h := (block_lub_iff hs).mp (block_sup_lub hs hb)
  exact h.csSup_eq ⟨0, le_rfl, 0, fun n _ => by simpa using hs.empty n⟩

theorem rates_subset_blocks (hs : BlockStable F) {n : ℕ} (hn : 0 < n) :
    QRate.rates F n ⊆ blockSlopes F := by
  rintro x (rfl|⟨m, hm, rfl⟩)
  · exact ⟨n,0,hn,hs.empty n,by simp⟩
  · exact ⟨n,m,hn,hm,rfl⟩

/-- Any rate attainable with floor rounding eventually beats each strictly
smaller real threshold, even when the optimum need not be attained. -/
theorem eventually_best_gt (hs : BlockStable F) (hb : BddAbove (blockSlopes F))
    {a r : ℝ} (har : a < r) (hf : EventuallyFloor F r) :
    ∀ᶠ n : ℕ in atTop, a < QRate.best F n := by
  obtain ⟨N,hN⟩ := hf
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / (r-a))
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop k,
    eventually_ge_atTop 1] with n hn hnk hn1
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hfar := (div_lt_iff₀ (sub_pos.mpr har)).mp (hk.trans_le (Nat.cast_le.mpr hnk))
  have hmem : (⌊r*n⌋₊ : ℝ) / n ∈ QRate.rates F n :=
    Or.inr ⟨_,hN n hn,rfl⟩
  apply lt_of_lt_of_le _ (le_csSup (hb.mono (rates_subset_blocks hs (by omega))) hmem)
  apply (lt_div_iff₀ hn').mpr
  linarith only [hfar, Nat.lt_floor_add_one (r*n)]

/-- Stability upgrades a bounded limsup comparison to convergence. The
finite-length denominator need only be positive eventually. -/
theorem best_tendsto (hs : BlockStable F) (hb : BddAbove (blockSlopes F)) :
    Tendsto (QRate.best F) atTop (nhds (sSup (blockSlopes F))) := by
  have h := block_sup_lub hs hb
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    by_contra hbad
    apply ha.not_ge
    apply ((block_lub_iff hs).mp h).2
    intro r hr
    exact le_of_not_gt fun har => hbad (eventually_best_gt hs hb har hr.2)
  · intro a ha
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hz : (0:ℝ) ∈ QRate.rates F n := Set.mem_insert _ _
    exact lt_of_le_of_lt (csSup_le ⟨0,hz⟩ fun _ hr =>
      h.1 (rates_subset_blocks hs (by omega : 0 < n) hr)) ha

end QuantumCommon

