import QuantumCommon.BestLimit

/-! Different blocks need not compose with one another. Only repetition
and truncation within a chosen feasible subrelation are used. -/
namespace QuantumCommon
open Filter

def coveredByStable (F : ℕ → ℕ → Prop) : Prop :=
  (∀ n, F n 0) ∧ ∀ n m, F n m →
    ∃ G : ℕ → ℕ → Prop, BlockStable G ∧ G n m ∧ ∀ i j, G i j → F i j

variable {F : ℕ → ℕ → Prop}

theorem covered_upper (h : coveredByStable F) :
    upperBounds (blockSlopes F) = upperBounds (eventualRates F) := by
  ext b
  constructor
  · intro hb _ hr
    exact eventual_le_block_bound hb hr.2
  · rintro hb _ ⟨n,m,hn,hf,rfl⟩
    obtain ⟨G,hg,hgm,sub⟩ := h.2 n m hf
    have hu : b ∈ upperBounds (eventualRates G) := by
      rintro r ⟨hr,N,hN⟩
      exact hb ⟨hr,N,fun i hi => sub _ _ (hN i hi)⟩
    rw [← block_upper_eq hg] at hu
    exact hu ⟨n,m,hn,hgm,rfl⟩

theorem covered_limit (h : coveredByStable F) (hb : BddAbove (blockSlopes F)) :
    Tendsto (QRate.best F) atTop (nhds (sSup (blockSlopes F))) ∧
    sSup (eventualRates F) = sSup (blockSlopes F) := by
  have hu := isLUB_csSup (show (blockSlopes F).Nonempty from ⟨_,1,0,by decide,h.1 1,rfl⟩) hb
  have hv : IsLUB (eventualRates F) (sSup (blockSlopes F)) := by
    unfold IsLUB
    rw [← covered_upper h]
    exact hu
  have hsub {n : ℕ} (hn : 0 < n) : QRate.rates F n ⊆ blockSlopes F := by
    rintro _ (rfl|⟨m, hm, rfl⟩)
    · exact ⟨n,0,hn,h.1 n,by simp⟩
    · exact ⟨n,m,hn,hm,rfl⟩
  refine ⟨tendsto_order.2 ⟨?_, ?_⟩,
    hv.csSup_eq ⟨0, le_rfl, 0, fun n _ => by simpa using h.1 n⟩⟩
  · intro a ha
    by_contra hbad
    apply ha.not_ge
    apply hv.2
    rintro r ⟨_,N,hN⟩
    by_contra! har
    apply hbad
    obtain ⟨k,hk⟩ := exists_nat_gt (1 / (r-a))
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop k,
      eventually_ge_atTop 1] with n hn hnk hn1
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hfar := (div_lt_iff₀ (sub_pos.mpr har)).mp (hk.trans_le (Nat.cast_le.mpr hnk))
    have hmem : (⌊r*n⌋₊ : ℝ) / n ∈ QRate.rates F n := Or.inr ⟨_,hN n hn,rfl⟩
    apply lt_of_lt_of_le _ (le_csSup (hb.mono (hsub (by omega))) hmem)
    apply (lt_div_iff₀ hn').mpr
    linarith only [hfar, Nat.lt_floor_add_one (r*n)]
  · intro a ha
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hz : (0:ℝ) ∈ QRate.rates F n := Set.mem_insert _ _
    exact lt_of_le_of_lt (csSup_le ⟨0,hz⟩ fun _ hr =>
      hu.1 (hsub (by omega : 0 < n) hr)) ha

end QuantumCommon
