import QuantumCommon.Unified

noncomputable section
namespace RowLists
open QuantumCommon CatalystCenterPetz Filter
open scoped ENNReal

theorem rate_transfer {ι : Type} [Fintype ι] {F : ℕ → ℕ → Prop}
    {G : ι → ℕ → ℕ → Prop} (hs : ∀ i, BlockStable (G i))
    (cut : ∀ n m, F n m → ∀ i, G i n m)
    (b : ℕ) (join : ∀ n m, (∀ i, G i n m) → F (n+b) m) :
    asymptoticRateOf F = ⨅ i, asymptoticRateOf (G i) := by
  refine le_antisymm (le_iInf fun i => asymptoticRateOf_mono fun n m h => cut n m h i) ?_
  by_contra! h
  obtain ⟨v,hv,hw⟩ := exists_between h
  have vn : v ≠ ⊤ := (hw.trans_le le_top).ne
  let r := v.toReal
  have vr : ENNReal.ofReal r = v := ENNReal.ofReal_toReal vn
  refine hv.not_ge (vr ▸ ofReal_le_asymptoticRateOf (P := F) (r := r) ⟨ENNReal.toReal_nonneg,?_⟩)
  intro t ht
  have high (i : ι) : ∀ᶠ n : ℕ in atTop, G i n ⌊r * n⌋₊ := by
    have e : ENNReal.ofReal r < asymptoticRateOf (G i) :=
      vr.trans_lt (hw.trans_le (iInf_le _ i))
    rw [rate_eq_blocks (hs i),lt_sSup_iff] at e
    obtain ⟨_,⟨_,⟨n,m,hn,hm,rfl⟩,rfl⟩,lt⟩ := e
    exact eventually_atTop.2 (eventual_of_better_block (hs i) hn hm ENNReal.toReal_nonneg
      (lt_of_not_ge fun h' => lt.not_ge (ENNReal.ofReal_le_ofReal h')))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eventually_all.2 high)
  obtain ⟨k,hk⟩ := exists_nat_gt ((1+t*b)/(r-t))
  refine ⟨max N k + b,fun n hn => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show b ≤ n by omega)
  rw [Nat.add_comm b]
  refine ⟨⌊r * j⌋₊,?_,join j _ (hN j (by omega))⟩
  have hj : k ≤ j := by omega
  have gap := (div_lt_iff₀ (sub_pos.mpr ht)).mp (hk.trans_le (Nat.cast_le.mpr hj))
  push_cast
  linarith [Nat.lt_floor_add_one (r*j)]

end RowLists
