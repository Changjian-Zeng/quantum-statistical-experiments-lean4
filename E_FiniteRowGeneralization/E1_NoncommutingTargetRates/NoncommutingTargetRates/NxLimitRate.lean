import CtConsequences

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert CatalystCenterPetz CentralTargetRates Filter
open scoped ENNReal Kronecker

variable {m n b a b₀ h c : ℕ} {r η C κ β ρ ε e d : ℝ}
    {T I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {X : T → Sq I} {Y : T → Sq D}

theorem limit_slope {F : ℕ → ℕ → Prop} (hf : BlockStable F)
    {q : ℝ} (hq : 0 < q) (hr : q < r)
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
      ∃ N : ℕ, 0 < N ∧ (N:ℝ) ≤ (1+η)*n ∧ F N ⌊r*n⌋₊) :
    ENNReal.ofReal q ≤ asymptoticRateOf F := by
  obtain ⟨η,hη,hη'⟩ := exists_between (sub_pos.mpr ((one_lt_div hq).mpr hr))
  have hs : q*(1+η) < r := by
    rw [mul_comm]
    exact (lt_div_iff₀ hq).mp (by linarith only [hη'])
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(r-q*(1+η)))
  obtain ⟨n,hn,N,hN,hN',hb⟩ := ((eventually_ge_atTop k).and (h η hη)).exists
  have hl := (div_lt_iff₀ (sub_pos.mpr hs)).mp (hk.trans_le (Nat.cast_le.mpr hn))
  have hq' : q ≤ (⌊r*n⌋₊:ℝ)/N := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr hN)).mpr
    linarith only [mul_le_mul_of_nonneg_left hN' hq.le,hl,Nat.lt_floor_add_one (r*n)]
  rw [rate_eq_blocks hf]
  exact (ENNReal.ofReal_le_ofReal hq').trans (le_sSup ⟨_,⟨_,_,hN,hb,rfl⟩,rfl⟩)

theorem limit_lower (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hr : 0 < r) (h : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
      ∃ N : ℕ, 0 < N ∧ (N:ℝ) ≤ (1+η)*n ∧ plainBlocks X Y N ⌊r*n⌋₊) :
    ENNReal.ofReal r ≤ asymptoticRateOf (plainBlocks X Y) := by
  by_contra! hlt
  obtain ⟨q,hq,hq'⟩ := exists_between hlt
  have hn : q ≠ ∞ := (hq'.trans_le le_top).ne
  have hp := ENNReal.toReal_pos (bot_le.trans_lt hq).ne' hn
  have hl := (ENNReal.toReal_lt_toReal hn ENNReal.ofReal_ne_top).mpr hq'
  rw [ENNReal.toReal_ofReal hr.le] at hl
  have hf := plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)
  exact hq.not_ge ((ENNReal.ofReal_toReal hn).symm.trans_le (limit_slope hf hp hl h))

end NoncommutingTargetRates
