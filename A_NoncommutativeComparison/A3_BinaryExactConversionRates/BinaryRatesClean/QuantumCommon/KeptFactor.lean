import QuantumCommon.KeptWord
import QuantumCommon.RootFactor
import QuantumCommon.DiscardMass
import QuantumCommon.KronMass

/-! The catalyst may be chosen after the block lengths. Once the block
is fixed we reuse its product return, so the same strictly positive
factor suffices for every repetition of that block. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter
open scoped Kronecker ComplexOrder
variable {I J κ : Type} [Fintype I] [Fintype J] [Fintype κ]
  [DecidableEq I] [DecidableEq J] [DecidableEq κ]
  {A B : Sq I} {C D : Sq J} {K L : Sq κ} {n m : ℕ}

theorem kept_mass_factor (ha : State A) (hb : State B)
    (hk : IsQuantumState K) (hl : IsQuantumState L)
    {c : ℝ} (hp : 0 < c) (hw : c ∈ commonTraces K L)
    (h : fixedBlocks (binaryRows A B) (binaryRows C D) (binaryRows K L) n m) :
    maximalMass A B n * c ≤ maximalMass C D m := by
  have h₁ := tpow_psd ha.1.posSemidef n
  have h₂ := tpow_psd hb.1.posSemidef n
  exact (common_kron_lower h₁ h₂ hp hw).trans
    (kept_mass_upper h₁ h₂ hk.1 hl.1 hk.2 hl.2 (kept_word_iff.mpr h))

theorem kept_root_order (ha : State A) (hb : State B) (hc : State C) (hd : State D)
    (hk : IsQuantumState K) (hl : IsQuantumState L)
    (hp : ∃ c : ℝ, 0 < c ∧ c ∈ commonTraces K L) (hn : 0 < n)
    (h : fixedBlocks (binaryRows A B) (binaryRows C D) (binaryRows K L) n m) :
    commonRoot A B ^ n ≤ commonRoot C D ^ m := by
  by_cases hm : 0 < m
  · obtain ⟨c,hpos,hw⟩ := hp
    have hs := fixed_stable (binaryRows A B) (binaryRows C D) (binaryRows K L)
      (fun i => ((binary_faithful_iff _ _).mpr ⟨ha,hb⟩ i).2)
      (fun i => ((binary_faithful_iff _ _).mpr ⟨hc,hd⟩ i).2)
    apply root_order_factor (maximalMass_nonneg ha hb) (maximalMass_nonneg hc hd)
      (commonRoot_limit ha hb).2 (commonRoot_limit hc hd).2 hn hm hpos
    exact fun k => kept_mass_factor ha hb hk hl hpos hw (repeat_block hs h k)
  · rw [show m = 0 by omega, pow_zero]
    exact pow_le_one₀ (commonRoot_limit ha hb).1.le (commonRoot_le_one ha hb)

theorem kept_output_bound (ha : State A) (hb : State B) (hc : State C) (hd : State D)
    (hne : C ≠ D) (hk : IsQuantumState K) (hl : IsQuantumState L)
    (hp : ∃ c : ℝ, 0 < c ∧ c ∈ commonTraces K L) (hn : 0 < n)
    (h : fixedBlocks (binaryRows A B) (binaryRows C D) (binaryRows K L) n m) :
    (m:ℝ) ≤ rootRatio A B C D * n :=
  slope_from_mass (commonRoot_limit ha hb).1 (commonRoot_limit hc hd).1
    (commonRoot_lt hc hd hne) (kept_root_order ha hb hc hd hk hl hp hn h)

theorem faithful_kept_output [Nonempty κ]
    (ha : State A) (hb : State B) (hc : State C) (hd : State D)
    (hne : C ≠ D) (hk : State K) (hl : State L) (hn : 0 < n)
    (h : fixedBlocks (binaryRows A B) (binaryRows C D) (binaryRows K L) n m) :
    (m:ℝ) ≤ rootRatio A B C D * n :=
  kept_output_bound ha hb hc hd hne ⟨hk.1.posSemidef,hk.2⟩ ⟨hl.1.posSemidef,hl.2⟩
    (positive_common_trace hk.1 hl.1) hn h

end QuantumCommon
