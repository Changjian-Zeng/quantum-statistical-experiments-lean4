import QuantumCommon.MeanWitness
import QuantumCommon.OrderComparison
import QuantumCommon.SingularPairBounds
import QuantumCommon.MeanDualRate

/-! Reciprocal rates force a power law for every two-row profile
through the designated row. The two rates can use different policies. -/

namespace QuantumCommon

open QCert Matrix BlockDiagMemory Real
open scoped ComplexOrder
set_option maxHeartbeats 1200000

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J} {F G : ℕ → ℕ → Prop} {r : ℝ}

/-- Restrict a single channel and, if present, its returned auxiliary to two rows. -/
theorem indexOrder_overlap (i j : τ) {n m : ℕ} (h : witnessBlocks i X Y n m) :
    overlapBlocks (binaryRows (X i) (X j)) (binaryRows (Y i) (Y j)) n m := by
  rcases h with ⟨T,hT⟩ | ⟨K,f,d,D,hd,ho,T,hT⟩
  · apply overlap_contains_shared
    apply ordinary_shared
    refine ⟨T,fun t => ?_⟩
    fin_cases t
    · exact hT i
    · exact hT j
  · refine ⟨K,f,d,D i,D j,hd i,hd j,ho j,T,fun t => ?_⟩
    fin_cases t
    · exact hT i
    · exact hT j

/-- A positive supremum forces a positive output at a positive input.
No closure under concatenation or attainment of the supremum is required. -/
theorem indexOrder_block (hr : 0 < r) (hl : IsLUB (eventualRates F) r) :
    ∃ n m, 0 < n ∧ 0 < m ∧ F n m := by
  by_contra h
  apply hr.not_ge
  apply hl.2
  intro z hz
  refine eventual_le_block_bound ?_ hz.2
  rintro _ ⟨n,m,hn,hm,rfl⟩
  have he : m = 0 := Nat.eq_zero_of_not_pos (fun hp => h ⟨n,m,hn,hp,hm⟩)
  rw [he,Nat.cast_zero,zero_div]

/-- A statistic that is positive on the source stays positive at positive rate. -/
theorem indexOrder_pos {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hr : 0 < r)
    (hf : ∀ k l, F k l → a ^ k ≤ b ^ l) (hl : IsLUB (eventualRates F) r) :
    0 < b := by
  obtain ⟨k,l,_,hl',h⟩ := indexOrder_block hr hl
  apply lt_of_le_of_ne hb
  intro he
  have hp := (pow_pos ha k).trans_le (hf k l h)
  rw [← he,zero_pow hl'.ne'] at hp
  exact (lt_irrefl _ hp)

/-- The power law includes the singular case where both readings vanish. -/
theorem indexOrder_power {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hr : 0 < r)
    (hf : ∀ k l, F k l → a ^ k ≤ b ^ l) (hg : ∀ k l, G k l → b ^ k ≤ a ^ l)
    (hl : IsLUB (eventualRates F) r) (hk : IsLUB (eventualRates G) (1/r)) :
    a = b ^ r := by
  rcases hb.1.eq_or_lt with hzero | hb'
  · rw [← hzero,Real.zero_rpow hr.ne']
    exact le_antisymm (le_of_not_gt fun hp =>
      (indexOrder_pos hp hb.1 hr hf hl).ne hzero) ha.1
  have ha' := indexOrder_pos hb' ha.1 (one_div_pos.mpr hr) hg hk
  have he := mean_reciprocal_lub ((one_le_inv₀ ha').mpr ha.2)
    ((one_le_inv₀ hb').mpr hb.2) hr
    (fun k l h => by
      rw [inv_pow,inv_pow]
      exact (inv_le_inv₀ (pow_pos hb' l) (pow_pos ha' k)).mpr (hf k l h))
    (fun k l h => by
      rw [inv_pow,inv_pow]
      exact (inv_le_inv₀ (pow_pos ha' l) (pow_pos hb' k)).mpr (hg k l h)) hl hk
  rw [Real.log_inv,Real.log_inv,mul_neg,neg_inj] at he
  rw [Real.rpow_def_of_pos hb',mul_comm,← he,Real.exp_log ha']

/-- A power identity on the closed interval without assumptions on the supports. -/
theorem indexOrder_profile_power (i j : τ) (hx : ∀ t, IsQuantumState (X t))
    (hy : ∀ t, IsQuantumState (Y t)) (hr : 0 < r)
    (hf : ∀ k l, F k l → witnessBlocks i X Y k l)
    (hg : ∀ k l, G k l → witnessBlocks i Y X k l)
    (hl : IsLUB (eventualRates F) r) (hk : IsLUB (eventualRates G) (1/r))
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    commonProfile (X i) (X j) s = commonProfile (Y i) (Y j) s ^ r := by
  exact indexOrder_power
    ⟨profile_nn (hx i).1 (hx j).1 s hs,profile_le_one (hx i) (hx j) hs⟩
    ⟨profile_nn (hy i).1 (hy j).1 s hs,profile_le_one (hy i) (hy j) hs⟩ hr
    (fun k l h => overlap_profile_order_all (hx i) (hx j) (hy i) (hy j)
      (indexOrder_overlap i j (hf k l h)) s hs)
    (fun k l h => overlap_profile_order_all (hy i) (hy j) (hx i) (hx j)
      (indexOrder_overlap i j (hg k l h)) s hs) hl hk

/-- The logarithmic form uses the real logarithm extended by zero at zero. -/
theorem indexOrder_profile (i j : τ) (hx : ∀ t, IsQuantumState (X t))
    (hy : ∀ t, IsQuantumState (Y t)) (hr : 0 < r)
    (hf : ∀ k l, F k l → witnessBlocks i X Y k l)
    (hg : ∀ k l, G k l → witnessBlocks i Y X k l)
    (hl : IsLUB (eventualRates F) r) (hk : IsLUB (eventualRates G) (1/r))
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    log (commonProfile (X i) (X j) s) = r * log (commonProfile (Y i) (Y j) s) := by
  rw [indexOrder_profile_power i j hx hy hr hf hg hl hk hs]
  rcases (profile_nn (hy i).1 (hy j).1 s hs).eq_or_lt with he | hp
  · rw [← he,Real.zero_rpow hr.ne',Real.log_zero,mul_zero]
  · rw [Real.log_rpow hp]

end QuantumCommon
