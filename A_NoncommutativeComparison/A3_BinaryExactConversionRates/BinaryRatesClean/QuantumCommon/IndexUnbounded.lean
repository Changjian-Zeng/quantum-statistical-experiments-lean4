import QuantumCommon.IndexScaleWord

/-! A rate gap of arbitrary size at fixed dimensions. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1200000

theorem indexScale_estimate {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    (1:ℝ)/4 ≤ (1+t^2+2*t^3)/(2+2*t^4) ∧
    (t^4+t^2+2*t)/(2+2*t^4) ≤ 2*t := by
  have ha := ht.1
  have hb := ht.2.le
  have hc : 0 < 2 + 2*t^4 := by positivity
  have h4 : t^4 ≤ t := by simpa using pow_le_pow_of_le_one ha.le hb (by decide : 1 ≤ 4)
  have h2 : t^2 ≤ t := by simpa using pow_le_pow_of_le_one ha.le hb (by decide : 1 ≤ 2)
  rw [le_div_iff₀ hc,div_le_iff₀ hc]
  constructor
  · linarith [sq_nonneg t,pow_pos ha 3]
  · linarith [pow_pos ha 5]

theorem indexScale_block_bound {K n m : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (he : 2*t ≤ (1/4:ℝ)^K) (h : indexCovered (indexScaleX t) (indexScaleY t) n m) :
    K*m ≤ n := by
  obtain ⟨P,hP,eP⟩ := indexScaleX_path ht.1
  obtain ⟨Q,hQ,eQ⟩ := indexScaleY_path ht.1
  obtain ⟨ha,hb⟩ := indexScale_estimate ht
  have hu := (indexPath_bounds hQ (indexScaleY_state ht)).1
  have hl := indexPath_covered hP hQ (indexScaleX_state ht 1).1 (indexScaleY_state ht 1).1 h
  rw [eP,eQ] at hl
  rw [eQ] at hu
  have e : (1/4:ℝ)^n ≤ (1/4:ℝ)^(K*m) := by
    rw [pow_mul]
    exact (pow_le_pow_left₀ (by norm_num) ha n).trans
      (hl.trans (pow_le_pow_left₀ hu (hb.trans he) m))
  by_contra! hx
  have g := e.trans (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
    (show n+1 ≤ K*m from hx))
  rw [pow_succ] at g
  linarith [pow_pos (by norm_num : (0:ℝ) < 1/4) n]

theorem indexScale_unbounded (K : ℕ) (hK : 0 < K) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1,
      (∀ i, State (indexScaleX t i)) ∧ (∀ i, State (indexScaleY t i)) ∧
      Function.Injective (indexScaleX t) ∧ Function.Injective (indexScaleY t) ∧
      IsLUB (eventualRates (indexAllPairs (indexScaleX t) (indexScaleY t))) 1 ∧
      IsLUB (eventualRates (indexAllPairs (indexScaleY t) (indexScaleX t))) 1 ∧
      (∀ n m, indexCovered (indexScaleX t) (indexScaleY t) n m → K*m ≤ n) ∧
      (1:ℝ)/K ∈ upperBounds (eventualRates (indexCovered (indexScaleX t) (indexScaleY t))) ∧
      (1:ℝ)/K ∈ upperBounds (eventualRates (plainBlocks (indexScaleX t) (indexScaleY t))) := by
  let t := (1/4:ℝ)^K / 2
  have ht : t ∈ Set.Ioo (0:ℝ) 1 := by
    have h := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) (n := K)
    exact ⟨by unfold t; positivity,by unfold t; linarith⟩
  have he : 2*t ≤ (1/4:ℝ)^K := by unfold t; linarith
  have u : (1:ℝ)/K ∈ upperBounds (eventualRates (indexCovered (indexScaleX t) (indexScaleY t))) := by
    intro x hx
    refine eventual_le_block_bound ?_ hx.2
    rintro _ ⟨n,m,hn,h,rfl⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact_mod_cast indexScale_block_bound ht he h
  refine ⟨t,ht,fun i => ⟨indexScaleX_pos ht i,(indexScaleX_state ht i).2⟩,
    fun i => ⟨indexScaleY_pos ht i,(indexScaleY_state ht i).2⟩,
    indexScaleX_injective ht,indexScaleY_injective ht,(indexScale_rates ht).1,
    (indexScale_rates ht).2,fun _ _ h => indexScale_block_bound ht he h,u,?_⟩
  rintro x ⟨hr,k,hk⟩
  exact u ⟨hr,k,fun n hn => Or.inl (hk n hn)⟩

end QuantumCommon
