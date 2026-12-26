import QuantumCommon.OrderShortSpectral
import QuantumCommon.OrderRates

/-! Sharp open interval despite strict profile slack at every s in (0,1]. -/
namespace QuantumCommon
open QCert Matrix Real BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1400000

theorem short_spectral_rates {x y : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1)
    (hy : y ∈ Set.Ioc (0:ℝ) 1) :
    let X := crossPair x (y/3)
    let Y := binaryRows (criticalA ⊗ₖ crossLeft x) (criticalB ⊗ₖ crossRight y)
    eventualRates (plainBlocks X Y) = Set.Ico 0 1 ∧
    eventualRates (sharedBlocks X Y) = Set.Ico 0 1 ∧
    eventualRates (overlapBlocks X Y) = Set.Ico 0 1 := by
  intro X Y
  have hx' : x ∈ Set.Ioc (0:ℝ) 1 := ⟨hx.1,hx.2.le⟩
  have hy' : y/3 ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> linarith [hy.1,hy.2]
  have hC := crossLeft_state (x:=x) ⟨hx.1.le,hx.2.le⟩
  have hD := crossRight_state (x:=y/3) ⟨hy'.1.le,hy'.2.le⟩
  obtain ⟨ha,hb,e,f,hstrict,_,_,hn⟩ := short_spectral_gap hx' hy
  have h₁ : Set.Ico 0 1 ⊆ eventualRates (plainBlocks X Y) := by
    intro r hr
    refine ⟨hr.1,(cross_spectrum hx hy' ha hb 1 zero_le_one).1.mp ?_ r hr.1 hr.2⟩
    intro s hs
    rw [Real.rpow_one,← cross_profile (x:=x) (y:=y/3) ⟨hx.1.le,hx.2.le⟩
      ⟨hy'.1.le,hy'.2.le⟩ hs]
    rcases hs.1.eq_or_lt with h|h
    · rw [← h,e,f]
    · exact (hstrict s ⟨h,hs.2⟩).le
  have h₂ : eventualRates (plainBlocks X Y) ⊆ eventualRates (sharedBlocks X Y) := by
    rintro r ⟨hr,N,hN⟩
    exact ⟨hr,N,fun n hn' => ordinary_shared (hN n hn')⟩
  have h₃ : eventualRates (sharedBlocks X Y) ⊆ eventualRates (overlapBlocks X Y) := by
    rintro r ⟨hr,N,hN⟩
    exact ⟨hr,N,fun n hn' => overlap_contains_shared (hN n hn')⟩
  have h₄ : eventualRates (overlapBlocks X Y) ⊆ Set.Ico 0 1 := by
    rintro r ⟨hr,N,hN⟩
    refine ⟨hr,lt_of_not_ge ?_⟩
    intro h
    let n := N+1
    let m := ⌊r * n⌋₊
    have hnm : n ≤ m := Nat.le_floor (le_mul_of_one_le_left (Nat.cast_nonneg n) h)
    have hg : overlapBlocks X Y n m := hN n (Nat.le_succ N)
    rcases hnm.eq_or_lt with he|he
    · rw [← he] at hg
      exact hn n (Nat.succ_pos _) hg
    have hu := overlap_profile_order_all hC hD ha hb hg 0 ⟨le_rfl,zero_le_one⟩
    rw [e,f] at hu
    have hh := log_le_log (pow_pos hx.1 n) hu
    rw [log_pow,log_pow] at hh
    exact (mul_lt_mul_of_neg_right (by exact_mod_cast he : (n:ℝ) < m)
      (log_neg hx.1 hx.2)).not_ge hh
  exact ⟨Set.Subset.antisymm (h₂.trans (h₃.trans h₄)) h₁,
    Set.Subset.antisymm (h₃.trans h₄) (h₁.trans h₂),
    Set.Subset.antisymm h₄ (h₁.trans (h₂.trans h₃))⟩

end QuantumCommon
