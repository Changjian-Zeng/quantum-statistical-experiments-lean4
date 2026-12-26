import QuantumCommon.ArcSlackShiftLaws
import QuantumCommon.ArcSlackShiftJoin
import QuantumCommon.ArcRootWordCancel

/-! Returnable auxiliary experiments with common support and a positive
common block multiplier can be cancelled simultaneously. The two directions
may initially use different channels and different auxiliaries. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1100000

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J}

theorem arcSlackShift_covered (u : τ) (hx : ∀ i, State (X i)) (hy : ∀ i, State (Y i))
    {q p : ℕ} (h : indexCovered X Y q p) (g : indexCovered Y X p q) :
    plainBlocks X Y q p ∧ plainBlocks Y X p q := by
  obtain ⟨K,f,d,D,hd,hD⟩ := arcSlackShift_faithful u hx hy h
  obtain ⟨L,f',d',E,he,hE⟩ := arcSlackShift_faithful u hy hx g
  have hj := arcSlackShift_join hD hE
  have hs (i : τ) : State (D i ⊗ₖ E i) :=
    ⟨(hd i).1.kronecker (he i).1,by rw [trace_kronecker,(hd i).2,(he i).2,one_mul]⟩
  exact arcRootShifted_fixed u hx hy hs hj.1 hj.2

theorem arcSlackShift_cancel (u : τ) (hx : ∀ i, State (X i)) (hy : ∀ i, State (Y i))
    {q p n : ℕ} (hn : 0 < n) (h : indexCovered X Y (q*n) (p*n))
    (g : indexCovered Y X (p*n) (q*n)) :
    plainBlocks X Y q p ∧ plainBlocks Y X p q := by
  have e := arcSlackShift_covered u hx hy h g
  exact arcSlackShift_plain u hx hy hn e.1 e.2

theorem arcSlackShift_gcd (u : τ) (hx : ∀ i, State (X i)) (hy : ∀ i, State (Y i))
    {q p : ℕ} (h : indexCovered X Y q p) (g : indexCovered Y X p q) :
    let d := Nat.gcd q p
    plainBlocks X Y (q/d) (p/d) ∧ plainBlocks Y X (p/d) (q/d) := by
  by_cases hn : 0 < Nat.gcd q p
  · apply arcSlackShift_cancel u hx hy hn
    · rwa [Nat.div_mul_cancel (Nat.gcd_dvd_left q p),Nat.div_mul_cancel (Nat.gcd_dvd_right q p)]
    · rwa [Nat.div_mul_cancel (Nat.gcd_dvd_left q p),Nat.div_mul_cancel (Nat.gcd_dvd_right q p)]
  have hz := Nat.eq_zero_of_not_pos hn
  have hq := Nat.gcd_dvd_left q p
  have hp := Nat.gcd_dvd_right q p
  rw [hz,zero_dvd_iff] at hq hp
  subst q p
  exact arcSlackShift_covered u hx hy h g

end QuantumCommon
