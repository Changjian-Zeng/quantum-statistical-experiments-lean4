import QuantumCommon.ArcData
import QuantumCommon.ArcRootPath
import QuantumCommon.ArcRootLift

/-! The strict gap and the mutual single-copy criterion for arbitrary finite families. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Consumer
open scoped ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1600000

theorem arcQubit_separated (V : Rows) (hv : ∀ i, State (V i)) (ho : Oriented V) :
    Separated V (reflected V) ∨ Separated (reflected V) V := by
  have h := arcRoot (indexRelative_pos (hv 0).1 (hv 1).1)
    (indexRelative_pos (hv 0).1 (hv 2).1) (arcNotScalar (hv 0).1 ho)
  obtain ⟨a,C,f,g⟩ := arcPaired hv h
  have e : (V 0 * (C - (arcMode V)ᴴ * arcMode V)).trace.re ≠
      ((V 0)ᵀ * (Cᵀ - (arcMode V)ᵀᴴ * (arcMode V)ᵀ)).trace.re :=
    indexDegree_log_real_separation (hv 0) (hv 1).1 (hv 2).1 ho C
  rcases lt_or_gt_of_ne e with hlt | hgt
  · exact Or.inr (arcScores_strict g f hlt)
  · exact Or.inl (arcScores_strict f g hgt)

theorem arcQubit_rigidity : Rigidity :=
  rigidity_of_circle arcQubit_separated

/-- The same integer works across all lengths and all allowed auxiliaries. -/
theorem arcQubit_gap (V : Rows) (hv : ∀ i, State (V i)) (ho : Oriented V) :
    ∃ k : ℕ, 0 < k ∧ ∀ n m, indexCovered V (reflected V) n m → n + k*m ≤ k*n :=
  (integerGap V).mp (rigidity_gap_iff.mp arcQubit_rigidity V hv ho)

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J} {F G : ℕ → ℕ → Prop} {r : ℝ}

theorem arcRankTwo_iff [Fintype τ] (i j : τ)
    (hx : ∀ k, IsQuantumState (X k)) (hy : ∀ k, IsQuantumState (Y k))
    (hs : ∀ k a, supportedIn (X k) (X a)) (ht : ∀ k a, supportedIn (Y k) (Y a))
    (hI : (X i).rank ≤ 2) (hJ : (Y i).rank ≤ 2) (hne : X i ≠ X j) (hr : 0 < r)
    (hf : IndexPolicy X Y F) (hg : IndexPolicy Y X G) :
    (IsLUB (eventualRates F) r ∧ IsLUB (eventualRates G) (1/r)) ↔
      r = 1 ∧ Exact X Y ∧ Exact Y X :=
  arcRootLift arcQubit_rigidity i j hx hy hs ht hI hJ hne hr hf hg

end QuantumCommon
