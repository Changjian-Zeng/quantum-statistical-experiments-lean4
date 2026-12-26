import QuantumCommon.IndexQubit
import QuantumCommon.IndexDegreeRank

/-! The single-copy criterion uses two interior samples and one quadratic score. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 320000

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J}
    {F G : ℕ → ℕ → Prop} {r : ℝ} {i : τ}
    {l : List (τ × Set.Icc (0:ℝ) 1)} {M : Sq I} {N : Sq J}

theorem indexExact_one (h : Exact X Y) : plainBlocks X Y 1 1 :=
  mean_plain_transport h (show plainBlocks Y Y 1 1 from exact_id _) (exact_id Y)

theorem indexExact_lubs (i j : τ) (hx : ∀ k, IsQuantumState (X k))
    (hy : ∀ k, IsQuantumState (Y k)) (hs : ∀ k, supportedIn (X k) (X i))
    (hne : X i ≠ X j) (hf : BetweenBlocks i X Y F) (hg : BetweenBlocks i Y X G)
    (h : Exact X Y) (g : Exact Y X) :
    IsLUB (eventualRates F) 1 ∧ IsLUB (eventualRates G) 1 := by
  simpa using mean_exchange_lubs i j hx hy hs (Ne.symm hne) Nat.one_pos Nat.one_pos
    (indexExact_one h) (indexExact_one g) hf hg

theorem indexScore_equal (i j : τ) (hx : ∀ k, IsQuantumState (X k))
    (hy : ∀ k, IsQuantumState (Y k)) (hs : ∀ k, supportedIn (X k) (X i))
    (ht : ∀ k, supportedIn (Y k) (Y i))
    (hf : ∀ k l, F k l → witnessBlocks i X Y k l)
    (hg : ∀ k l, G k l → witnessBlocks i Y X k l)
    (hl : IsLUB (eventualRates F) 1) (hk : IsLUB (eventualRates G) (1/(1:ℝ))) :
    meanPair (X i) (X j) (X j) = meanPair (Y i) (Y j) (Y j) := by
  apply (indexLog_eq_iff (zero_lt_one.trans_le (mean_dominant_score i j hx hs).1)
    (zero_lt_one.trans_le (mean_dominant_score i j hy ht).1)).mp
  simpa using mean_reciprocal_scores i j hx hy hs ht hf hg zero_lt_one hl hk

theorem indexRate_identifies (i j : τ) (hx : ∀ k, IsQuantumState (X k))
    (hy : ∀ k, IsQuantumState (Y k)) (hs : ∀ k, supportedIn (X k) (X i))
    (ht : ∀ k, supportedIn (Y k) (Y i)) (hr : 0 < r)
    (hf : ∀ k l, F k l → witnessBlocks i X Y k l)
    (hg : ∀ k l, G k l → witnessBlocks i Y X k l)
    (hl : IsLUB (eventualRates F) r) (hk : IsLUB (eventualRates G) (1/r)) :
    X i = X j ↔ Y i = Y j := by
  obtain ⟨a,e⟩ := mean_dominant_score i j hx hs
  obtain ⟨b,f⟩ := mean_dominant_score i j hy ht
  have he := indexLog_eq_iff (zero_lt_one.trans_le a) zero_lt_one
  have hf' := indexLog_eq_iff (zero_lt_one.trans_le b) zero_lt_one
  rw [eq_comm, ← e, ← he, mean_reciprocal_scores i j hx hy hs ht hf hg hr hl hk,
    Real.log_one, mul_eq_zero, or_iff_right hr.ne', ← Real.log_one, hf', f, eq_comm]

theorem indexExact_rows (i j : τ) (hx : ∀ k, IsQuantumState (X k))
    (hy : ∀ k, IsQuantumState (Y k)) (ha : (X i).PosDef) (h : Exact X Y) :
    (∀ s ∈ Set.Icc (0:ℝ) 1, commonProfile (X i) (X j) s ≤ commonProfile (Y i) (Y j) s) ∧
    meanPair (Y i) (Y j) (Y j) ≤ meanPair (X i) (X j) (X j) := by
  have u : witnessBlocks i X Y 1 1 := Or.inl (indexExact_one h)
  constructor
  · intro s hs
    simpa only [pow_one] using overlap_profile_order_all (hx i) (hx j) (hy i) (hy j)
      (indexOrder_overlap i j u) s hs
  · simpa only [pow_one] using mean_dominant_bound i j hx hy (fun k => indexDominated ha (hx k)) u

variable {A B C D : Sq (Fin 2)}

theorem indexExact_readings (ha : State A) (hb : State B) (hc : State C) (hd : State D)
    (h : Exact (binaryRows A B) (binaryRows C D)) :
    (∀ s ∈ Set.Icc (0:ℝ) 1, commonProfile A B s ≤ commonProfile C D s) ∧
    meanPair C D D ≤ meanPair A B B := by
  have hx : ∀ k, IsQuantumState (binaryRows A B k) := by
    intro k
    fin_cases k
    · exact ⟨ha.1.posSemidef,ha.2⟩
    · exact ⟨hb.1.posSemidef,hb.2⟩
  have hy : ∀ k, IsQuantumState (binaryRows C D k) := by
    intro k
    fin_cases k
    · exact ⟨hc.1.posSemidef,hc.2⟩
    · exact ⟨hd.1.posSemidef,hd.2⟩
  have a : (binaryRows A B 0).PosDef := ha.1
  have e := indexExact_rows 0 1 hx hy a h
  simpa [binaryRows] using e

theorem indexQubit_iff (ha : State A) (hb : State B) (hc : State C) (hd : State D) :
    (Exact (binaryRows A B) (binaryRows C D) ∧ Exact (binaryRows C D) (binaryRows A B)) ↔
    commonProfile A B (1/3) = commonProfile C D (1/3) ∧
    commonProfile A B (2/3) = commonProfile C D (2/3) ∧ meanPair A B B = meanPair C D D := by
  refine ⟨fun h => ?_, fun h => indexQubit_exact ha hb hc hd h.1 h.2.1 h.2.2⟩
  obtain ⟨f,g⟩ := indexExact_readings ha hb hc hd h.1
  obtain ⟨a,b⟩ := indexExact_readings hc hd ha hb h.2
  have e := fun t ht => le_antisymm (f t ht) (a t ht)
  exact ⟨e _ (by constructor <;> norm_num),e _ (by constructor <;> norm_num),le_antisymm b g⟩

end QuantumCommon
