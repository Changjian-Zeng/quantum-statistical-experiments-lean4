import QuantumCommon.MeanAnchor

/-! A uniform converse from one row. If a realized block cannot be
reversed, one label gives a strict logarithmic bound for every reverse
slope, even with a different returned auxiliary at each length. -/
namespace QuantumCommon
open QCert Matrix Real BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1600000
variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J} {n m : ℕ}

theorem mean_strict_ratio {a b : ℝ} {F : ℕ → ℕ → Prop}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hm : 0 < m)
    (e : b^m < a^n) (hf : ∀ i j, F i j → a^j ≤ b^i) :
    1 < a ∧ log b / log a < (n:ℝ)/m ∧
    log b / log a ∈ upperBounds (blockSlopes F) ∧
    log b / log a ∈ upperBounds (eventualRates F) := by
  have h : 1 < a := by
    rcases ha.eq_or_lt with h|h
    · rw [← h,one_pow] at e
      exact False.elim ((one_le_pow₀ hb).not_gt e)
    exact h
  refine ⟨h,?_,?_,mean_log_upper h hf⟩
  · have g := log_lt_log (pow_pos (zero_lt_one.trans_le hb) m) e
    rw [log_pow,log_pow] at g
    rw [div_lt_div_iff₀ (log_pos h) (by exact_mod_cast hm : 0 < (m:ℝ))]
    linarith only [g]
  · rintro _ ⟨i,j,hi,h',rfl⟩
    have g := log_le_log (pow_pos (zero_lt_one.trans h) j) (hf i j h')
    rw [log_pow,log_pow] at g
    rw [div_le_div_iff₀ (by exact_mod_cast hi : 0 < (i:ℝ)) (log_pos h)]
    linarith only [g]

theorem mean_anchor_gap (i : τ)
    (hr : (X i).PosDef) (hs : (Y i).PosDef) (hx : ∀ j, IsQuantumState (X j))
    (hy : ∀ j, IsQuantumState (Y j)) (hm : 0 < m)
    (h : plainBlocks X Y n m) (hn : ¬ plainBlocks Y X m n) :
    ∃ j, let a := meanPair (X i) (X j) (X j)
         let b := meanPair (Y i) (Y j) (Y j)
         1 < a ∧ log b / log a < (n:ℝ)/m ∧
         log b / log a ∈ upperBounds (blockSlopes (anchorBlocks i Y X)) ∧
         log b / log a ∈ upperBounds (eventualRates (anchorBlocks i Y X)) := by
  have H := mt (mean_anchor_equal i hr hs hx hy h) hn
  obtain ⟨j,hj⟩ := not_forall.mp H
  have g := mean_metric_plain i j hr hs (hx j).1 (hy j).1 h
  exact ⟨j,mean_strict_ratio (mean_pair_state hr (hx i).2 (hx j))
    (mean_pair_state hs (hy i).2 (hy j)) hm (lt_of_le_of_ne g hj)
    (fun _ _ hh => mean_anchor_bound i j hs hr (hy j).1 (hx j).1 hh)⟩

theorem mean_anchor_iff (i : τ)
    (hr : (X i).PosDef) (hs : (Y i).PosDef) (hx : ∀ j, IsQuantumState (X j))
    (hy : ∀ j, IsQuantumState (Y j)) (hm : 0 < m)
    (h : plainBlocks X Y n m) :
    plainBlocks Y X m n ↔
      ∀ z ∈ upperBounds (eventualRates (anchorBlocks i Y X)), (n:ℝ)/m ≤ z := by
  constructor
  · intro g z hz
    have hh : z ∈ upperBounds (eventualRates (plainBlocks Y X)) :=
      fun _ h' => hz ⟨h'.1,by
        obtain ⟨N,hN⟩ := h'.2
        exact ⟨N,fun k hk => Or.inl (hN k hk)⟩⟩
    rw [← block_upper_eq (plain_stable Y X (fun j => (hy j).2) (fun j => (hx j).2))] at hh
    exact hh ⟨m,n,hm,g,rfl⟩
  · exact mean_anchor_reverse i hr hs hx hy hm h (fun _ _ hh => hh)

end QuantumCommon