import QuantumCommon.WinLimitCore

/-! One sufficiently large finite witness is enough. Its environment size,
window, and initialization length remain fixed during repetition. -/

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter
set_option maxHeartbeats 1200000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {q r : ℝ} {a b : ℕ} {C e : ℕ → ℝ}

theorem winLimit_select (hq : 0 < q) (hu : q < 1) (ha : 0 < a) (hr : 0 < r)
    (hc : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ L : ℕ in atTop,
      Real.log (C L) ≤ L * ((-Real.log q) * (b/r-a)-ε))
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop, Real.log (e L) ≤ L*ε)
    (N : ℕ)
    (h : ∃ᶠ L : ℕ in atTop, ∃ c : ℝ, c ≤ 16*C L*e L ∧
      ∃ K, Nonempty (BinWitness X Y (a*L) (b*L) K c)) :
    ∃ L ≥ N, ∃ K c, Nonempty (BinWitness X Y (a*L) (b*L) K c) ∧
      0 < a*L + binFlagCount c q ∧ r < (↑(b*L) : ℝ) / ↑(a*L + binFlagCount c q) := by
  obtain ⟨L,⟨c,hm,K,⟨w⟩⟩,hN,hl⟩ :=
    (h.and_eventually ((eventually_ge_atTop N).and (winLimit hq hu ha hr hc he))).exists
  exact ⟨L,hN,K,c,⟨w⟩,hl c w.scale hm⟩

theorem winLimit_rate (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hq : 0 < binFailure X) (hu : binFailure X < 1) (ha : 0 < a) (hr : 0 < r)
    (hc : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ L : ℕ in atTop,
      Real.log (C L) ≤ L * ((-Real.log (binFailure X)) * (b/r-a)-ε))
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop, Real.log (e L) ≤ L*ε)
    (h : ∃ᶠ L : ℕ in atTop, ∃ c : ℝ, c ≤ 16*C L*e L ∧
      ∃ K, Nonempty (BinWitness X Y (a*L) (b*L) K c)) :
    EventuallyFloor (plainBlocks X Y) r := by
  obtain ⟨L,_,K,c,⟨w⟩,hd,hl⟩ := winLimit_select hq hu ha hr hc he 1 h
  have ht := binWitness_delivery hx hy hu w
  unfold BinOutput at ht
  exact ht.rate hd r hr.le hl

end QuantumCommon
