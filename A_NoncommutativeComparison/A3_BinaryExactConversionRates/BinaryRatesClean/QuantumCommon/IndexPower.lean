import QuantumCommon.IndexCommutation
import QuantumCommon.IndexRational
import QuantumCommon.IndexEntireFrameBlocks

/-! One pair fixes the same integer powers for every row through the anchor. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J}
    {F G : ℕ → ℕ → Prop} {r : ℝ} {i : τ}
    {l : List (τ × Set.Icc (0:ℝ) 1)} {M : Sq I} {N : Sq J}

theorem indexPower_align {a b : ℝ} (hb : 0 ≤ b) {p q : ℕ} (hq : 0 < q)
    (he : r = (p:ℝ) / q) (h : a = b ^ r) : a ^ q = b ^ p := by
  rw [h, ← Real.rpow_mul_natCast hb, he, div_mul_cancel₀ _ (by positivity), Real.rpow_natCast]

theorem indexProfile_power (i : τ) (hx : ∀ k, IsQuantumState (X k))
    (hy : ∀ k, IsQuantumState (Y k)) (hr : 0 < r)
    (hf : ∀ k l, F k l → witnessBlocks i X Y k l)
    (hg : ∀ k l, G k l → witnessBlocks i Y X k l)
    (hl : IsLUB (eventualRates F) r) (hk : IsLUB (eventualRates G) (1/r))
    {p q : ℕ} (hq : 0 < q) (he : r = (p:ℝ) / q) (j : τ) :
    ∀ t ∈ Set.Icc (0:ℝ) 1, commonProfile (X i) (X j) t ^ q =
      commonProfile (Y i) (Y j) t ^ p := fun t ht =>
  indexPower_align (profile_nn (hy i).1 (hy j).1 t ht) hq he
    (indexOrder_profile_power i j hx hy hr hf hg hl hk ht)

omit [DecidableEq I] in
theorem indexState_quantum (hx : ∀ k, State (X k)) :
    ∀ k, IsQuantumState (X k) := fun k => ⟨(hx k).1.posSemidef,(hx k).2⟩

/-- Isolated two-row exchanges under the star policy. The channels returned
for different j need not agree on all other rows. -/
theorem indexRate_pairs (i j : τ) (hx : ∀ k, State (X k)) (hy : ∀ k, State (Y k))
    (hne : X i ≠ X j) (hr : 0 < r)
    (hf : ∀ k l, F k l → witnessBlocks i X Y k l)
    (hg : ∀ k l, G k l → witnessBlocks i Y X k l)
    (hl : IsLUB (eventualRates F) r) (hk : IsLUB (eventualRates G) (1/r)) :
    ∃ p q : ℕ, Nat.Coprime p q ∧ r = (p:ℝ) / q ∧
      0 < p ∧ p < Fintype.card I ∧ 0 < q ∧ q < Fintype.card J ∧
      ∀ k, (Commute (X i) (X k) ∨ Commute (Y i) (Y k)) →
        plainBlocks (binaryRows (X i) (X k)) (binaryRows (Y i) (Y k)) q p ∧
        plainBlocks (binaryRows (Y i) (Y k)) (binaryRows (X i) (X k)) p q := by
  have hX := indexState_quantum hx
  have hY := indexState_quantum hy
  obtain ⟨p,q,hc,he,hp,hp',hq,hq'⟩ := indexRate_coprime i j hX hY
    (hx i).1 (hx j).1 (hy i).1 (hy j).1 hne hr hf hg hl hk
  refine ⟨p,q,hc,he,hp,hp',hq,hq',fun k h => ?_⟩
  have hiff := indexRate_commute i k hX hY (hx i).1 (hx k).1 (hy i).1 (hy k).1 hr hf hg hl hk
  have ha := h.elim id hiff.mpr
  have hb := hiff.mp ha
  have e := indexProfile_power i hX hY hr hf hg hl hk hq he k
  exact ⟨index_commuting_blocks (hx i) (hx k) (hy i) (hy k) ha hb e,
    index_commuting_blocks (hy i) (hy k) (hx i) (hx k) hb ha (fun t ht => (e t ht).symm)⟩

end QuantumCommon
