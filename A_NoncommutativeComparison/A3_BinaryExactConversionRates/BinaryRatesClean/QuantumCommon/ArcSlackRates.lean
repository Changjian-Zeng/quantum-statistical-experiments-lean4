import QuantumCommon.ArcSlackRate
import QuantumCommon.ArcScores

/-! Transfer from a common path on two experiments to the logarithmic
coefficients at reciprocal rate suprema. The two policies are independent. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory Filter Topology

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {V : Fin 3 → Sq ι} {W : Fin 3 → Sq κ} {x y h k r : ℝ}
    {F G : ℕ → ℕ → Prop}

theorem arcSlackRates_bound (hx : ∀ i, IsQuantumState (V i))
    (hy : ∀ i, IsQuantumState (W i)) (ha : ArcScores V x h) (hb : ArcScores W y k)
    (hr : 0 < r) (hf : ∀ n m, F n m → indexCovered V W n m)
    (hl : IsLUB (eventualRates F) r) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 1+t*x+t^2*(h-δ) ≤ (1+t*y+t^2*(k+δ)) ^ r := by
  filter_upwards [arcScores_joint ha hb hd] with t ht
  obtain ⟨L,U,P,Q,hc,he,hg⟩ := ht
  rw [← he,← hg]
  exact Consumer.circleLimit hx hy hc hf hr hl

theorem arcSlackRates_side (hx : ∀ i, IsQuantumState (V i))
    (hy : ∀ i, IsQuantumState (W i)) (ha : ArcScores V x h) (hb : ArcScores W y k)
    (hr : 0 < r) (hf : ∀ n m, F n m → indexCovered V W n m)
    (hl : IsLUB (eventualRates F) r) :
    x ≤ r*y ∧ (x = r*y → h-x^2/2 ≤ r*(k-y^2/2)) :=
  arcSlackRate_side (arcSlackRates_bound hx hy ha hb hr hf hl)

theorem arcSlackRates (hx : ∀ i, IsQuantumState (V i))
    (hy : ∀ i, IsQuantumState (W i)) (ha : ArcScores V x h) (hb : ArcScores W y k)
    (hr : 0 < r) (hf : ∀ n m, F n m → indexCovered V W n m)
    (hg : ∀ n m, G n m → indexCovered W V n m)
    (hl : IsLUB (eventualRates F) r) (hk : IsLUB (eventualRates G) (1/r)) :
    x = r*y ∧ h-x^2/2 = r*(k-y^2/2) :=
  arcSlackRate hr fun δ hd => (arcSlackRates_bound hx hy ha hb hr hf hl δ hd).and
    (arcSlackRates_bound hy hx hb ha (one_div_pos.mpr hr) hg hk δ hd)

end QuantumCommon
