import LimitNonnegative

noncomputable section
namespace ArcOrder
open Matrix QuantumCommon QCert BlockDiagMemory Filter

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G}

theorem anchor_dense (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (h : LinearMap.range (Z 0).mulVecLin < LinearMap.range (Z 1).mulVecLin)
    (t : HasAnchor B) {R : ℝ} :
    StrictAt Z B R ↔ ∀ a b : ℕ, 0 < a → 0 < b → (b : ℝ) / a < R →
      anchorLimit Z B a b = 0 := by
  constructor
  · intro p a b ha hb lt
    exact ((anchor_cost hz hy h ha hb).mp (fun r hr l => p r hr (l.trans lt))).2
  · intro p r hr lt
    obtain ⟨a, b, ha, hb, lo, hi⟩ := JointGrid.rate_pair hr lt
    have pa : 0 < (a : ℝ) := Nat.cast_pos.mpr ha
    have z := p a b ha hb ((div_lt_iff₀ pa).mpr hi)
    exact (anchor_cost hz hy h ha hb).mpr ⟨t, z⟩ r hr ((lt_div_iff₀ pa).mpr lo)

theorem anchor_all (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (h : LinearMap.range (Z 0).mulVecLin < LinearMap.range (Z 1).mulVecLin)
    (t : HasAnchor B) {R : ℝ} :
    StrictAt Z B R ↔ ∀ a b : ℕ, 0 < a → 0 < b → (b : ℝ) / a < R →
      ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 0 < k ∧
        FcAt (fcBlock (swapPair (fcBlock Z a)) k) (fcBlock (swapPair (fcBlock B b)) k)
          {1} (ε * k) := by
  rw [anchor_dense hz hy h t]
  exact ⟨fun p a b ha hb lt => (anchor_witness hz hy h t ha hb).mp (p a b ha hb lt),
    fun p a b ha hb lt => (anchor_witness hz hy h t ha hb).mpr (p a b ha hb lt)⟩

theorem anchor_all_eventually (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (h : LinearMap.range (Z 0).mulVecLin < LinearMap.range (Z 1).mulVecLin)
    (t : HasAnchor B) {R : ℝ} :
    StrictAt Z B R ↔ ∀ a b : ℕ, 0 < a → 0 < b → (b : ℝ) / a < R →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
        FcAt (fcBlock (swapPair (fcBlock Z a)) k) (fcBlock (swapPair (fcBlock B b)) k)
          {1} (ε * k) := by
  rw [anchor_dense hz hy h t]
  exact ⟨fun p a b ha hb lt => (anchor_eventually hz hy t a b).mp (p a b ha hb lt),
    fun p a b ha hb lt => (anchor_eventually hz hy t a b).mpr (p a b ha hb lt)⟩

end ArcOrder
#print axioms ArcOrder.anchor_dense
#print axioms ArcOrder.anchor_all
#print axioms ArcOrder.anchor_all_eventually
