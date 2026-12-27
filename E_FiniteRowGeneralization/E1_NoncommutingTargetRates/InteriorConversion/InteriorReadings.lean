import AnchorRate

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Topology CatalystCenterPetz
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

variable {ι I J : Type} [Fintype ι] [Nonempty ι] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Nonempty J]
    {X : ι → Sq I} {Y : ι → Sq J} {τ : Sq I} {σ : Sq J}

/-- For arbitrary tests on the faithful experiments one must keep the order
of the two quantifiers and take a uniform strict gap over the tests. -/
theorem neighborhood_tests {K : Type*} (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hτ : IsFaithfulState τ) (hσ : IsFaithfulState σ)
    (x y : Set.Ioo (0:ℝ) 1 → K → ℝ≥0∞)
    (hr : ∀ t b : Set.Ioo (0:ℝ) 1, ∀ a : ℝ≥0∞,
      a ≤ asymptoticRateOf (plainBlocks (mixedRows X τ t) (mixedRows Y σ b)) ↔
      ∀ k, a * y b k ≤ x t k) :
    WeakApprox X Y ↔ ∀ b, ∃ t, ∃ c : ℝ≥0∞, 1 < c ∧ ∀ k, c * y b k ≤ x t k := by
  rw [weak_iff_steps hx hy hτ hσ]
  refine forall_congr' fun b => exists_congr fun t => ?_
  have h1 i := (mixedRows_faithful hx hτ t.2 i).isQuantumState
  have h2 i := (mixedRows_faithful hy hσ b.2 i).isQuantumState
  rw [← strict_gain_one_step h1 h2,strict_gain_rate h1 h2]
  exact ⟨fun p => ⟨_,p,(hr t b _).mp le_rfl⟩,fun ⟨c,hc,h⟩ => hc.trans_le ((hr t b c).mpr h)⟩

/-- Interchanging a supremum and a family of tests requires extra hypotheses.
Here the index is compact, the evaluations are continuous, and the source
family is directed and eventually positive at each point. -/
theorem compact_neighborhood_rate {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hτ : IsFaithfulState τ) (hσ : IsFaithfulState σ)
    (x y : Set.Ioo (0:ℝ) 1 → K → ℝ≥0∞)
    (cx : ∀ e, Continuous (x e)) (cy : ∀ d, Continuous (y d))
    (dir : Directed (· ≤ ·) x) (pos : ∀ k, ∃ e, 0 < x e k) (fin : ∀ d k, y d k ≠ ⊤)
    (hr : ∀ t b : Set.Ioo (0:ℝ) 1, ∀ a : ℝ≥0∞,
      a ≤ asymptoticRateOf (plainBlocks (mixedRows X τ t) (mixedRows Y σ b)) ↔
      ∀ k, a * y b k ≤ x t k) (a : ℝ≥0∞) :
    a ≤ freeRate X Y ↔ ∀ k, a * (⨆ b, y b k) ≤ ⨆ t, x t k := by
  let _ : Nonempty (Set.Ioo (0:ℝ) 1) := ⟨⟨1/2,by constructor <;> norm_num⟩⟩
  rw [free_rate_interior hx hy hτ hσ]
  exact StateMixtures.limit_comparison x y cx cy dir pos fin _ hr a

end QuantumCommon
