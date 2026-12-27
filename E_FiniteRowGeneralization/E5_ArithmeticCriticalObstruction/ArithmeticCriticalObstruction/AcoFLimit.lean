import AcoFSlope

namespace ArithmeticCriticalObstruction
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

open Filter Topology CatalystCenterPetz

variable {ι I J : Type} [Fintype ι] [Nonempty ι] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {α : Type} {l : Filter α}

theorem f_limit_rate [Nonempty I] [Nonempty J]
    {X : ι → Sq I} {Y : ι → Sq J} {A : α → ι → Sq I} {B : α → ι → Sq J}
    (hx : ∀ i, IsFaithfulState (X i)) (hi : Function.Injective X)
    (hy : ∀ i, IsFaithfulState (Y i))
    (ha : ∀ i, Tendsto (fun z => A z i) l (𝓝 (X i)))
    (hb : Tendsto B l (𝓝 Y))
    (hs : ∃ᶠ z in l, (∀ i, IsQuantumState (A z i)) ∧ (∀ i, IsQuantumState (B z i)) ∧
      ∃ n : ℕ, 0 < n ∧ plainBlocks (A z) (B z) n n) :
    1 ≤ asymptoticRateOf (plainBlocks X Y) := by
  rw [rate_eq_blocks (plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2))]
  let S := blockSlopes (plainBlocks X Y)
  let a := sSup (ENNReal.ofReal '' S)
  by_contra! h
  have ht : a ≠ ⊤ := (h.trans ENNReal.one_lt_top).ne
  have hu : a.toReal ∈ upperBounds S := by
    intro r hr
    exact (ENNReal.ofReal_le_iff_le_toReal ht).mp
      (le_sSup (Set.mem_image_of_mem ENNReal.ofReal hr))
  have he : a.toReal < 1 := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal ht ENNReal.one_ne_top).mpr h
  let r := (1+a.toReal)/2
  have hg : a.toReal < r := by unfold r; linarith
  have hr : r < 1 := by unfold r; linarith
  exact hg.not_ge (f_slope hx hi hy ha hb hs (ENNReal.toReal_nonneg.trans hg.le) hr _ hu)

theorem f_continuous_rate [Nonempty I] [Nonempty J] [TopologicalSpace α]
    (A : α → ι → Sq I) (B : α → ι → Sq J) (x : α)
    (hx : ∀ i, IsFaithfulState (A x i)) (hi : Function.Injective (A x))
    (hy : ∀ i, IsFaithfulState (B x i)) (ha : ContinuousAt A x) (hb : ContinuousAt B x)
    (hs : ∃ᶠ z in 𝓝 x, (∀ i, IsQuantumState (A z i)) ∧ (∀ i, IsQuantumState (B z i)) ∧
      ∃ n : ℕ, 0 < n ∧ plainBlocks (A z) (B z) n n) :
    1 ≤ asymptoticRateOf (plainBlocks (A x) (B x)) :=
  f_limit_rate hx hi hy (tendsto_pi_nhds.mp ha.tendsto) hb.tendsto hs

end ArithmeticCriticalObstruction
