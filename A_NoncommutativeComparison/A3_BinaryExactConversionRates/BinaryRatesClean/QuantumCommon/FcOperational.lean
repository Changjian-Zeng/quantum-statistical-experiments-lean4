import QuantumCommon.FcUpper
import QuantumCommon.FcPowFiniteBlock
import QuantumCommon.FcOneEmpty
import QuantumCommon.FcFlagLimit

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Set Filter Topology Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G U V : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {Z : Fin 2 → Sq U}
  {p r : Fin 2 → ℝ} {s t : ℝ} {J : Finset (Fin 2)} {n k : ℕ}

theorem fcPositiveBlock (h : FcAtLeastOne X Y) :
    ∃ n m : ℕ, 0 < m ∧ plainBlocks X Y n m := by
  obtain ⟨N,hN⟩ := h (1/2) (by norm_num) (by norm_num)
  refine ⟨N+2,_,?_,hN _ (Nat.le_add_right N 2)⟩
  apply Nat.floor_pos.mpr
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) N]

/-- Strict source inclusion. The target condition cannot be dropped when
    real infima are used for the limiting value. -/
theorem fcRate_single (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hs : LinearMap.range (X 1).mulVecLin < LinearMap.range (X 0).mulVecLin) :
    FcAtLeastOne X Y ↔
      LinearMap.range (Y 1).mulVecLin ≤ LinearMap.range (Y 0).mulVecLin ∧
      fcLimit X Y {1} = 0 := by
  have hm := fcSample_one hx hs
  constructor
  · intro h
    obtain ⟨n,m,hp,hg⟩ := fcPositiveBlock h
    have hr := (fcAt_block_one_iff hx hy hs.le n hp).mp ⟨0,
      (fcZero (fcBlock_state hx n) (fcBlock_state hy m)).mpr hg⟩
    exact ⟨hr,(fcRate_iff hx hy (fcAt_one_of_range hx hy hr) hm).mp h⟩
  · rintro ⟨hr,hc⟩
    exact (fcRate_iff hx hy (fcAt_one_of_range hx hy hr) hm).mpr hc

theorem fcRate_incomparable (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (h₀ : ¬ LinearMap.range (X 0).mulVecLin ≤ LinearMap.range (X 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (X 1).mulVecLin ≤ LinearMap.range (X 0).mulVecLin)
    (hs : SharedRange (X 0) (X 1)) :
    FcAtLeastOne X Y ↔ SharedRange (Y 0) (Y 1) ∧ fcLimit X Y ∅ = 0 := by
  have hm := fcSample_empty hx h₀ h₁ hs
  constructor
  · intro h
    obtain ⟨n,m,hp,hg⟩ := fcPositiveBlock h
    have hr := (fcAt_block_empty_iff hx hy hs n hp).mp ⟨0,
      (fcZero (fcBlock_state hx n) (fcBlock_state hy m)).mpr hg⟩
    exact ⟨hr,(fcRate_iff hx hy (fcAt_empty_of_shared hx hy hr) hm).mp h⟩
  · rintro ⟨hr,hc⟩
    exact (fcRate_iff hx hy (fcAt_empty_of_shared hx hy hr) hm).mpr hc

end QuantumCommon
