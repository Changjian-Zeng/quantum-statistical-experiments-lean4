import QuantumCommon.FcPowFiniteRays
import QuantumCommon.FcTensor

/-! Support criteria for unequal powers, including an empty source word. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder
set_option maxHeartbeats 1800000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {J : Finset (Fin 2)}

variable {n m : ℕ}

theorem fcBlock_discard_one (hy : ∀ i, IsQuantumState (Y i)) (hm : 0 < m) :
    Exact (fcBlock Y m) Y := by
  have h : Exact (fcBlock Y m) (fcBlock Y 1) :=
    discard_power Y (fun i => (hy i).2) hm
  rw [fcOneWord] at h
  exact (common_relabel_iff (Equiv.refl _) (Equiv.funUnique (Fin 1) G)
    (fcBlock Y m) Y).mpr h

theorem fcAt_block_empty_iff (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (hs : SharedRange (X 0) (X 1))
    (n : ℕ) (hm : 0 < m) :
    (∃ t, FcAt (fcBlock X n) (fcBlock Y m) ∅ t) ↔ SharedRange (Y 0) (Y 1) := by
  constructor
  · rintro ⟨_,h⟩
    exact fcAt_shared_target (fcBlock_state hx n) hy
      (shared_grouping (hx 0).1 (hx 1).1 hs n)
      (fcAt_transport (exact_id _) (fcBlock_discard_one hy hm) h)
  · intro h
    exact fcAt_empty_of_shared (fcBlock_state hx n) (fcBlock_state hy m)
      (shared_grouping (hy 0).1 (hy 1).1 h m)

theorem fcAt_block_one_iff (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i))
    (hs : LinearMap.range (X 1).mulVecLin ≤ LinearMap.range (X 0).mulVecLin)
    (n : ℕ) (hm : 0 < m) :
    (∃ t, FcAt (fcBlock X n) (fcBlock Y m) {1} t) ↔
      LinearMap.range (Y 1).mulVecLin ≤ LinearMap.range (Y 0).mulVecLin := by
  constructor
  · rintro ⟨_,h⟩
    exact (fcAt_one_iff_of_range (fcBlock_state hx n) hy (tensor_range_mono hs n)).mp
      ⟨_,fcAt_transport (exact_id _) (fcBlock_discard_one hy hm) h⟩
  · intro h
    exact fcAt_one_of_range (fcBlock_state hx n) (fcBlock_state hy m) (tensor_range_mono h m)

theorem fcRayOutput_all_powers (n : ℕ) (hm : 0 < m) (J : Finset (Fin 2)) (t : ℝ) :
    ¬ FcAt (fcBlock fcSameInput n) (fcBlock fcRayOutput m) J t := by
  intro h
  exact fcRayOutput_disjoint (fcAt_shared_target (fcBlock_state fcSameInput_state n)
    fcRayOutput_state (shared_grouping (fcSameInput_state 0).1 (fcSameInput_state 1).1
      fcSameInput_shared n)
    (fcAt_transport (exact_id _) (fcBlock_discard_one fcRayOutput_state hm) h))

theorem fcRayOutput_no_flagged_block (n : ℕ) (hm : 0 < m) (J : Finset (Fin 2))
    {s : ℝ} (hs : 0 ≤ s) :
    ¬ plainBlocks (fcRows fcSameInput (fcMass J s)) fcRayOutput n m :=
  fun h => fcRayOutput_all_powers n hm J _
    ((fcRows_power_iff fcSameInput_state (fcBlock_state fcRayOutput_state m) hs n).mp h)

end QuantumCommon
