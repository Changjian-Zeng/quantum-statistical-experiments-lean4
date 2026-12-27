import OuterComparison.OuterBlocks
import OuterComparison.OuterPure
import OuterComparison.OuterSlice
import OuterComparison.OrderCutPair

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 1300000
variable {I J H τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype H] [DecidableEq H] {X : τ → Sq I} {Y Z : τ → Sq J} {K : τ → Sq H}
    {P : Sq I} {Q : Sq J} {o : τ} {D : Sq J}

def OuterPairs (X : τ → Sq I) (Y : τ → Sq J) (o : τ) : Prop :=
  ∀ i, ∃ T : CPTPMap I J, T.apply (X o) = Y o ∧ T.apply (X i) = Y i

theorem outer_binary_necessary (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (p : Y o * Y o = Y o) (h : OuterNested X o Y) :
    OuterPairs X Y o := by
  obtain ⟨H,f,d,K,hk,hs,t⟩ := h
  intro i
  obtain ⟨T,b,e⟩ := outer_slice hx hy hk t i
  have h0 : IsQuantumState (T.apply (X o)) :=
    ⟨T.apply_posSemidef (hx o).1,(T.apply_trace _).trans (hx o).2⟩
  exact ⟨T,outer_pure_equal (hy o) p h0 (b o (hs i)),e⟩

theorem outer_binary_register [Fintype τ] [DecidableEq τ] (h : OuterPairs X Y o) :
    Exact (fun i => X i ⊗ₖ outerRegister id o i) (fun i => Y i ⊗ₖ outerRegister id o i) := by
  unfold OuterPairs at h
  choose T hT using h
  exact outer_register_exact (g := id) T (fun i => (hT i).2) (fun i => (hT i).1)

theorem outer_binary_test [Fintype τ] (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (p : Y o * Y o = Y o) :
    OuterNested X o Y ↔ OuterPairs X Y o := by
  classical
  exact ⟨outer_binary_necessary hx hy p,fun h =>
    ⟨τ,inferInstance,inferInstance,outerRegister id o,outer_register_state id o,
      outer_register_cover id o,outer_binary_register h⟩⟩

/-- No commutation is required of the other target rows. -/
theorem outer_binary_blocks [Fintype τ] (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (p : Y o * Y o = Y o) :
    outerBlocks X Y o = outerPairs X Y o := by
  funext n m
  apply propext
  refine Iff.trans ?_ (outer_pairs_iff X Y o n m).symm
  exact outer_binary_test (X := outerWords X n) (Y := outerWords Y m)
    (fun i => tensorPowerMat_isQuantumState (hx i) n)
    (fun i => tensorPowerMat_isQuantumState (hy i) m) (outer_pure_power p m)

theorem outer_binary_fixed [Fintype τ] [DecidableEq τ] (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (p : Y o * Y o = Y o) :
    outerBlocks X Y o = outerFixed X Y o := by
  funext n m
  apply propext
  constructor
  · intro h
    exact outer_binary_register (outer_binary_necessary (X := outerWords X n)
      (Y := outerWords Y m) (fun i => tensorPowerMat_isQuantumState (hx i) n)
      (fun i => tensorPowerMat_isQuantumState (hy i) m) (outer_pure_power p m) h)
  · intro h
    exact ⟨τ,inferInstance,inferInstance,outerRegister id o,outer_register_state id o,
      outer_register_cover id o,h⟩

theorem outer_binary_floor [Fintype τ] (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (p : Y o * Y o = Y o) (t : ℝ) :
    EventuallyFloor (outerBlocks X Y o) t ↔
      ∀ i, EventuallyFloor (plainBlocks (fun b : Bool => if b then X i else X o)
        (fun b : Bool => if b then Y i else Y o)) t := by
  rw [outer_binary_blocks hx hy p,outer_pairs_floor]

end QuantumCommon
