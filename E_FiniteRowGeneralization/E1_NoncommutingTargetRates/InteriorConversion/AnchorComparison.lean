import FreeComparison
import AnchorGain

/-! A dominating target row may be fixed throughout the approximation. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Topology

variable {h a b : ℕ} {X : Fin h → Sq (Fin a)} {Y : Fin h → Sq (Fin b)}

/-- One family along the reset path meets all six conditions simultaneously.
In the reverse direction each separate condition suffices. -/
theorem anchor_comparison (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (j : Fin h)
    (hs : ∀ i, LinearMap.range (Y i).mulVecLin ≤ LinearMap.range (Y j).mulVecLin) :
    (WeakApprox X Y ↔ ∀ t ∈ Set.Ioo (0:ℝ) 1, StrictGain X (resetRows Y j t)) ∧
    (WeakApprox X Y ↔ NearbyBlocks Y j (JointReturn X)) ∧
    (WeakApprox X Y ↔ NearbyBlocks Y j (EqualBlocks X)) ∧
    (WeakApprox X Y ↔ NearbyBlocks Y j (CommonReturn X)) ∧
    (WeakApprox X Y ↔ NearbyBlocks Y j (WitnessReturn X)) ∧
    (WeakApprox X Y ↔ NearbyBlocks Y j (CoveredReturn X)) ∧
    (WeakApprox X Y ↔ NearbyBlocks Y j (PreparedReturn X)) ∧
    (WeakApprox X Y ↔ NearbyBlocks Y j (AtLeastOne X)) := by
  let _ : Nonempty (Fin h) := ⟨j⟩
  have all (p : WeakApprox X Y) : NearbyBlocks Y j (JointReturn X) := by
    apply (trace_neighborhood Y (fun Z =>
      (∀ i, IsQuantumState (Z i)) ∧ Z j = Y j ∧ JointReturn X Z)).mp
    apply (reset_rows_limit Y j).frequently
    apply Eventually.frequently
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 from zero_lt_one)] with t ht
    have hz (i : Fin h) : IsQuantumState (resetRows Y j t i) :=
      mixture_state (hy i) (hy j) ht
    obtain ⟨g,r⟩ := weak_anchor_gain hx hy j hs p t ht
    exact ⟨hz,reset_rows_anchor Y j t,gain_joint hx hz g r⟩
  have test (P : (Fin h → Sq (Fin b)) → Prop)
      (f : ∀ Z, JointReturn X Z → P Z) (u : WeakApprox X Y ↔ FreeNear X Y P) :
      WeakApprox X Y ↔ NearbyBlocks Y j P := by
    constructor
    · intro p ε hε
      obtain ⟨Z,⟨hz,hj,v⟩,d⟩ := all p ε hε
      exact ⟨Z,⟨hz,hj,f Z v⟩,d⟩
    · intro p
      apply u.mpr
      intro ε hε
      obtain ⟨Z,⟨hz,_,v⟩,d⟩ := p ε hε
      exact ⟨Z,⟨hz,v⟩,d⟩
  obtain ⟨joint,equal,common,witness,covered,prepared,one⟩ := free_comparison hx hy
  refine ⟨⟨fun p t ht => (weak_anchor_gain hx hy j hs p t ht).1,?_⟩,
    test _ (fun _ v => v) joint,
    test _ (fun _ v => v.1) equal,
    test _ (fun _ v => v.2.1) common,
    test _ (fun _ v => v.2.2.1) witness,
    test _ (fun _ v => v.2.2.2.1) covered,
    test _ (fun _ v => v.2.2.2.2.1) prepared,
    test _ (fun _ v => v.2.2.2.2.2) one⟩
  intro p
  apply (reset_rows_limit Y j).frequently
  apply Eventually.frequently
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 from zero_lt_one)] with t ht
  obtain ⟨n,m,hn,hm,g⟩ := p t ht
  have hz (i : Fin h) : IsQuantumState (resetRows Y j t i) :=
    mixture_state (hy i) (hy j) ht
  exact ⟨hz,overhead_of_equal hz (eventual_equal_of_gain hx hz hn hm g)⟩

end QuantumCommon
