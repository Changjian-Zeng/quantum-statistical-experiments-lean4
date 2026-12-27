import AnchoredRows
import TraceNeighborhood

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1500000

variable {ι I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable {h a b : ℕ} {X : Fin h → Sq (Fin a)} {Y : Fin h → Sq (Fin b)}

def NearbyBlocks (Y : Fin h → Sq (Fin b)) (j : Fin h)
    (P : (Fin h → Sq (Fin b)) → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Z, ((∀ i, IsQuantumState (Z i)) ∧ Z j = Y j ∧ P Z) ∧
    ∀ i, halfTrace (Z i - Y i) < ε

def EqualBlocks (X : Fin h → Sq (Fin a)) (Y : Fin h → Sq (Fin b)) : Prop :=
  ∀ᶠ n in atTop, plainBlocks X Y n n

theorem common_target_criterion (ha : 0 < a) (hb : 0 < b)
    (hx : ∀ i, IsFaithfulState (X i)) (hy : ∀ i, IsFaithfulState (Y i)) (j : Fin h) :
    (AtLeastOne X Y ↔ ∀ t ∈ Set.Ioo (0:ℝ) 1, StrictGain X (resetRows Y j t)) ∧
    (AtLeastOne X Y ↔ NearbyBlocks Y j (EqualBlocks X)) ∧
    (AtLeastOne X Y ↔ NearbyBlocks Y j (FaithfulReturn X)) ∧
    (AtLeastOne X Y ↔ NearbyBlocks Y j (fun Z => EqualBlocks X Z ∧ FaithfulReturn X Z)) := by
  let : Nonempty (Fin h) := ⟨j⟩
  let : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  have px i := (hx i).isQuantumState
  have f := simultaneous_near ha hb hx hy j
  have lo (P : (Fin h → Sq (Fin b)) → Prop)
      (r : ∀ Z, (∀ i, IsQuantumState (Z i)) → P Z → FixedOverhead X Z)
      (g : NearbyBlocks Y j P) : AtLeastOne X Y := by
    have u := (trace_neighborhood Y (fun Z => (∀ i, IsQuantumState (Z i)) ∧ Z j = Y j ∧ P Z)).mpr g
    exact threshold_near px hy (u.mono fun Z p => ⟨p.1,r Z p.1 p.2.2⟩)
  have hi (P : (Fin h → Sq (Fin b)) → Prop)
      (r : ∀ Z, EqualBlocks X Z → FaithfulReturn X Z → P Z)
      (g : AtLeastOne X Y) : NearbyBlocks Y j P :=
    (trace_neighborhood Y (fun Z => (∀ i, IsQuantumState (Z i)) ∧ Z j = Y j ∧ P Z)).mp
      ((f g).mono fun Z p => ⟨p.1,p.2.1,r Z p.2.2.1 p.2.2.2⟩)
  refine ⟨threshold_iff_reset px hy j,⟨hi _ (fun _ p _ => p),lo _ (fun _ hz p =>
    overhead_of_equal hz p)⟩,⟨hi _ (fun _ _ p => p),lo _ ?_⟩,
    ⟨hi _ (fun _ p q => ⟨p,q⟩),lo _ (fun _ hz p => overhead_of_equal hz p.1)⟩⟩
  intro Z hz q
  obtain ⟨m,_,g⟩ := faithful_return_blocks px hz q
  exact ⟨m,g⟩

theorem original_block_bounds (ha : 0 < a) (hb : 0 < b)
    (hx : ∀ i, IsFaithfulState (X i)) (hy : ∀ i, IsFaithfulState (Y i)) :
    (StrictGain X Y → EqualBlocks X Y ∧ FaithfulReturn X Y) ∧
    (EqualBlocks X Y ∨ FaithfulReturn X Y → AtLeastOne X Y) := by
  constructor
  · rintro ⟨n,m,hn,hm,g⟩
    exact faithful_return_of_gain ha hb hx hy hn hm g
  · rintro (p|p) u hu
    · obtain ⟨n,hn,g⟩ := ((eventually_gt_atTop (0:ℕ)).and p).exists
      simpa [div_self (Nat.cast_ne_zero.mpr hn.ne' : (n:ℝ) ≠ 0)] using
        (show (n:ℝ)/n ≤ u from hu ⟨n,n,hn,g,rfl⟩)
    · exact faithful_return_bound (fun i => (hx i).isQuantumState)
        (fun i => (hy i).isQuantumState) p hu

end QuantumCommon
