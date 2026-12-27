import FcbLBranches
import FcbLPrepare
import FcbLFan
import FcbLState

namespace FixedCatalystBridge
open Matrix Finset QuantumCommon BlockDiagMemory QCert CriticalBlockStructure CatalyticStructure
open scoped MatrixOrder ComplexOrder Kronecker

variable {T I D H : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype H] [DecidableEq H] {X : T → Sq I} {Y : T → Sq D} {K : T → Sq H}
  {a b n m : ℕ}

abbrev Cycle (I D H : Type) (a b : ℕ) :=
  Σ j : Fin a, Slot I D H j.val (reserve b j)

def cyclicRow (X : T → Sq I) (Y : T → Sq D) (K : T → Sq H) (a b : ℕ) (c : ℂ) (i : T) :
    Sq (Cycle I D H a b) :=
  c • fiberSum (D := fun j : Fin a => Slot I D H j.val (reserve b j))
    (fun j => slotRow X Y K j.val (reserve b j) i)

theorem cycle_dim (I D H : Type) [Fintype I] [Fintype D] [Fintype H] (a b : ℕ) :
    Fintype.card (Cycle I D H a b) =
      ∑ j : Fin a, Fintype.card I ^ j.val * Fintype.card D ^ (reserve b j) * Fintype.card H := by
  simp only [Cycle, Fintype.card_sigma, Slot, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]

theorem cycle_forward (hx : ∀ i, (X i).trace = 1) (hy : ∀ i, (Y i).trace = 1)
    (ha : 0 < a) (h : fixedBlocks X Y K a b) (c : ℂ) (n m : ℕ) (hl : a*m ≤ b*n) :
    fixedBlocks X Y (cyclicRow X Y K a b c) n m := by
  obtain ⟨e, he⟩ := phase_cycle ha b n m
  refine fan_exact (D := fun j : Fin a => Slot I D H j.val (reserve b j))
    (fun i => tensorPowerMat (X i) n) (fun i => tensorPowerMat (Y i) m)
    (fun j => slotRow X Y K j.val (reserve b j)) c e (fun j => ?_)
  obtain ⟨d, eq, f, _⟩ := he j
  exact slot_transfer hx hy h n m _ _ _ _ d eq (f hl)

theorem cycle_reverse (hx : ∀ i, (X i).trace = 1) (hy : ∀ i, (Y i).trace = 1)
    (ha : 0 < a) (h : fixedBlocks Y X K b a) (c : ℂ) (n m : ℕ) (hl : b*n ≤ a*m) :
    fixedBlocks Y X (cyclicRow X Y K a b c) m n := by
  obtain ⟨e, he⟩ := phase_cycle ha b n m
  refine fan_exact (D := fun j : Fin a => Slot I D H j.val (reserve b j))
    (fun i => tensorPowerMat (Y i) m) (fun i => tensorPowerMat (X i) n)
    (fun j => slotRow X Y K j.val (reserve b j)) c e.symm (fun k => ?_)
  obtain ⟨j, rfl⟩ := e.surjective k
  rw [e.symm_apply_apply]
  obtain ⟨d, eq, _, f⟩ := he j
  exact slot_reverse hx hy h n m _ _ _ _ d eq (f hl)

theorem cycle_prepare (hx : ∀ i, (X i).trace = 1) (hy : ∀ i, (Y i).trace = 1)
    (ha : 0 < a) (h : fixedBlocks X Y K a b) (c : ℕ)
    (hc : Exact (fun i => tensorPowerMat (X i) c) K) :
    Exact (fun i => tensorPowerMat (X i) (c + 2*a - 1))
      (cyclicRow X Y K a b ((1 / (a : ℝ) : ℝ) : ℂ)) :=
  fiber_prepare (D := fun j : Fin a => Slot I D H j.val (reserve b j)) ha _
    (fun j => slotRow X Y K j.val (reserve b j)) (slot_prepare hx hy h c hc)

theorem cycle_state (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hk : ∀ i, IsQuantumState (K i)) (ha : 0 < a) (b : ℕ) (i : T) :
    IsQuantumState (cyclicRow X Y K a b ((1 / (a : ℝ) : ℝ) : ℂ) i) :=
  fiber_state (D := fun j : Fin a => Slot I D H j.val (reserve b j))
    (A := fun j => slotRow X Y K j.val (reserve b j) i) ha
    (fun j => product_state
      (product_state (power_state (hx i) j.val) (power_state (hy i) (reserve b j))) (hk i))

theorem cycle_faithful (hx : ∀ i, IsFaithfulState (X i)) (hy : ∀ i, IsFaithfulState (Y i))
    (hk : ∀ i, IsFaithfulState (K i)) (ha : 0 < a) (b : ℕ) (i : T) :
    IsFaithfulState (cyclicRow X Y K a b ((1 / (a : ℝ) : ℝ) : ℂ) i) := by
  refine fiber_faithful (D := fun j : Fin a => Slot I D H j.val (reserve b j))
    (A := fun j => slotRow X Y K j.val (reserve b j) i) ha (fun j => ⟨?_, ?_⟩)
  · exact ((tensorPowerMat_posDef (hx i).1 j.val).kronecker
      (tensorPowerMat_posDef (hy i).1 (reserve b j))).kronecker (hk i).1
  · exact (product_state (product_state (power_state (hx i).isQuantumState j.val)
      (power_state (hy i).isQuantumState (reserve b j))) (hk i).isQuantumState).2

end FixedCatalystBridge
