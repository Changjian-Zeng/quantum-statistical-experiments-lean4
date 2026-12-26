import PinOrdResult
import PinRevSlope
import PinDiffSlope
import BinaryOptimum
import OrderBinary

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge Real Filter
open JointGrid (Packet Full OpenPowers)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1800000

variable {L : Type} {w : L → ℝ} {X Y Z T : Packet (Option L)}

open ArcOrder WordFixed AnchorLift
open scoped ENNReal
open CatalystCenterPetz (asymptoticRateOf)
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {S : Fin 2 → Sq I} {B : Fin 2 → Sq G}
    (hs : ∀ i, IsQuantumState (S i)) (hy : ∀ i, IsQuantumState (B i))
    (u : Charts S) (v : Charts B) {k : ℕ} {R : ℝ}

def tangentValues : Set ℝ :=
  {x | ∃ (k : ℕ) (hk : 2 ≤ k) (d : PinDifferential (nodes_open hk)),
    d.read (chartPacket v hy hk) < 0 ∧
    x = d.read (chartPacket u hs hk) / d.read (chartPacket v hy hk)}

def measuredValues : Set ℝ :=
  properValues u v hs hy ∪ tangentValues hs hy u v

def Restorable : Prop :=
  ∀ k : ℕ, ∀ hk : 2 ≤ k, ∀ b : ℕ, 0 < b →
    DiffRecovery (weight k) ((chartPacket v hy hk).tensor b)

variable (hS : HasAnchor S) (hB : HasAnchor B)
include hs hy hS hB

theorem table_measures (hr : 0 ≤ R)
    (p : R ∈ lowerBounds (properValues u v hs hy)) (hk : 2 ≤ k)
    {a b : ℕ} (hb : (b:ℝ) ≤ R*a) :
    WeakPowers (weight k) ((chartPacket u hs hk).tensor a) ((chartPacket v hy hk).tensor b) :=
  table_powers hs hy hS hB u v hk
    (positive_slope hs hy hS hB u v hk hr (fun _ e => p (Or.inl e))) hb

omit hS hB in
theorem tangent_of_grid (g : GridBound hs hy u v 0 R) :
    R ∈ lowerBounds (tangentValues hs hy u v) := by
  rintro _ ⟨k,hk,d,lt,rfl⟩
  apply (le_div_iff_of_neg lt).mpr
  let _ := packetRing (nodes_open hk)
  let _ := packetAlgebra (nodes_open hk)
  exact g k (Nat.zero_le _) hk (d.read (chartPacket u hs hk),d.read (chartPacket v hy hk))
    (Or.inr ⟨d.val,d.norm,d.scalar,d.prod,d.mono,rfl⟩)

theorem grid_of_measured (hr : 0 ≤ R)
    (p : R ∈ lowerBounds (measuredValues hs hy u v)) : GridBound hs hy u v 0 R := by
  intro k _ hk z h
  let _ := packetRing (nodes_open hk)
  let _ := packetAlgebra (nodes_open hk)
  rcases h with ⟨σ,hn,sc,g,rfl⟩ | ⟨D,n,c,r,m,rfl⟩
  · rcases g with ⟨lt,t⟩ | ⟨lt,t⟩
    · exact positive_slope hs hy hS hB u v hk hr
        (fun _ e => p (Or.inl (Or.inl e))) σ hn sc lt t
    · exact negative_slope hs hy hS hB u v hk hr
        (fun _ e => p (Or.inl (Or.inr e))) σ hn sc lt t
  · let d : PinDifferential (nodes_open hk) := ⟨D,n,c,r,m⟩
    change d.read (chartPacket u hs hk) ≤ R * d.read (chartPacket v hy hk)
    rcases (d.nonpos (chart_drop v hy hB hk)).eq_or_lt with e|e
    · rw [e,mul_zero]
      exact d.nonpos (chart_drop u hs hS hk)
    exact (le_div_iff_of_neg e).mp (p (Or.inr ⟨k,hk,d,e,rfl⟩))

theorem measured_of_strict (hr : 0 ≤ R) (g : StrictAt S B R) :
    R ∈ lowerBounds (measuredValues hs hy u v) := by
  rw [measuredValues,lowerBounds_union]
  refine ⟨proper_closed hs hy u v hS hB ((strict_closure hs hy hr).mp g),
    tangent_of_grid hs hy u v ?_⟩
  apply (pin_value_iff hs hy hS hB u v 0).mp
  exact ((pin_floor_iff (plain_stable S B (fun i => (hs i).2)
    (fun i => (hy i).2))).mpr g).trans (pin_value_upper hs hy hS hB u v 0)

theorem measured_of_recovery (hr : 0 ≤ R)
    (p : R ∈ lowerBounds (properValues u v hs hy)) (repair : Restorable hy v) :
    R ∈ lowerBounds (measuredValues hs hy u v) := by
  rw [measuredValues,lowerBounds_union]
  refine ⟨p,?_⟩
  rintro _ ⟨k,hk,d,lt,rfl⟩
  apply (le_div_iff_of_neg lt).mpr
  exact derivative_slope hs hy hS hB u v hk
    (positive_slope hs hy hS hB u v hk hr (fun _ e => p (Or.inl e))) (repair k hk)
    d.val d.norm d.scalar d.prod d.mono

end PinnedRates
#print axioms PinnedRates.tangentValues
#print axioms PinnedRates.measuredValues
#print axioms PinnedRates.Restorable
#print axioms PinnedRates.table_measures
#print axioms PinnedRates.tangent_of_grid
#print axioms PinnedRates.grid_of_measured
#print axioms PinnedRates.measured_of_strict
#print axioms PinnedRates.measured_of_recovery
