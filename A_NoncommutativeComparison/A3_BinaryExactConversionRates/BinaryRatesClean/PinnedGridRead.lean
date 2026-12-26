import PinnedBoundTensor
import LiftDefs

noncomputable section

namespace PinnedRates

open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge JointGrid WordFixed
open AnchorLift Filter
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000

variable {D O : Type} [Fintype D] [DecidableEq D] [Fintype O] [DecidableEq O]
  {n k : ℕ} {s η t : ℝ} {Γ : CPTPMap D O} {X : Sq D} {Y : Sq O}

theorem pin_grid_estimate (hu : s < 1) (h : Full Γ X Y s t) (le : t ≤ (n:ℝ)*η) :
    GridEstimate Γ X Y n (4*η) s := by
  apply point_grid.mp
  rw [show 4*η/4*(n:ℝ) = n*η by ring]
  exact (h.plain hu).mono le

theorem pin_grid_node (hk : 2 ≤ k) (hs : SignedNode (1/k) s)
    (h : Full Γ X Y s ((n:ℝ)*η)) : GridEstimate Γ X Y n (4*η) s := by
  have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  have pp : 0 < (1 : ℝ)/k := by positivity
  have hu : s < 1 := by
    rcases hs with hs | hs
    · exact (node_range pp hs).2
    · linarith [(node_range pp hs).1]
  exact pin_grid_estimate hu h le_rfl

theorem below_grid {L : Type} {w : L → ℝ} (hw : OpenPowers w)
    (P Q : Packet (Option L)) (n : ℕ) (η : ℝ) :
    let _ := packetRing hw
    Below w (tag w P ^ n) (tag w (shiftPacket w ((n:ℝ)*η)) * tag w Q ^ n) →
    ∃ Φ : CPTPMap (Fin n → P.D) (Fin n → Q.D),
      Φ.apply (tensorPowerMat (P.val none) n) = tensorPowerMat (Q.val none) n ∧
      ∀ i, GridEstimate Φ (tensorPowerMat (P.val (some i)) n)
        (tensorPowerMat (Q.val (some i)) n) n (4*η) (w i) := by
  intro inst p
  obtain ⟨Φ, hΦ, f⟩ := (below_tensor hw P Q n n ((n:ℝ)*η)).mp p
  exact ⟨Φ, hΦ, fun i => pin_grid_estimate (hw i).2.1 (f i) le_rfl⟩

theorem pin_grid {Z : Fin 2 → Sq D} {B : Fin 2 → Sq O}
    {u : Charts Z} {v : Charts B} {k₀ : ℕ}
    (p : ∀ k : ℕ, k₀ ≤ k → 2 ≤ k → ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
      ∃ Φ : CPTPMap (Fin n → u.F) (Fin n → v.F),
        Φ.apply (tensorPowerMat (baseState u) n) = tensorPowerMat (baseState v) n ∧
        ∀ s, SignedNode (1/k) s →
          Full Φ (tensorPowerMat (CFC.sqrt (u.form 1 s)) n)
            (tensorPowerMat (CFC.sqrt (v.form 1 s)) n) s ((n:ℝ)*η)) :
    PinnedGrid u v k₀ := by
  intro k hk kt η hp M _
  obtain ⟨n, hn, Φ, hΦ, f⟩ := ((eventually_ge_atTop M).and (p k hk kt η hp)).exists
  exact ⟨n, hn, Φ, hΦ, fun s hs => pin_grid_node kt hs (f s hs)⟩

end PinnedRates

#print axioms PinnedRates.pin_grid_estimate
#print axioms PinnedRates.pin_grid_node
#print axioms PinnedRates.below_grid
#print axioms PinnedRates.pin_grid

