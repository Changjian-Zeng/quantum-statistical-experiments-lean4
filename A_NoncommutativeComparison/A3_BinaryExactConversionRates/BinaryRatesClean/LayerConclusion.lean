import LayerJoin
import SphereJoin

noncomputable section
namespace LayerForms
open Matrix QCert QuantumCommon BlockDiagMemory JointGrid SingleSign CongruentForms
open TraceStates PeakForms ExteriorPowers
open WordFixed RegularBridge WindowBridge ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker

set_option maxHeartbeats 1800000

variable {L : Type} [Fintype L] [DecidableEq L] {w : L → ℝ} {X Y : Packet L}
    {a b : ℕ}

def LayerChecks (w : L → ℝ) (X Y : Packet L) (a b : ℕ) : Prop :=
  ∀ (P : L → Prop) [DecidablePred P], (∃ i, P i) →
    ∀ c g, Ordinary c g →
      (PosDegree (selected w P) c →
        LayerTests c g (plusInput (trim P X)) (plusInput (trim P Y)) a b) ∧
      (∀ l, NegDegree l (selected w P) c → Expanding g →
        SphereTests c (minusInput l (trim P X)) (minusInput l (trim P Y)) a b)

theorem branches_of_layers (p : LayerChecks w X Y a b) : RayForms.BranchTests w X Y a b := by
  intro P dp hp c g T e
  obtain ⟨pos, neg⟩ := p P hp c g e.1
  rcases e with ⟨h, ⟨hpos, rfl⟩ | ⟨l, hneg, ex, rfl⟩⟩
  · exact layer_cases (pos hpos)
  · exact sphere_cases h ex (neg l hneg ex)

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {r : ℝ} {k₀ : ℕ}

def LayerGrid (u : Charts Z) (v : Charts B)
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i)) (k₀ a b : ℕ) : Prop :=
  ∀ k : ℕ, k₀ ≤ k → ∀ hk : 2 ≤ k, ∃ _ : Fintype (Slots k), ∃ _ : DecidableEq (Slots k),
    LayerChecks (powerAt k) (chartPacket u hz hk) (chartPacket v hy hk) a b

theorem branch_grid_of_layers {u : Charts Z} {v : Charts B}
    {hz : ∀ i, IsQuantumState (Z i)} {hy : ∀ i, IsQuantumState (B i)}
    (p : LayerGrid u v hz hy k₀ a b) : RayForms.BranchGrid u v hz hy k₀ a b := by
  intro k hk kt
  obtain ⟨f, d, tests⟩ := p k hk kt
  exact ⟨f, d, branches_of_layers tests⟩

theorem rate_of_layers [Nonempty G]
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : B 0 * B 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (ha : 0 < a) (hb : 0 < b) (hcmp : AtCompare Z B a b) (hm : HasMeet B)
    {u : Charts Z} {v : Charts B} (p : LayerGrid u v hz hy k₀ a b)
    (hr : 0 ≤ r) (hab : r * a < b) : EventuallyFloor (plainBlocks Z B) r :=
  RayForms.rate_of_branches hz hy hnz hny h₀ h₁ ha hb hcmp hm (branch_grid_of_layers p) hr hab

end LayerForms

#print axioms LayerForms.LayerChecks
#print axioms LayerForms.branches_of_layers
#print axioms LayerForms.LayerGrid
#print axioms LayerForms.branch_grid_of_layers
#print axioms LayerForms.rate_of_layers
