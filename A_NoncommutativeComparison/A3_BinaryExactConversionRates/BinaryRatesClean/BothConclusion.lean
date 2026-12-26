import LabelTests
import ScalarObstruction
noncomputable section
namespace DiskForms
open TargetForms SphereCalculus SphereMoments CircleLimits
open NearForms CommonForms
open ExteriorPowers RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}
open Filter Topology
open WordFixed RegularBridge WindowBridge ConsumerShift ConsumerResolvent ConsumerColumn
variable {a b : ℕ} {H : Criterion}
variable [DecidableEq L] {w : L → ℝ}

def BothBranches (H : Criterion) (w : L → ℝ) (X Y : Packet L) (a b : ℕ) : Prop :=
  ∀ (P : L → Prop) [DecidablePred P], (∃ i, P i) →
    ∀ c g, Ordinary c g →
      (PosDegree (selected w P) c →
        JointTests H c (plusInput (trim P X)) (plusInput (trim P Y)) a b) ∧
      (∀ l, NegDegree l (selected w P) c → Expanding g →
        SingleTests H c (minusInput l (trim P X)) (minusInput l (trim P Y)) a b)

theorem targets_of_both (s : Sufficient H) (p : BothBranches H w X Y a b) :
    TargetBranches w X Y a b := by
  intro P dp hp c g h
  obtain ⟨pos, neg⟩ := p P hp c g h
  exact ⟨fun q => target_from_joint s (pos q),fun l n e => static_from_single s h.degree (neg l n e)⟩

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {r : ℝ} {k₀ : ℕ}

def BothGrid (H : Criterion) (u : Charts Z) (v : Charts B)
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i)) (k₀ a b : ℕ) : Prop :=
  ∀ k : ℕ, k₀ ≤ k → ∀ hk : 2 ≤ k, ∃ _ : Fintype (Slots k), ∃ _ : DecidableEq (Slots k),
    BothBranches H (powerAt k) (chartPacket u hz hk) (chartPacket v hy hk) a b

theorem target_grid_of_both (s : Sufficient H) {u : Charts Z} {v : Charts B}
    {hz : ∀ i, IsQuantumState (Z i)} {hy : ∀ i, IsQuantumState (B i)}
    (p : BothGrid H u v hz hy k₀ a b) : TargetGrid u v hz hy k₀ a b := by
  intro k hk kt
  obtain ⟨f, d, t⟩ := p k hk kt
  exact ⟨f, d, targets_of_both s t⟩

theorem rate_from_disks [Nonempty G]
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : B 0 * B 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (ha : 0 < a) (hb : 0 < b) (hcmp : AtCompare Z B a b) (hm : HasMeet B)
    {u : Charts Z} {v : Charts B} (p : BothGrid diskInput u v hz hy k₀ a b)
    (hr : 0 ≤ r) (hab : r * a < b) : EventuallyFloor (plainBlocks Z B) r :=
  rate_of_targets hz hy hnz hny h₀ h₁ ha hb hcmp hm (target_grid_of_both disks_suffice p) hr hab

theorem rate_from_lines [Nonempty G]
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : B 0 * B 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (ha : 0 < a) (hb : 0 < b) (hcmp : AtCompare Z B a b) (hm : HasMeet B)
    {u : Charts Z} {v : Charts B} (p : BothGrid lineInput u v hz hy k₀ a b)
    (hr : 0 ≤ r) (hab : r * a < b) : EventuallyFloor (plainBlocks Z B) r :=
  rate_of_targets hz hy hnz hny h₀ h₁ ha hb hcmp hm (target_grid_of_both lines_suffice p) hr hab

theorem rate_from_labels [Nonempty G]
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : B 0 * B 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (ha : 0 < a) (hb : 0 < b) (hcmp : AtCompare Z B a b) (hm : HasMeet B)
    {u : Charts Z} {v : Charts B} (p : BothGrid labelInput u v hz hy k₀ a b)
    (hr : 0 ≤ r) (hab : r * a < b) : EventuallyFloor (plainBlocks Z B) r :=
  rate_of_targets hz hy hnz hny h₀ h₁ ha hb hcmp hm (target_grid_of_both labels_suffice p) hr hab
end DiskForms
#print axioms DiskForms.BothBranches
#print axioms DiskForms.targets_of_both
#print axioms DiskForms.BothGrid
#print axioms DiskForms.target_grid_of_both
#print axioms DiskForms.rate_from_disks
#print axioms DiskForms.rate_from_lines
#print axioms DiskForms.rate_from_labels
