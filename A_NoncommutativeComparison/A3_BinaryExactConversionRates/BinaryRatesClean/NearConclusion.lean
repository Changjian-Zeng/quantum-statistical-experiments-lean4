import Restoration
import LayerConclusion

noncomputable section
namespace NearForms
open Matrix QCert QuantumCommon BlockDiagMemory JointGrid SingleSign CongruentForms
open TraceStates PeakForms ExteriorPowers RayForms LayerForms
open WordFixed RegularBridge WindowBridge ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {L : Type} [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y : Packet L}
    {a b : ℕ}

def NearTests (c : L → ℝ) (X Y : Packet L) (a b : ℕ) : Prop :=
  (∀ i, Concentrated c i →
    traceValue (slot i) (∑ j, c j) X ^ a ≤ traceValue (slot i) (∑ j, c j) Y ^ b) ∧
  ((¬ ∃ i, Concentrated c i) →
    ∃ (I : Type) (M : I → ∀ W : Packet L, Sq W.D),
      (∀ i, Compatible (M i)) ∧ StrictLayers c M ∧
      ∀ i, traceValue (M i) (∑ j, c j) X ^ a ≤ traceValue (M i) (∑ j, c j) Y ^ b)

theorem layer_tests_of_near (h : Ordinary c g) (p : NearTests c X Y a b) :
    LayerTests c g X Y a b := by
  refine ⟨p.1,fun nc => ?_⟩
  obtain ⟨I,M,m,s,q⟩ := p.2 nc
  exact ⟨I,M,m,restores h,s,q⟩

variable [DecidableEq L] {w : L → ℝ}

def NearChecks (w : L → ℝ) (X Y : Packet L) (a b : ℕ) : Prop :=
  ∀ (P : L → Prop) [DecidablePred P], (∃ i, P i) →
    ∀ c g, Ordinary c g →
      (PosDegree (selected w P) c →
        NearTests c (plusInput (trim P X)) (plusInput (trim P Y)) a b) ∧
      (∀ l, NegDegree l (selected w P) c → Expanding g →
        SphereTests c (minusInput l (trim P X)) (minusInput l (trim P Y)) a b)

theorem layer_checks_of_near (p : NearChecks w X Y a b) : LayerChecks w X Y a b := by
  intro P dp hp c g h
  obtain ⟨pos,neg⟩ := p P hp c g h
  exact ⟨fun q => layer_tests_of_near h (pos q),neg⟩

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {r : ℝ} {k₀ : ℕ}

def NearGrid (u : Charts Z) (v : Charts B)
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i)) (k₀ a b : ℕ) : Prop :=
  ∀ k : ℕ, k₀ ≤ k → ∀ hk : 2 ≤ k, ∃ _ : Fintype (Slots k), ∃ _ : DecidableEq (Slots k),
    NearChecks (powerAt k) (chartPacket u hz hk) (chartPacket v hy hk) a b

theorem layer_grid_of_near {u : Charts Z} {v : Charts B}
    {hz : ∀ i, IsQuantumState (Z i)} {hy : ∀ i, IsQuantumState (B i)}
    (p : NearGrid u v hz hy k₀ a b) : LayerGrid u v hz hy k₀ a b := by
  intro k hk kt
  obtain ⟨f,d,t⟩ := p k hk kt
  exact ⟨f,d,layer_checks_of_near t⟩

theorem rate_of_near [Nonempty G]
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : B 0 * B 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (ha : 0 < a) (hb : 0 < b) (hcmp : AtCompare Z B a b) (hm : HasMeet B)
    {u : Charts Z} {v : Charts B} (p : NearGrid u v hz hy k₀ a b)
    (hr : 0 ≤ r) (hab : r * a < b) : EventuallyFloor (plainBlocks Z B) r :=
  rate_of_layers hz hy hnz hny h₀ h₁ ha hb hcmp hm (layer_grid_of_near p) hr hab

end NearForms
#print axioms NearForms.NearTests
#print axioms NearForms.layer_tests_of_near
#print axioms NearForms.NearChecks
#print axioms NearForms.layer_checks_of_near
#print axioms NearForms.NearGrid
#print axioms NearForms.layer_grid_of_near
#print axioms NearForms.rate_of_near