import MenuSphere

noncomputable section
namespace SphereCalculus
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits SphereMoments
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

open Real QuantumCommon BlockDiagMemory SingleSign TraceStates PeakForms
open WordFixed RegularBridge WindowBridge ConsumerShift ConsumerResolvent ConsumerColumn
variable {L : Type} [Fintype L] {J : Type*} {p : J → L → ℝ}
variable {c : L → ℝ} {g : Packet L → ℝ} {N M : J → ∀ W : Packet L, Sq W.D}

def LineDirection {L : Type} [Fintype L] (c : L → ℝ)
    (X Y : Packet L) (a b : ℕ) : Prop :=
  ∃ (J : Type) (p : J → L → ℝ) (N M : J → ∀ W : Packet L, Sq W.D),
    CircleLaw c p N M ∧ LineChecks p N ∧
    ∀ i, p i = degreePart c →
      traceValue (M i) (∑ j, c j) X ^ a ≤ traceValue (M i) (∑ j, c j) Y ^ b

def LineBranch {L : Type} [Fintype L] [DecidableEq L] (w : L → ℝ)
    (X Y : Packet L) (a b : ℕ) : Prop :=
  ∀ (P : L → Prop) [DecidablePred P], (∃ i, P i) →
    ∀ c g, Ordinary c g →
      (PosDegree (selected w P) c →
        PositiveChecks c g (plusInput (trim P X)) (plusInput (trim P Y)) a b) ∧
      (∀ l, NegDegree l (selected w P) c → Expanding g →
        LineDirection c (minusInput l (trim P X)) (minusInput l (trim P Y)) a b)

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {r : ℝ} {k₀ a b : ℕ}

def LineGrid (u : Charts Z) (v : Charts B)
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i)) (k₀ a b : ℕ) : Prop :=
  ∀ k : ℕ, k₀ ≤ k → ∀ hk : 2 ≤ k, ∃ _ : Fintype (Slots k), ∃ _ : DecidableEq (Slots k),
    LineBranch (powerAt k) (chartPacket u hz hk) (chartPacket v hy hk) a b

theorem split_grid_of_line {u : Charts Z} {v : Charts B}
    {hz : ∀ i, IsQuantumState (Z i)} {hy : ∀ i, IsQuantumState (B i)}
    (p : LineGrid u v hz hy k₀ a b) : SplitGrid u v hz hy k₀ a b := by
  intro k hk kt
  obtain ⟨f, d, checks⟩ := p k hk kt
  refine ⟨f, d, ?_⟩
  intro P dp hp c g r
  obtain ⟨pos,neg⟩ := checks P hp c g r
  refine ⟨pos,?_⟩
  intro l hl ex
  obtain ⟨J,p,N,M,law,a,h⟩ := neg l hl ex
  exact ⟨J,p,N,M,law,sphere_of_lines r.degree law a,h⟩

theorem rate_of_line_grid [Nonempty G]
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : B 0 * B 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (ha : 0 < a) (hb : 0 < b) (hcmp : AtCompare Z B a b) (hm : HasMeet B)
    {u : Charts Z} {v : Charts B} (p : LineGrid u v hz hy k₀ a b)
    (hr : 0 ≤ r) (hab : r*a < b) : EventuallyFloor (plainBlocks Z B) r :=
  rate_of_split_grid hz hy hnz hny h₀ h₁ ha hb hcmp hm (split_grid_of_line p) hr hab




end SphereCalculus
#print axioms SphereCalculus.LineDirection
#print axioms SphereCalculus.LineBranch
#print axioms SphereCalculus.LineGrid
#print axioms SphereCalculus.split_grid_of_line
#print axioms SphereCalculus.rate_of_line_grid
