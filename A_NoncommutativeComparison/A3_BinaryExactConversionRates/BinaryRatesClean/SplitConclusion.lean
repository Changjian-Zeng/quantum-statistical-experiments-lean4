import ExpandingRay

noncomputable section
namespace CircleLimits
open Matrix Real QCert QuantumCommon BlockDiagMemory JointGrid SingleSign CongruentForms
open TraceStates PeakForms ExteriorPowers
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {L D E : Type} {I : Type*} {p : I → L → ℝ} {h : I → ℝ} {w : L → ℝ}
variable {a b r t : ℝ}

open WordFixed RegularBridge WindowBridge ConsumerShift ConsumerResolvent ConsumerColumn

def DirectionChecks {L : Type} [Fintype L] (c : L → ℝ)
    (X Y : Packet L) (a b : ℕ) : Prop :=
  ∃ (J : Type) (p : J → L → ℝ) (N M : J → ∀ W : Packet L, Sq W.D),
    CircleLaw c p N M ∧ SphereInput p N ∧
    ∀ i, p i = degreePart c →
      traceValue (M i) (∑ j, c j) X ^ a ≤ traceValue (M i) (∑ j, c j) Y ^ b

def SplitChecks {L : Type} [Fintype L] [DecidableEq L] (w : L → ℝ)
    (X Y : Packet L) (a b : ℕ) : Prop :=
  ∀ (P : L → Prop) [DecidablePred P], (∃ i, P i) →
    ∀ c g, Ordinary c g →
      (PosDegree (selected w P) c →
        PositiveChecks c g (plusInput (trim P X)) (plusInput (trim P Y)) a b) ∧
      (∀ l, NegDegree l (selected w P) c → Expanding g →
        DirectionChecks c (minusInput l (trim P X)) (minusInput l (trim P Y)) a b)

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {r : ℝ} {k₀ a b : ℕ}

def SplitGrid (u : Charts Z) (v : Charts B)
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i)) (k₀ a b : ℕ) : Prop :=
  ∀ k : ℕ, k₀ ≤ k → ∀ hk : 2 ≤ k, ∃ _ : Fintype (Slots k), ∃ _ : DecidableEq (Slots k),
    SplitChecks (powerAt k) (chartPacket u hz hk) (chartPacket v hy hk) a b

theorem circle_grid_of_split {u : Charts Z} {v : Charts B}
    {hz : ∀ i, IsQuantumState (Z i)} {hy : ∀ i, IsQuantumState (B i)}
    (p : SplitGrid u v hz hy k₀ a b) : CircleGrid u v hz hy k₀ a b := by
  intro k hk kt
  obtain ⟨f, d, checks⟩ := p k hk kt
  refine ⟨f, d, ?_⟩
  intro P dp hp c g r
  obtain ⟨pos,neg⟩ := checks P hp c g r
  exact ⟨pos,fun l h ex => ⟨ray_of_expanding r ex,neg l h ex⟩⟩

theorem rate_of_split_grid [Nonempty G]
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : B 0 * B 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (ha : 0 < a) (hb : 0 < b) (hcmp : AtCompare Z B a b) (hm : HasMeet B)
    {u : Charts Z} {v : Charts B} (p : SplitGrid u v hz hy k₀ a b)
    (hr : 0 ≤ r) (hab : r*a < b) : EventuallyFloor (plainBlocks Z B) r :=
  rate_of_circle_grid hz hy hnz hny h₀ h₁ ha hb hcmp hm (circle_grid_of_split p) hr hab



end CircleLimits
#print axioms CircleLimits.DirectionChecks
#print axioms CircleLimits.SplitChecks
#print axioms CircleLimits.SplitGrid
#print axioms CircleLimits.circle_grid_of_split
#print axioms CircleLimits.rate_of_split_grid
