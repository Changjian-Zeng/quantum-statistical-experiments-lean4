import CircleEquivalence

noncomputable section
namespace CircleLimits
open Matrix Real QCert QuantumCommon BlockDiagMemory JointGrid SingleSign CongruentForms
open TraceStates PeakForms ExteriorPowers
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {L D E : Type} {I : Type*} {p : I → L → ℝ} {h : I → ℝ} {w : L → ℝ}
variable {a b r t : ℝ}

open WordFixed RegularBridge WindowBridge ConsumerShift ConsumerResolvent ConsumerColumn

def PositiveChecks {L : Type} [Fintype L] (c : L → ℝ) (g : Packet L → ℝ)
    (X Y : Packet L) (a b : ℕ) : Prop :=
  ∃ (J : Type) (F : J → ∀ W : Packet L, Sq W.D),
    (∀ i, Compatible (F i)) ∧ LevelTest c g F ∧
    ∀ i, traceValue (F i) (∑ j, c j) X ^ a ≤ traceValue (F i) (∑ j, c j) Y ^ b

def NegativeChecks {L : Type} [Fintype L] (c : L → ℝ) (g : Packet L → ℝ)
    (X Y : Packet L) (a b : ℕ) : Prop :=
  RayTest c g ∧ ∃ (J : Type) (p : J → L → ℝ) (N M : J → ∀ W : Packet L, Sq W.D),
    CircleLaw c p N M ∧ SphereInput p N ∧
    ∀ i, p i = degreePart c →
      traceValue (M i) (∑ j, c j) X ^ a ≤ traceValue (M i) (∑ j, c j) Y ^ b

def CircleChecks {L : Type} [Fintype L] [DecidableEq L] (w : L → ℝ)
    (X Y : Packet L) (a b : ℕ) : Prop :=
  ∀ (P : L → Prop) [DecidablePred P], (∃ i, P i) →
    ∀ c g, Ordinary c g →
      (PosDegree (selected w P) c →
        PositiveChecks c g (plusInput (trim P X)) (plusInput (trim P Y)) a b) ∧
      (∀ l, NegDegree l (selected w P) c → Expanding g →
        NegativeChecks c g (minusInput l (trim P X)) (minusInput l (trim P Y)) a b)

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {r : ℝ} {k₀ a b : ℕ}

def CircleGrid (u : Charts Z) (v : Charts B)
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i)) (k₀ a b : ℕ) : Prop :=
  ∀ k : ℕ, k₀ ≤ k → ∀ hk : 2 ≤ k, ∃ _ : Fintype (Slots k), ∃ _ : DecidableEq (Slots k),
    CircleChecks (powerAt k) (chartPacket u hz hk) (chartPacket v hy hk) a b

theorem level_grid_of_circle {u : Charts Z} {v : Charts B}
    {hz : ∀ i, IsQuantumState (Z i)} {hy : ∀ i, IsQuantumState (B i)}
    (p : CircleGrid u v hz hy k₀ a b) : LevelGrid u v hz hy k₀ a b := by
  intro k hk kt
  obtain ⟨f, d, checks⟩ := p k hk kt
  refine ⟨f, d, ?_⟩
  intro P dp hp c g T e
  obtain ⟨r, e⟩ := e
  obtain ⟨pos,neg⟩ := checks P hp c g r
  rcases e with ⟨h,rfl⟩ | ⟨l,h,ex,rfl⟩
  · exact pos h
  obtain ⟨v,J,p,N,M,d,s,t⟩ := neg l h ex
  exact ⟨{i // p i = degreePart c},fun i => M i.val,fun i => d.right i.val,
    (ray_iff_level r d s).mp v,fun i => t i.val i.property⟩

theorem rate_of_circle_grid [Nonempty G]
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : B 0 * B 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (ha : 0 < a) (hb : 0 < b) (hcmp : AtCompare Z B a b) (hm : HasMeet B)
    {u : Charts Z} {v : Charts B} (p : CircleGrid u v hz hy k₀ a b)
    (hr : 0 ≤ r) (hab : r*a < b) : EventuallyFloor (plainBlocks Z B) r :=
  rate_of_level_grid hz hy hnz hny h₀ h₁ ha hb hcmp hm (level_grid_of_circle p) hr hab


end CircleLimits
#print axioms CircleLimits.PositiveChecks
#print axioms CircleLimits.NegativeChecks
#print axioms CircleLimits.CircleChecks
#print axioms CircleLimits.CircleGrid
#print axioms CircleLimits.level_grid_of_circle
#print axioms CircleLimits.rate_of_circle_grid
