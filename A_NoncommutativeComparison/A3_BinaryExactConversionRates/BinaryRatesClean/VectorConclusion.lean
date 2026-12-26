import SymbolCharacter
noncomputable section
namespace CommonForms
open NearForms
open ExteriorPowers RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}
open Filter Topology
open WordFixed RegularBridge WindowBridge ConsumerShift ConsumerResolvent ConsumerColumn

def VectorReading {I : Type*} (c : L → ℝ) (M : I → ∀ W : Packet L, Sq W.D) : Prop :=
  ∀ X Y : Packet L, Nonempty X.D → Nonempty Y.D → ∀ z θ : ℝ, 0 < θ → θ ≤ 1 →
    ∀ s : ℂ, (exp z)^θ ≤ ‖s‖ → VectorWitness c X Y θ s → ∀ t : ℝ, t < z →
      ∃ i, exp t * topValue (M i) 1 Y ≤ topValue (M i) 1 X

theorem dual_of_vectors {I : Type*} {M : I → ∀ W : Packet L, Sq W.D}
    (h : Ordinary c g) (r : VectorReading c M) : DualReading c M :=
  dual_reading_of_vectors (fun _ _ _ _ z _ _ _ p => common_power h (exp_pos z) p) r

variable {a b : ℕ}

def VectorTests (c : L → ℝ) (X Y : Packet L) (a b : ℕ) : Prop :=
  (∀ i, Concentrated c i →
    traceValue (slot i) (∑ j, c j) X ^ a ≤ traceValue (slot i) (∑ j, c j) Y ^ b) ∧
  ((¬ ∃ i, Concentrated c i) →
    ∃ (I : Type) (M : I → ∀ W : Packet L, Sq W.D),
      (∀ i, Compatible (M i)) ∧ VectorReading c M ∧
      ∀ i, traceValue (M i) (∑ j, c j) X ^ a ≤ traceValue (M i) (∑ j, c j) Y ^ b)

theorem dual_tests_of_vectors (h : Ordinary c g) (p : VectorTests c X Y a b) :
    DualTests c X Y a b := by
  refine ⟨p.1,fun nc => ?_⟩
  obtain ⟨I,M,m,s,q⟩ := p.2 nc
  exact ⟨I,M,m,dual_of_vectors h s,q⟩

variable [DecidableEq L] {w : L → ℝ}

def VectorBranches (w : L → ℝ) (X Y : Packet L) (a b : ℕ) : Prop :=
  ∀ (P : L → Prop) [DecidablePred P], (∃ i, P i) →
    ∀ c g, Ordinary c g →
      (PosDegree (selected w P) c →
        VectorTests c (plusInput (trim P X)) (plusInput (trim P Y)) a b) ∧
      (∀ l, NegDegree l (selected w P) c → Expanding g →
        StaticTests c (minusInput l (trim P X)) (minusInput l (trim P Y)) a b)

theorem static_of_vectors (p : VectorBranches w X Y a b) :
    StaticBranches w X Y a b := by
  intro P dp hp c g h
  obtain ⟨pos, neg⟩ := p P hp c g h
  exact ⟨fun q => dual_tests_of_vectors h (pos q),neg⟩

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {r : ℝ} {k₀ : ℕ}

def VectorGrid (u : Charts Z) (v : Charts B)
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i)) (k₀ a b : ℕ) : Prop :=
  ∀ k : ℕ, k₀ ≤ k → ∀ hk : 2 ≤ k, ∃ _ : Fintype (Slots k), ∃ _ : DecidableEq (Slots k),
    VectorBranches (powerAt k) (chartPacket u hz hk) (chartPacket v hy hk) a b

theorem static_grid_of_vectors {u : Charts Z} {v : Charts B}
    {hz : ∀ i, IsQuantumState (Z i)} {hy : ∀ i, IsQuantumState (B i)}
    (p : VectorGrid u v hz hy k₀ a b) : StaticGrid u v hz hy k₀ a b := by
  intro k hk kt
  obtain ⟨f, d, t⟩ := p k hk kt
  exact ⟨f, d, static_of_vectors t⟩

theorem rate_of_vectors [Nonempty G]
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : B 0 * B 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (ha : 0 < a) (hb : 0 < b) (hcmp : AtCompare Z B a b) (hm : HasMeet B)
    {u : Charts Z} {v : Charts B} (p : VectorGrid u v hz hy k₀ a b)
    (hr : 0 ≤ r) (hab : r * a < b) : EventuallyFloor (plainBlocks Z B) r :=
  rate_of_static hz hy hnz hny h₀ h₁ ha hb hcmp hm (static_grid_of_vectors p) hr hab
end CommonForms
#print axioms CommonForms.VectorReading
#print axioms CommonForms.dual_of_vectors
#print axioms CommonForms.VectorTests
#print axioms CommonForms.dual_tests_of_vectors
#print axioms CommonForms.VectorBranches
#print axioms CommonForms.static_of_vectors
#print axioms CommonForms.VectorGrid
#print axioms CommonForms.static_grid_of_vectors
#print axioms CommonForms.rate_of_vectors
