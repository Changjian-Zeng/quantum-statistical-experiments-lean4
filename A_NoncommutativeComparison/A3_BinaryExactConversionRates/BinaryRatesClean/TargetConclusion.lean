import SectionFamily
import SectionLaws
import SectionScale
noncomputable section
namespace TargetForms
open NearForms CommonForms
open ExteriorPowers RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}
open Filter Topology
open WordFixed RegularBridge WindowBridge ConsumerShift ConsumerResolvent ConsumerColumn

variable {a b : ℕ}

theorem output_compatible {j : JointIndex c} (d : JointData j) (i : d.I)
    (e : d.p i = j.w) : Compatible (outputMap d i) := by
  have n := d.law.left i
  have m := d.law.right i
  exact raised_compatible (F:=overlap (d.N i) (d.M i)) (mul_pos two_pos j.ht)
    (overlap_pos n m) (coupled_add n m) (coupled_unitary n m)
    (fun X _ ht => coupled_scale j.law d.law i e X ht) (coupled_tensor n m)

theorem family_compatible (A : ∀ j : JointIndex c, JointData j) (i : jointDomain A) :
    Compatible (outputs A i) :=
  output_compatible (A i.1) i.2.val i.2.property

theorem family_reading (h : Ordinary c g) (A : ∀ j : JointIndex c, JointData j) :
    VectorReading c (outputs A) :=
  outputs_reading h A (family_compatible A)

def TargetTests (c : L → ℝ) (X Y : Packet L) (a b : ℕ) : Prop :=
  (∀ i, Concentrated c i →
    traceValue (slot i) (∑ j, c j) X ^ a ≤ traceValue (slot i) (∑ j, c j) Y ^ b) ∧
  ((¬ ∃ i, Concentrated c i) →
    ∀ j : JointIndex c, ∃ d : JointData j, ∀ i, d.p i = j.w →
      traceValue (outputMap d i) (∑ l, c l) X ^ a ≤
        traceValue (outputMap d i) (∑ l, c l) Y ^ b)

theorem vector_tests_of_targets (h : Ordinary c g) (p : TargetTests c X Y a b) :
    VectorTests c X Y a b := by
  refine ⟨p.1,fun nc => ?_⟩
  choose A e using p.2 nc
  exact ⟨jointDomain A,outputs A,family_compatible A,family_reading h A,
    fun i => e i.1 i.2.val i.2.property⟩

variable [DecidableEq L] {w : L → ℝ}

def TargetBranches (w : L → ℝ) (X Y : Packet L) (a b : ℕ) : Prop :=
  ∀ (P : L → Prop) [DecidablePred P], (∃ i, P i) →
    ∀ c g, Ordinary c g →
      (PosDegree (selected w P) c →
        TargetTests c (plusInput (trim P X)) (plusInput (trim P Y)) a b) ∧
      (∀ l, NegDegree l (selected w P) c → Expanding g →
        StaticTests c (minusInput l (trim P X)) (minusInput l (trim P Y)) a b)

theorem vectors_of_targets (p : TargetBranches w X Y a b) :
    VectorBranches w X Y a b := by
  intro P dp hp c g h
  obtain ⟨pos, neg⟩ := p P hp c g h
  exact ⟨fun q => vector_tests_of_targets h (pos q),neg⟩

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {r : ℝ} {k₀ : ℕ}

def TargetGrid (u : Charts Z) (v : Charts B)
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i)) (k₀ a b : ℕ) : Prop :=
  ∀ k : ℕ, k₀ ≤ k → ∀ hk : 2 ≤ k, ∃ _ : Fintype (Slots k), ∃ _ : DecidableEq (Slots k),
    TargetBranches (powerAt k) (chartPacket u hz hk) (chartPacket v hy hk) a b

theorem vector_grid_of_targets {u : Charts Z} {v : Charts B}
    {hz : ∀ i, IsQuantumState (Z i)} {hy : ∀ i, IsQuantumState (B i)}
    (p : TargetGrid u v hz hy k₀ a b) : VectorGrid u v hz hy k₀ a b := by
  intro k hk kt
  obtain ⟨f, d, t⟩ := p k hk kt
  exact ⟨f, d, vectors_of_targets t⟩

theorem rate_of_targets [Nonempty G]
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : B 0 * B 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (ha : 0 < a) (hb : 0 < b) (hcmp : AtCompare Z B a b) (hm : HasMeet B)
    {u : Charts Z} {v : Charts B} (p : TargetGrid u v hz hy k₀ a b)
    (hr : 0 ≤ r) (hab : r * a < b) : EventuallyFloor (plainBlocks Z B) r :=
  rate_of_vectors hz hy hnz hny h₀ h₁ ha hb hcmp hm (vector_grid_of_targets p) hr hab
end TargetForms
#print axioms TargetForms.output_compatible
#print axioms TargetForms.family_compatible
#print axioms TargetForms.family_reading
#print axioms TargetForms.TargetTests
#print axioms TargetForms.vector_tests_of_targets
#print axioms TargetForms.TargetBranches
#print axioms TargetForms.vectors_of_targets
#print axioms TargetForms.TargetGrid
#print axioms TargetForms.vector_grid_of_targets
#print axioms TargetForms.rate_of_targets
