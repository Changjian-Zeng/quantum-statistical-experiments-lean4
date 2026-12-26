import FullLabelScale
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

variable {a b : ℕ}

abbrev Criterion := ∀ {K : Type} [Fintype K] {J : Type},
  (J → K → ℝ) → (J → ∀ W : Packet K, Sq W.D) → Prop

def diskInput : Criterion := fun p N => DiskChecks p N
def lineInput : Criterion := fun p N => LineChecks p N
def labelInput : Criterion := fun _ N => Readings N

def Sufficient (H : Criterion) : Prop :=
  ∀ {K : Type} [Fintype K] {J : Type} {v : K → ℝ} {p : J → K → ℝ}
    {N M : J → ∀ W : Packet K, Sq W.D},
    0 < ∑ i,v i → CircleLaw v p N M → H p N → StaticChecks p N

theorem disks_suffice : Sufficient diskInput := by
  intro K f J v p N M hd d h
  exact static_of_disks hd d h

theorem lines_suffice : Sufficient lineInput := by
  intro K f J v p N M hd d h
  exact static_of_checks hd d (surface_of_lines hd d h)

theorem labels_suffice : Sufficient labelInput := by
  intro K f J v p N M hd d h
  exact static_of_disks hd d (disks_of_readings hd d h)

def ConcentratedTest (c : L → ℝ) (X Y : Packet L) (a b : ℕ) : Prop :=
  ∀ i, RayForms.Concentrated c i →
    traceValue (RayForms.slot i) (∑ j, c j) X ^ a ≤ traceValue (RayForms.slot i) (∑ j, c j) Y ^ b

def JointTests (H : Criterion) (c : L → ℝ) (X Y : Packet L) (a b : ℕ) : Prop :=
  ConcentratedTest c X Y a b ∧
  ((¬ ∃ i, RayForms.Concentrated c i) → ∀ j : JointIndex c,
    ∃ (I : Type) (p : I → Pairs L → ℝ) (N M : I → ∀ W : Packet (Pairs L), Sq W.D),
      CircleLaw j.w p N M ∧ H p N ∧ ∀ i, p i = j.w →
        traceValue (raisedRead (2*j.θ) (overlap (N i) (M i))) (∑ l,c l) X ^ a ≤
        traceValue (raisedRead (2*j.θ) (overlap (N i) (M i))) (∑ l,c l) Y ^ b)

def SingleTests (H : Criterion) (c : L → ℝ) (X Y : Packet L) (a b : ℕ) : Prop :=
  ConcentratedTest c X Y a b ∧
  ((¬ ∃ i, RayForms.Concentrated c i) →
    ∃ (I : Type) (p : I → L → ℝ) (N M : I → ∀ W : Packet L, Sq W.D),
      CircleLaw c p N M ∧ H p N ∧ ∀ i, p i = degreePart c →
        traceValue (M i) (∑ l,c l) X ^ a ≤ traceValue (M i) (∑ l,c l) Y ^ b)

variable {H : Criterion}

theorem target_from_joint (s : Sufficient H) (q : JointTests H c X Y a b) :
    TargetTests c X Y a b := by
  refine ⟨q.1,fun nc j => ?_⟩
  obtain ⟨I,p,N,M,d,h,t⟩ := q.2 nc j
  have hd : 0 < ∑ l,j.w l := by rw [j.law.2.1]; exact one_pos
  exact ⟨⟨I,p,N,M,d,s hd d h⟩,t⟩

theorem static_from_single (s : Sufficient H) (hd : 0 < ∑ i,c i) (q : SingleTests H c X Y a b) :
    StaticTests c X Y a b := by
  refine ⟨q.1,fun nc => ?_⟩
  obtain ⟨I,p,N,M,d,h,t⟩ := q.2 nc
  exact ⟨I,p,N,M,d,s hd d h,t⟩
end DiskForms
#print axioms DiskForms.Criterion
#print axioms DiskForms.diskInput
#print axioms DiskForms.lineInput
#print axioms DiskForms.labelInput
#print axioms DiskForms.Sufficient
#print axioms DiskForms.disks_suffice
#print axioms DiskForms.lines_suffice
#print axioms DiskForms.labels_suffice
#print axioms DiskForms.ConcentratedTest
#print axioms DiskForms.JointTests
#print axioms DiskForms.SingleTests
#print axioms DiskForms.target_from_joint
#print axioms DiskForms.static_from_single
