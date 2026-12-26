import FrequencyPair
import SingleOrder
import JointTracePower
noncomputable section
namespace SlopeForms
open DiskForms
open TargetForms SphereCalculus SphereMoments CircleLimits
open NearForms CommonForms
open ExteriorPowers RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}
open Filter Topology

structure RowFamily (K : Type) where
  I : Type
  p : I → K → ℝ
  N : I → ∀ W : Packet K, Sq W.D
  M : I → ∀ W : Packet K, Sq W.D

abbrev System := ∀ K : Type, RowFamily K

def Valid (A : RowFamily L) : Prop :=
  ∀ w : L → ℝ, (∀ i, 0 ≤ w i) → (∑ i,w i) = 1 →
    CircleLaw w A.p A.N A.M ∧ StaticChecks A.p A.N

def Certified (T : System) : Prop :=
  ∀ (K : Type) [Fintype K] [Nonempty K], Valid (T K)

theorem certify {T : System}
    (d : ∀ (K : Type) [Fintype K] [Nonempty K], ∀ w : K → ℝ, (∀ i, 0 ≤ w i) →
      (∑ i,w i) = 1 → CircleLaw w (T K).p (T K).N (T K).M)
    (b : ∀ (K : Type) [Fintype K] [Nonempty K], Readings (T K).N) : Certified T := by
  intro K f n w hw hs
  have h := d K w hw hs
  exact ⟨h,labels_suffice (by rw [hs]; exact one_pos) h (b K)⟩

def AtSlope (R : ℝ) (F : ∀ W : Packet L, Sq W.D) (q : ℝ) (X Y : Packet L) : Prop :=
  R * (-Real.log (traceValue F q Y)) ≤ -Real.log (traceValue F q X)

def JointRows (A : RowFamily (Pairs L)) (w : L → ℝ) (R : ℝ) (X Y : Packet L) : Prop :=
  ∀ i, (∀ l, 0 < pairMass (A.p i) l) →
    AtSlope R (TargetForms.overlap (A.N i) (A.M i)) (pairOrder w (A.p i)) X Y

def SingleRows [DecidableEq L] (A : RowFamily L) (b : L) (w : L → ℝ) (R : ℝ)
    (X Y : Packet L) : Prop :=
  ∀ i, (∀ l, l ≠ b → 0 < A.p i l) → AtSlope R (A.M i) (singleOrder b w (A.p i)) X Y

def SignedRows [DecidableEq L] (T : System) (w : L → ℝ) (R : ℝ) (X Y : Packet L) : Prop :=
  ((∀ l, 0 < w l) → JointRows (T (Pairs L)) w R (plusInput X) (plusInput Y)) ∧
  (∀ b, w b < 0 → (∀ l, l ≠ b → 0 < w l) →
    SingleRows (T L) b w R (minusInput b X) (minusInput b Y))

end SlopeForms
#print axioms SlopeForms.RowFamily
#print axioms SlopeForms.System
#print axioms SlopeForms.Valid
#print axioms SlopeForms.Certified
#print axioms SlopeForms.certify
#print axioms SlopeForms.AtSlope
#print axioms SlopeForms.JointRows
#print axioms SlopeForms.SingleRows
#print axioms SlopeForms.SignedRows
