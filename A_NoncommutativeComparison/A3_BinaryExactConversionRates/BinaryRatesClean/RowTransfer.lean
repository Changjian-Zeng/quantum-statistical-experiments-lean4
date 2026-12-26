import RowCriterion
import JointPeakSlope
import SinglePeakSlope
import SlopeFromPeak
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

variable {R : ℝ} {w : L → ℝ}

theorem joint_at_weight {A : RowFamily (Pairs L)} (v : Valid A)
    (h : PosDegree w c) (p : JointRows A w R X Y) (j : JointIndex c) :
    ∃ d : JointData j, ∀ i, d.p i = j.w → AtSlope R (outputMap d i) (∑ l,c l) X Y := by
  obtain ⟨d,s⟩ := v j.w j.law.1 j.law.2.1
  refine ⟨⟨A.I,A.p,A.N,A.M,d,s⟩,?_⟩
  intro i e
  change A.p i = j.w at e
  obtain ⟨hm,eq⟩ := pair_order h j
  have a := p i (by rw [e]; exact hm)
  rw [e,eq] at a
  change AtSlope R (raisedRead (2*j.θ) (TargetForms.overlap (A.N i) (A.M i))) _ _ _
  rw [AtSlope,overlap_trace_power d,overlap_trace_power d]
  exact a

theorem joint_transfer [Nonempty X.D] [Nonempty Y.D] {A : RowFamily (Pairs L)}
    (v : Valid A) (h : Ordinary c g) (d : PosDegree w c) (p : JointRows A w R X Y) :
    R * (-Real.log (g Y)) ≤ -Real.log (g X) := by
  obtain ⟨I,M,m,pk,q⟩ := joint_peak_witness (X:=X) (Y:=Y) (R:=R) h (joint_at_weight v d p)
  exact slope_from_peak h m pk q

variable [DecidableEq L] {b : L}

theorem single_at_weight {A : RowFamily L} (v : Valid A)
    (h : NegDegree b w c) (p : SingleRows A b w R X Y) :
    CircleLaw c A.p A.N A.M ∧ StaticChecks A.p A.N ∧
    ∀ i, A.p i = degreePart c → AtSlope R (A.M i) (∑ l,c l) X Y := by
  obtain ⟨f,_,t,eq⟩ := single_frequency h
  obtain ⟨d,s⟩ := v (degreePart c) (neg_degree_parts h).2.1 t
  refine ⟨circle_reweight d (freq_normalized t),s,fun i e => ?_⟩
  have a := p i (by rw [e]; exact f)
  rw [e,singleOrder,← eq] at a
  exact a

theorem single_transfer [Nonempty X.D] [Nonempty Y.D] {A : RowFamily L}
    (v : Valid A) (h : Ordinary c g) (e : Expanding g) (d : NegDegree b w c)
    (p : SingleRows A b w R X Y) : R * (-Real.log (g Y)) ≤ -Real.log (g X) := by
  obtain ⟨a,s,t⟩ := single_at_weight v d p
  obtain ⟨I,M,m,pk,q⟩ := single_peak_witness (X:=X) (Y:=Y) (R:=R) h e a s t
  exact slope_from_peak h m pk q

theorem signed_transfer [Nonempty L] [Nonempty X.D] [Nonempty Y.D]
    {T : System} {F : Packet L → Packet L} (v : Certified T)
    (p : SignedRows T w R X Y) (h : Admissible w c g F) :
    R * (-Real.log (g (F Y))) ≤ -Real.log (g (F X)) := by
  rcases h with ⟨h,⟨d,rfl⟩|⟨b,d,e,rfl⟩⟩
  · have : Nonempty (plusInput X).D := ‹Nonempty X.D›
    have : Nonempty (plusInput Y).D := ‹Nonempty Y.D›
    exact joint_transfer (v (Pairs L)) h d (p.1 d.1)
  · have : Nonempty (minusInput b X).D := ‹Nonempty X.D›
    have : Nonempty (minusInput b Y).D := ‹Nonempty Y.D›
    exact single_transfer (v L) h e d (p.2 b d.1 d.2.1)

end SlopeForms
#print axioms SlopeForms.joint_at_weight
#print axioms SlopeForms.joint_transfer
#print axioms SlopeForms.single_at_weight
#print axioms SlopeForms.single_transfer
#print axioms SlopeForms.signed_transfer
