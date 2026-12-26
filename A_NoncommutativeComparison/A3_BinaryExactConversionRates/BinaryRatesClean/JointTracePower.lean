import BothConclusion

noncomputable section
namespace SlopeForms
open Matrix QCert JointGrid CongruentForms PeakForms TargetForms
open CircleLimits RegularBridge WindowBridge
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1100000

variable {L : Type}

theorem joint_trace_power {a q : ℝ} {F : ∀ W : Packet L, Sq W.D}
    (h : ∀ W, (F W).PosDef) (X : Packet L) :
    traceValue (raisedRead a F) q X = traceValue F (q / a) X := by
  obtain ⟨P,x,p,hx,e⟩ := mass_spectrum (h X)
  have v : (fun i => (x i ^ a⁻¹) ^ q) = fun i => x i ^ (q / a) := by
    funext i
    rw [← Real.rpow_mul (hx i).le,div_eq_mul_inv,mul_comm a⁻¹]
  have b : ∀ i, 0 < x i ^ a⁻¹ := fun i => Real.rpow_pos_of_pos (hx i) _
  unfold traceValue raisedRead
  rw [← e,mass_power p hx a⁻¹,mass_power p b q,mass_power p hx (q / a),v]

theorem overlap_trace_power [Fintype L] {a q : ℝ} {J : Type*}
    {w : Pairs L → ℝ} {p : J → Pairs L → ℝ}
    {N M : J → ∀ W : Packet (Pairs L), Sq W.D}
    (d : CircleLaw w p N M) (i : J) (X : Packet L) :
    traceValue (raisedRead a (overlap (N i) (M i))) q X =
      traceValue (overlap (N i) (M i)) (q / a) X :=
  joint_trace_power (overlap_pos (d.left i) (d.right i)) X

end SlopeForms
#print axioms SlopeForms.joint_trace_power
#print axioms SlopeForms.overlap_trace_power