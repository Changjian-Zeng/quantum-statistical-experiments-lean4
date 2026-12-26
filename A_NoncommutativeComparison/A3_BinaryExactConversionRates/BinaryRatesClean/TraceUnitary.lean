import BothConclusion

noncomputable section
namespace SlopeForms
open Matrix QCert JointGrid PeakForms RegularBridge
open scoped MatrixOrder ComplexOrder

variable {L : Type}

theorem trace_transport {F : ∀ W : Packet L, Sq W.D}
    (pos : ∀ W, (F W).PosDef)
    (un : ∀ X Y : Packet L, ∀ U : Matrix Y.D X.D ℂ, Uᴴ * U = 1 → U * Uᴴ = 1 →
      (∀ i, U * X.val i = Y.val i * U) → U * F X = F Y * U)
    (q : ℝ) (X Y : Packet L) {U : Matrix Y.D X.D ℂ}
    (p : Uᴴ * U = 1) (b : U * Uᴴ = 1) (e : ∀ i, U * X.val i = Y.val i * U) :
    traceValue F q X = traceValue F q Y := by
  have m := mass_intertwine (pos X).posSemidef (pos Y).posSemidef (un X Y U p b e) q
  have t := Matrix.trace_mul_comm Uᴴ (U * massPower (F X) q)
  rw [← Matrix.mul_assoc,p,Matrix.one_mul,m,Matrix.mul_assoc,b,Matrix.mul_one] at t
  exact congrArg Complex.re t

end SlopeForms
#print axioms SlopeForms.trace_transport