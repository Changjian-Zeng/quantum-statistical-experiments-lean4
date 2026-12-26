import ProductFrame
import ComplexSpan
import StateLaw

noncomputable section
namespace TraceStates
open JointGrid SingleSign CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {L : Type} {X Y Z : Packet L} {g : Packet L → ℝ} {v : L → ℝ}

variable [Fintype L]

def matrixOf (r : Ordinary v g) (X : Packet L) : Sq X.D :=
  (exists_state r X).choose

theorem represents (r : Ordinary v g) (X : Packet L) :
    Represents g X (matrixOf r X) := (exists_state r X).choose_spec

def evaluate (r : Ordinary v g) (X : Packet L) (A : Sq X.D) : ℂ :=
  (matrixOf r X * A).trace

theorem evaluate_frame (r : Ordinary v g) {U : Matrix X.D Y.D ℂ}
    (u : Links X Y U) (i : Uᴴ * U = 1) {A : Sq X.D} (p : U * Uᴴ = A) :
    evaluate r X A = (g Y : ℂ) := by
  rw [← p]
  exact (represents r X).compress r u i

omit [Fintype L] in
theorem factor_span (A₀ : Sq X.D) (B₀ : Sq Y.D) (W : Sq (X.D × Y.D))
    (step : ∀ (A : Sq X.D) (B : Sq Y.D), A.IsHermitian → A*A=A → Links X X A → B.IsHermitian → B*B=B → Links Y Y B →
      (W * (A ⊗ₖ B)).trace = (A₀ * A).trace * (B₀ * B).trace) {P : Sq X.D} {Q : Sq Y.D}
    (cp : Links X X P) (cq : Links Y Y Q) :
    (W * (P ⊗ₖ Q)).trace = (A₀ * P).trace * (B₀ * Q).trace := by
  refine link_span cp (fun A => (W * (A ⊗ₖ Q)).trace =
    (A₀ * A).trace * (B₀ * Q).trace) ?_ ?_ ?_ ?_
  · simp
  · intro A B ha hb
    rw [Matrix.add_kronecker,Matrix.mul_add,Matrix.mul_add,trace_add,trace_add,add_mul,ha,hb]
  · intro z A ha
    rw [Matrix.smul_kronecker,Matrix.mul_smul,Matrix.mul_smul,trace_smul,trace_smul,ha,smul_mul_assoc]
  intro A ha ia ca
  refine link_span cq (fun B => (W * (A ⊗ₖ B)).trace =
    (A₀ * A).trace * (B₀ * B).trace) ?_ ?_ ?_ ?_
  · simp
  · intro B C hb hc
    rw [Matrix.kronecker_add,Matrix.mul_add,Matrix.mul_add,trace_add,trace_add,mul_add,hb,hc]
  · intro z B hb
    rw [Matrix.kronecker_smul,Matrix.mul_smul,Matrix.mul_smul,trace_smul,trace_smul,hb,mul_smul_comm]
  exact fun B hb ib cb => step A B ha ia ca hb ib cb

theorem evaluate_product (r : Ordinary v g) {P : Sq X.D} {Q : Sq Y.D}
    (cp : Links X X P) (cq : Links Y Y Q) :
    evaluate r (X.prod Y) (P ⊗ₖ Q) = evaluate r X P * evaluate r Y Q := by
  apply factor_span (matrixOf r X) (matrixOf r Y) (matrixOf r (X.prod Y)) _ cp cq
  intro A B ha ia ca hb ib cb
  change evaluate r (X.prod Y) (A ⊗ₖ B) = evaluate r X A * evaluate r Y B
  obtain ⟨D,E,U,V,hU,pU,tU,hV,pV,tV,hi,hp,ht⟩ := product_frame ha ia ca hb ib cb
  rw [evaluate_frame r ht hi hp,evaluate_frame r tU hU pU,evaluate_frame r tV hV pV,
    r.mul,Complex.ofReal_mul]

end TraceStates
#print axioms TraceStates.matrixOf
#print axioms TraceStates.represents
#print axioms TraceStates.evaluate
#print axioms TraceStates.evaluate_frame
#print axioms TraceStates.factor_span
#print axioms TraceStates.evaluate_product
