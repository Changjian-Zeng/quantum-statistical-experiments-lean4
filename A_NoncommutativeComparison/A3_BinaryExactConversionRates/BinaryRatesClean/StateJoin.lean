import SplitData

noncomputable section
namespace TraceStates
open JointGrid SingleSign CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {L : Type} {X Y Z : Packet L} {g : Packet L → ℝ} {v : L → ℝ}

variable {B : Sq Y.D} {C : Sq Z.D}

theorem joint_state (p : Parts X Y Z) (hb : Represents g Y B) (hc : Represents g Z C)
    (a : g X = g Y + g Z) :
    Represents g X (p.u * B * p.uᴴ + p.w * C * p.wᴴ) := by
  refine ⟨(hb.pos.mul_mul_conjTranspose_same p.u).add
    (hc.pos.mul_mul_conjTranspose_same p.w), ?_, ?_⟩
  · rw [trace_add, Matrix.trace_mul_cycle, Matrix.trace_mul_cycle p.w, p.iso, p.iso',
      Matrix.one_mul, Matrix.one_mul, hb.tr,hc.tr,a,Complex.ofReal_add]
  · intro D hd T ht
    have e := hb.act D hd _ (p.first.star.comp ht)
    have f := hc.act D hd _ (p.second.star.comp ht)
    rw [Matrix.add_mul, Matrix.mul_assoc _ p.uᴴ, Matrix.mul_assoc _ p.wᴴ,
      Matrix.mul_assoc p.u B, Matrix.mul_assoc p.w C,e,f,Matrix.mul_smul,Matrix.mul_smul,
      ← smul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul, p.total,Matrix.one_mul]

theorem pass_parts {D : Packet L} (p : Parts X Y Z)
    {A B : Matrix D.D X.D ℂ} (u : A * p.u = B * p.u) (w : A * p.w = B * p.w) : A = B := by
  calc
    A = A * (p.u * p.uᴴ + p.w * p.wᴴ) := by rw [p.total,Matrix.mul_one]
    _ = B := by rw [Matrix.mul_add,← Matrix.mul_assoc,u,← Matrix.mul_assoc A,w,
      Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_add,p.total,Matrix.mul_one]

end TraceStates
#print axioms TraceStates.joint_state
#print axioms TraceStates.pass_parts
