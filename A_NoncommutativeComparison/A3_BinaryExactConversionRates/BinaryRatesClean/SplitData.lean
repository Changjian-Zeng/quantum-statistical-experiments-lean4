import SimplePacket

noncomputable section
namespace TraceStates
open JointGrid SingleSign CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {L : Type} {X Y Z : Packet L} {g : Packet L → ℝ} {v : L → ℝ}

structure Parts (X Y Z : Packet L) where
  u : Matrix X.D Y.D ℂ
  w : Matrix X.D Z.D ℂ
  iso : uᴴ * u = 1
  iso' : wᴴ * w = 1
  total : u * uᴴ + w * wᴴ = 1
  first : Links X Y u
  second : Links X Z w

def mass (g : Packet L → ℝ) (X : Packet L) : ℝ := g X / Fintype.card X.D

structure Represents (g : Packet L → ℝ) (X : Packet L) (W : Sq X.D) : Prop where
  pos : W.PosSemidef
  tr : W.trace = (g X : ℂ)
  act : ∀ (Y : Packet L), Simple Y → ∀ T : Matrix X.D Y.D ℂ, Links X Y T →
    W * T = (mass g Y : ℂ) • T

theorem Links.comp {S : Matrix X.D Y.D ℂ} {T : Matrix Y.D Z.D ℂ}
    (a : Links X Y S) (b : Links Y Z T) : Links X Z (S * T) := by
  intro i
  rw [Matrix.mul_assoc,b i,← Matrix.mul_assoc,a i,Matrix.mul_assoc]

theorem Links.star {T : Matrix X.D Y.D ℂ} (a : Links X Y T) : Links Y X Tᴴ := by
  intro i
  have h := congrArg Matrix.conjTranspose (a i)
  rw [conjTranspose_mul,conjTranspose_mul,(X.hp i).1.eq,(Y.hp i).1.eq] at h
  exact h.symm

theorem Parts.card (p : Parts X Y Z) :
    Fintype.card X.D = Fintype.card Y.D + Fintype.card Z.D := by
  have h := congrArg Matrix.trace p.total
  rw [trace_add,trace_mul_comm p.u,trace_mul_comm p.w,p.iso,p.iso',
    trace_one,trace_one,trace_one] at h
  exact_mod_cast h.symm

end TraceStates
#print axioms TraceStates.Parts
#print axioms TraceStates.mass
#print axioms TraceStates.Represents
#print axioms TraceStates.Links.comp
#print axioms TraceStates.Links.star
#print axioms TraceStates.Parts.card
