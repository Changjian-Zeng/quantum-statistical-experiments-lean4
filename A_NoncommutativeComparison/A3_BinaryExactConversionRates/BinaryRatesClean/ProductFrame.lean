import ProjectionFrame
import SplitData

noncomputable section
namespace TraceStates
open JointGrid QCert Matrix
open scoped ComplexOrder MatrixOrder Kronecker

variable {L : Type} {X Y A B : Packet L} {P : Sq X.D} {Q : Sq Y.D}
    {U : Matrix X.D A.D ℂ} {V : Matrix Y.D B.D ℂ}

theorem Links.prod (a : Links X A U) (b : Links Y B V) :
    Links (X.prod Y) (A.prod B) (U ⊗ₖ V) := by
  intro i
  change (U ⊗ₖ V) * (A.val i ⊗ₖ B.val i) = (X.val i ⊗ₖ Y.val i) * (U ⊗ₖ V)
  rw [← mul_kronecker_mul,← mul_kronecker_mul,a i,b i]

theorem frame_iso (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 := by
  rw [conjTranspose_kronecker,← mul_kronecker_mul,hu,hv,one_kronecker_one]

theorem frame_projection (hu : U * Uᴴ = P) (hv : V * Vᴴ = Q) :
    (U ⊗ₖ V) * (U ⊗ₖ V)ᴴ = P ⊗ₖ Q := by
  rw [conjTranspose_kronecker,← mul_kronecker_mul,hu,hv]

theorem product_frame (hp : P.IsHermitian) (ip : P * P = P) (cp : Links X X P)
    (hq : Q.IsHermitian) (iq : Q * Q = Q) (cq : Links Y Y Q) :
    ∃ (A B : Packet L) (U : Matrix X.D A.D ℂ) (V : Matrix Y.D B.D ℂ),
      Uᴴ * U = 1 ∧ U * Uᴴ = P ∧ Links X A U ∧
      Vᴴ * V = 1 ∧ V * Vᴴ = Q ∧ Links Y B V ∧
      (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 ∧ (U ⊗ₖ V) * (U ⊗ₖ V)ᴴ = P ⊗ₖ Q ∧
      Links (X.prod Y) (A.prod B) (U ⊗ₖ V) := by
  obtain ⟨A,U,hu,pu,a⟩ := projection_frame hp ip cp
  obtain ⟨B,V,hv,pv,b⟩ := projection_frame hq iq cq
  exact ⟨A,B,U,V,hu,pu,a,hv,pv,b,frame_iso hu hv,frame_projection pu pv,a.prod b⟩

end TraceStates

#print axioms TraceStates.Links.prod
#print axioms TraceStates.frame_iso
#print axioms TraceStates.frame_projection
#print axioms TraceStates.product_frame
