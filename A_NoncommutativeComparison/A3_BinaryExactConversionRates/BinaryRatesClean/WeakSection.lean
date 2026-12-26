import WeakPath
import QuantumCommon.Section

noncomputable section
namespace ArcRates
open QuantumCommon Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000

variable {G : Type} [Fintype G] [DecidableEq G] {ρ σ P Q : Sq G}

def fill (Q A : Sq G) : Sq G := Q*A*Q + (1-Q)

theorem weak_section (hr : ρ.PosSemidef) :
    ∃ P L : Sq G, P = ρ * L ∧ P.IsHermitian ∧ P * P = P ∧ P * ρ = ρ ∧
      (ρ + (1-P)).PosDef := by
  obtain ⟨L,hL,h⟩ := orthogonalSection ρ
  let P := ρ * L
  have hp : P.IsHermitian := by
    change Pᴴ * P = P at h
    have e := congrArg Matrix.conjTranspose h
    rw [conjTranspose_mul,conjTranspose_conjTranspose,h] at e
    exact e.symm
  have idp : P*P = P := by
    change Pᴴ * P = P at h
    rwa [hp.eq] at h
  have p : P*ρ = ρ := hL
  have r : ρ * P = ρ := by
    simpa only [conjTranspose_mul,hp.eq,hr.1.eq] using congrArg Matrix.conjTranspose p
  refine ⟨P,L,rfl,hp,idp,p,?_⟩
  have nn : (1-P).PosSemidef := by
    have t := Matrix.posSemidef_conjTranspose_mul_self (1-P)
    rwa [conjTranspose_sub,conjTranspose_one,hp.eq,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub,Matrix.mul_one,idp,sub_self,sub_zero] at t
  apply (hr.add nn).posDef_iff_isUnit.mpr
  apply isUnit_of_mul_isUnit_left (y := P * L + (1-P))
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,← Matrix.mul_assoc,r,
    show ρ * L = P from rfl,Matrix.mul_sub,Matrix.mul_one,r,sub_self,add_zero,
    ← Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,idp,sub_self,Matrix.zero_mul,
    zero_add,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,idp,
    sub_self,sub_zero,add_sub_cancel]
  exact isUnit_one

theorem weak_sections (hr : ρ.PosSemidef) (hs : σ.PosSemidef) :
    ∃ P Q : Sq G, P.IsHermitian ∧ P * P = P ∧ P * σ = σ ∧
      (σ + (1-P)).PosDef ∧ Q.IsHermitian ∧ Q*Q = Q ∧ P*Q = 0 ∧
      (P+Q)*ρ = ρ ∧ (fill Q ρ).PosDef := by
  obtain ⟨P,_,_,hp,pp,ps,pd⟩ := weak_section hs
  let R := 1-P
  have r : R.IsHermitian := Matrix.isHermitian_one.sub hp
  have pc : P*R = 0 := by rw [show R = 1-P from rfl,Matrix.mul_sub,Matrix.mul_one,pp,sub_self]
  have hc : (R*ρ*R).PosSemidef := by
    simpa only [r.eq] using hr.mul_mul_conjTranspose_same R
  obtain ⟨Q,L,q,hq,qq,qc,qd⟩ := weak_section hc
  have pq : P*Q = 0 := by
    rw [q,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,pc,
      Matrix.zero_mul,Matrix.zero_mul,Matrix.zero_mul]
  have qp : Q*P = 0 := by
    simpa only [conjTranspose_mul,hp.eq,hq.eq,conjTranspose_zero] using
      congrArg Matrix.conjTranspose pq
  have qr : Q*R = Q := by rw [show R = 1-P from rfl,Matrix.mul_sub,Matrix.mul_one,qp,sub_zero]
  have rq : R*Q = Q := by rw [show R = 1-P from rfl,Matrix.sub_mul,Matrix.one_mul,pq,sub_zero]
  have e : Q*ρ*Q = R*ρ*R := by
    have t := congrArg Matrix.conjTranspose qc
    rw [conjTranspose_mul,hc.1.eq,hq.eq] at t
    have v := congrArg (fun M : Sq G => M*Q) qc
    change Q * (R*ρ*R) * Q = _ at v
    rwa [t,← Matrix.mul_assoc,← Matrix.mul_assoc,qr,Matrix.mul_assoc _ R,rq] at v
  refine ⟨P,Q,hp,pp,ps,pd,hq,qq,pq,?_,by rwa [fill,e]⟩
  have z : (R-Q)*ρ*R = 0 := by
    rw [Matrix.sub_mul,Matrix.sub_mul]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,qr] at qc
    exact sub_eq_zero.mpr qc.symm
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hr.nonneg
  rw [Matrix.star_eq_conjTranspose] at hB
  have v : B * (R-Q) = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [conjTranspose_mul,conjTranspose_sub,r.eq,hq.eq,Matrix.mul_assoc,← Matrix.mul_assoc Bᴴ,
      ← hB,← Matrix.mul_assoc]
    have tz : (R-Q)*ρ*Q = 0 := by
      conv_lhs => rhs; rw [← rq]
      rw [← Matrix.mul_assoc,z,Matrix.zero_mul]
    rw [Matrix.mul_sub,z,tz,sub_zero]
  have w := congrArg Matrix.conjTranspose v
  rw [conjTranspose_mul,conjTranspose_sub,r.eq,hq.eq,conjTranspose_zero] at w
  have u : (R-Q) * ρ = 0 := by rw [hB,← Matrix.mul_assoc,w,Matrix.zero_mul]
  rw [show R = 1-P from rfl,sub_sub,Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at u
  exact u.symm

end ArcRates
#print axioms ArcRates.fill
#print axioms ArcRates.weak_section
#print axioms ArcRates.weak_sections
