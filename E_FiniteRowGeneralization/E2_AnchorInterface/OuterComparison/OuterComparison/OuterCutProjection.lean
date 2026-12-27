import OuterComparison.OuterCut
import QuantumCommon.OrderSourceSectorBase

/-! The projection cutting out the support of a positive anchor. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {A P Q : Sq I}

theorem outer_cut_projection (ha : IsQuantumState A) :
    ∃ P : Sq I, P.IsHermitian ∧ P * P = P ∧ P * A * P = 0 ∧ supportedIn (1-P) A := by
  obtain ⟨E,t,_,hp,ep,fix,dom,_⟩ := sector_support ha.1
  refine ⟨1-E,?_,?_,?_,?_⟩
  · rw [IsHermitian,conjTranspose_sub,conjTranspose_one,hp.1.eq]
  · rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,ep,sub_self,sub_zero]
  · rw [Matrix.sub_mul,Matrix.one_mul,fix,sub_self,Matrix.zero_mul]
  · rw [sub_sub_cancel]
    exact ⟨t,dom⟩

theorem outer_cut_perp (ha : A.PosSemidef) (hp : P.IsHermitian)
    (hz : P * A * P = 0) : P * A = 0 := by
  have hs := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).1.eq
  have h : P * CFC.sqrt A = 0 := by
    apply Matrix.self_mul_conjTranspose_eq_zero.mp
    rw [conjTranspose_mul,hs,hp.eq,← Matrix.mul_assoc,
      Matrix.mul_assoc P (CFC.sqrt A) (CFC.sqrt A),CFC.sqrt_mul_sqrt_self A ha.nonneg,hz]
  rw [← CFC.sqrt_mul_sqrt_self A ha.nonneg,← Matrix.mul_assoc,h,Matrix.zero_mul]

theorem outer_cut_projection_unique (ha : IsQuantumState A)
    (hp : P.IsHermitian) (ep : P * P = P) (zp : P * A * P = 0) (dp : supportedIn (1-P) A)
    (hq : Q.IsHermitian) (eq : Q * Q = Q) (zq : Q * A * Q = 0) (dq : supportedIn (1-Q) A) :
    P = Q := by
  have p := outer_complement_psd hp ep
  have q := outer_complement_psd hq eq
  have f : (1-Q)*(1-P) = 1-P := domain_fix p ha.1 dp
    (by rw [Matrix.sub_mul,Matrix.one_mul,outer_cut_perp ha.1 hq zq,sub_zero])
  have g : (1-P)*(1-Q) = 1-Q := domain_fix q ha.1 dq
    (by rw [Matrix.sub_mul,Matrix.one_mul,outer_cut_perp ha.1 hp zp,sub_zero])
  have h := congrArg Matrix.conjTranspose g
  rw [conjTranspose_mul,p.1.eq,q.1.eq,f] at h
  exact sub_right_inj.mp h

end QuantumCommon
