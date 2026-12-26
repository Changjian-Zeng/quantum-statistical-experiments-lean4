import QuantumDivergenceIdentification.States
import BinaryRatesClean

noncomputable section
namespace QuantumDivergenceIdentification
open DivergenceBarycenter NestOrder Set
open scoped ENNReal

open Matrix QuantumCommon QCert BlockDiagMemory NestTensor
open scoped Kronecker MatrixOrder ComplexOrder

open WordFixed Real
set_option maxHeartbeats 1300000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : Sq I} {B : Sq J}

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem kron_sums {U V : Type} [Fintype U] [Fintype V] (P : U → Sq I) (Q : V → Sq J) :
    (∑ i, P i) ⊗ₖ (∑ j, Q j) = ∑ i, ∑ j, P i ⊗ₖ Q j := by
  ext a b : 1
  simp [Matrix.sum_apply,kroneckerMap_apply,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

omit [DecidableEq I] [DecidableEq J] in
theorem power_kron (ha : A.PosSemidef) (hb : B.PosSemidef) (x : ℝ) :
    atAnglePower (A ⊗ₖ B) x = atAnglePower A x ⊗ₖ atAnglePower B x := by
  obtain ⟨U,_,u,P,hp,ep⟩ := atAngle_power_spec ha
  obtain ⟨V,_,v,Q,hq,eq⟩ := atAngle_power_spec hb
  obtain ⟨W,_,w,T,ht,et⟩ := atAngle_power_spec (ha.kronecker hb)
  have hh : ((∑ i, P i) ⊗ₖ (∑ j, Q j)).IsHermitian := by
    rw [Matrix.IsHermitian,conjTranspose_kronecker,hp.sumH.eq,hq.sumH.eq]
  have l := ht.eval_support_right hh (by rw [← mul_kronecker_mul,hp.support,hq.support]) x
  have r : (atAngleEval u P x ⊗ₖ atAngleEval v Q x) * ((∑ i, P i) ⊗ₖ (∑ j, Q j)) =
      atAngleEval u P x ⊗ₖ atAngleEval v Q x := by
    rw [← mul_kronecker_mul,hp.eval_support_right hp.sumH hp.support,
      hq.eval_support_right hq.sumH hq.support]
  rw [et,ep,eq,← l,← r,kron_sums,Matrix.mul_sum,Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum,Matrix.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ht.eval_left (mul_pos (hp.pos i) (hq.pos j))
    (by rw [← mul_kronecker_mul,hp.eig,hq.eig,smul_kronecker,kronecker_smul,
      smul_smul,Complex.ofReal_mul]),← mul_kronecker_mul,
    hp.eval_left (hp.pos i) (hp.eig i),hq.eval_left (hq.pos j) (hq.eig j),
    smul_kronecker,kronecker_smul,smul_smul,Real.mul_rpow (hp.pos _).le (hq.pos _).le,
    Complex.ofReal_mul]

theorem angle_zero (ha : A.PosSemidef) : atAnglePower A 0 = binFlagProj A := by
  obtain ⟨_,_,_,_,h⟩ := atAngle_spectrum ha
  exact (h.power_zero ha).trans (spectrum_support h)

theorem projection_kron (ha : A.PosSemidef) (hb : B.PosSemidef) :
    binFlagProj (A ⊗ₖ B) = binFlagProj A ⊗ₖ binFlagProj B := by
  rw [← angle_zero (ha.kronecker hb),power_kron ha hb,angle_zero ha,angle_zero hb]

omit [DecidableEq I] in
theorem angle_scale (ha : A.PosSemidef) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    atAnglePower (c • A) x = c^(x/2) • atAnglePower A x := by
  obtain ⟨U,_,u,P,hp,ep⟩ := atAngle_power_spec ha
  have h : AtSpectrum (c • A) (fun i => c*u i) P := by
    refine ⟨fun i => mul_pos hc (hp.pos i),fun i j h => hp.inj (mul_left_cancel₀ hc.ne' h),
      hp.herm,hp.idem,hp.ne,hp.orth,?_⟩
    simp only [Complex.ofReal_mul,mul_smul,← Finset.smul_sum,hp.expand]
    rw [Complex.coe_smul]
  rw [h.power (ha.smul hc.le),ep]
  simp only [atAngleEval,Real.mul_rpow hc.le (hp.pos _).le,Complex.ofReal_mul,
    mul_smul,Complex.coe_smul,Finset.smul_sum]

end QuantumDivergenceIdentification
