import QuantumCommon.AtAngleWord
import QuantumCommon.AtAngleSvd
import QuantumCommon.AtAngleTensor
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert Real
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2000000
variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] {M : Sq I} {s : ℝ}
    {v : D → ℝ} {n : ℕ} {E : D → Sq (Fin n → I)}

def atMoment (M : Sq I) (s : ℝ) := (atAnglePower (M*Mᴴ) (1/s)).trace.re

omit [DecidableEq I] in
theorem atMoment_expand {F : D → Sq I} (h : AtSpectrum (M*Mᴴ) v F) (s : ℝ) :
    atMoment M s = ∑ i, (sqrt (v i))^(1/s) * (F i).trace.re := by
  rw [atMoment,h.power (posSemidef_self_mul_conjTranspose _),atAngleEval,trace_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [trace_smul,smul_eq_mul,Complex.re_ofReal_mul,Real.sqrt_eq_rpow,
    ← Real.rpow_mul (h.pos i).le, show (1:ℝ)/2*(1/s)=1/s/2 by ring]

omit [DecidableEq I] in
theorem atMoment_nonempty {F : D → Sq I} (hm : M ≠ 0) (h : AtSpectrum (M*Mᴴ) v F) :
    Nonempty D := by
  by_contra he
  have : IsEmpty D := not_nonempty_iff.mp he
  exact hm (h.svd_expand.trans (Fintype.sum_empty _))

omit [DecidableEq I] in
theorem atMoment_pos (hm : M ≠ 0) (_hs : 0 < s) : 0 < atMoment M s := by
  obtain ⟨D,fd,v,F,h,_⟩ := atAngle_power_spec (posSemidef_self_mul_conjTranspose M)
  have := atMoment_nonempty hm h
  rw [atMoment_expand h]
  exact Finset.sum_pos (fun i _ => mul_pos (rpow_pos_of_pos (sqrt_pos.mpr (h.pos i)) _)
    (h.svd_pos i)) Finset.univ_nonempty

omit [DecidableEq I] in
theorem atMoment_trace (M : Sq I) (s : ℝ) :
    (atAnglePower (M*Mᴴ) (1/s)).trace = (atMoment M s : ℂ) := by
  obtain ⟨D,fd,v,F,h,_⟩ := atAngle_power_spec (posSemidef_self_mul_conjTranspose M)
  have he (i : D) : (F i).trace = ((F i).trace.re : ℂ) :=
    Complex.ext rfl (Complex.nonneg_iff.mp (atAngle_proj_pos (h.herm i) (h.idem i)).trace_nonneg).2.symm
  rw [atMoment_expand h,h.power (posSemidef_self_mul_conjTranspose _),atAngleEval,
    trace_sum,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [trace_smul,smul_eq_mul,Complex.ofReal_mul,Real.sqrt_eq_rpow,
    ← Real.rpow_mul (h.pos i).le, show (1:ℝ)/2*(1/s)=1/s/2 by ring,← he]

theorem atMoment_tensor (M : Sq I) (_hs : 0 < s) (n : ℕ) :
    atMoment (tensorPowerMat M n) s = (atMoment M s)^n := by
  unfold atMoment
  rw [tensorPowerMat_conjTranspose,tensorPowerMat_mul,
    atAngle_power_tensor (posSemidef_self_mul_conjTranspose M),tensorPowerMat_trace,
    atMoment_trace,← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_re]

theorem atMoment_sum (hs : 0 < s)
    (h : AtSpectrum (tensorPowerMat M n * (tensorPowerMat M n)ᴴ) v E) :
    (atMoment M s)^n = ∑ i, (sqrt (v i))^(1/s) * (E i).trace.re := by
  rw [← atMoment_tensor M hs n,atMoment_expand h]

theorem atMoment_card (hm : M ≠ 0)
    (h : AtSpectrum (tensorPowerMat M n * (tensorPowerMat M n)ᴴ) v E) :
    Nonempty D ∧ Fintype.card D ≤ (n+1)^(Fintype.card I ^ 2) := by
  refine ⟨atMoment_nonempty (atAngle_tensor_nonzero hm n) h,atForward_card ?_ h⟩
  rw [tensorPowerMat_conjTranspose,tensorPowerMat_mul]
  exact arcOrbit_tensor _ _
end QuantumCommon
