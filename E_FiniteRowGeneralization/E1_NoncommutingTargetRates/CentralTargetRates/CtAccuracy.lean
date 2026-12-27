import CtStage
import CtControl

namespace CentralTargetRates
open Matrix QuantumCommon QCert BlockDiagMemory Finset Filter Topology CatalystCenterPetz
open scoped MatrixOrder ComplexOrder ENNReal Kronecker
variable {T I J D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : T → Sq I} {Y : T → Sq J}

open scoped Matrix.Norms.L2Operator
variable {G : Type} [Fintype G]

theorem trace_total (P : G → CPMap I J) (hp : ∑ t, (P t).krausSum = 1)
    (A : Sq I) (hA : A.trace = 1) :
    (∑ t, ((P t).apply A).trace.re) = 1 := by
  obtain ⟨Q,hQ,hq⟩ := trim_gather P
  rw [← Complex.re_sum,← Matrix.trace_sum,← hq,Q.apply_trace,hQ,hp,Matrix.one_mul,hA,
    Complex.one_re]

theorem state_op (A : Sq J) (hA : IsQuantumState A) : ‖A‖ ≤ 1 := by
  have h : ‖A‖ ≤ A.trace.re := by
    apply (CStarAlgebra.norm_le_iff_le_algebraMap _ (posSemidef_trace_re_nonneg hA.1)
      hA.1.nonneg).mpr
    simpa only [Algebra.algebraMap_eq_smul_one,Complex.coe_smul] using
      (loewnerLE_iff_le _ _).mp (psd_le_trace_re_smul_one hA.1)
  simpa [hA.2] using h

theorem flag_accuracy (w : G → ℝ) (hw : ∀ t, 0 ≤ w t) (hs : ∑ t, w t = 1)
    (A : Sq J) (ha : IsQuantumState A) (F : G → Sq J) (q c : G → ℝ)
    {ξ : ℝ} (hd : ∀ t, ‖F t - (q t : ℂ) • A‖ ≤ 8*ξ)
    (ht : ∀ t, |(F t).trace.re - q t| ≤ 8*ξ) :
    ‖(∑ t, (w t : ℂ) • (F t + (c t : ℂ) • A)) -
      ((∑ t, w t * ((F t).trace.re + c t) : ℝ) : ℂ) • A‖ ≤ 16*ξ := by
  rw [Complex.ofReal_sum,Finset.sum_smul,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hs' : (∑ t, w t * (16*ξ)) = 16*ξ := by rw [← sum_mul,hs,one_mul]
  refine le_trans ?_ hs'.le
  refine sum_le_sum fun t _ => ?_
  rw [Complex.ofReal_mul,Complex.ofReal_add,mul_smul,← smul_sub,add_smul,
    add_sub_add_right_eq_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw t)]
  refine mul_le_mul_of_nonneg_left ?_ (hw t)
  have ht' : ‖((q t : ℂ) - ((F t).trace.re : ℂ)) • A‖ ≤ 8*ξ := by
    rw [norm_smul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    exact (mul_le_of_le_one_right (abs_nonneg _) (state_op A ha)).trans (ht t)
  rw [sub_smul] at ht'
  exact (norm_sub_le_norm_sub_add_norm_sub _ ((q t : ℂ) • A) _).trans
    ((add_le_add (hd t) ht').trans (by linarith))

end CentralTargetRates
