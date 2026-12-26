import QuantumCommon.MeanDualPetz
import QuantumCommon.MeanContraction
import QuantumCommon.OrderDomain

/-! The order-interval restriction is unnecessary for positive inputs.
The contraction is homogeneous and the recovery channel is independent
of the input scale. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1400000
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {R X : Sq I} {S : Sq J} {T : CPTPMap I J} {U : CPTPMap J I}

theorem mean_psd_scale (hr : R.PosDef) (hx : X.PosSemidef) :
    ∃ c : ℝ, 0 < c ∧ (R - (c:ℂ) • X).PosSemidef := by
  have ht : LinearMap.range R.mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr (Matrix.mulVec_surjective_iff_isUnit.mpr hr.isUnit)
  obtain ⟨t,h⟩ := domain_of_range hx hr.posSemidef (by rw [ht]; exact le_top)
  refine ⟨Real.exp (-t),Real.exp_pos _,?_⟩
  have hh := h.smul (show (0:ℂ) ≤ (Real.exp (-t):ℂ) by exact_mod_cast (Real.exp_pos _).le)
  rwa [tiltRow,smul_sub,smul_smul,← Complex.ofReal_mul,← Real.exp_add,neg_add_cancel,
    Real.exp_zero,Complex.ofReal_one,one_smul] at hh

theorem mean_pair_scale (R X : Sq I) (c : ℝ) :
    meanPair R ((c:ℂ) • X) ((c:ℂ) • X) = c^2 * meanPair R X X := by
  unfold meanPair
  simp only [Matrix.mul_smul,Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,sq,mul_assoc]

theorem mean_contraction_psd (h : meanAdjoint T R S U) (hr : R.PosDef) (hs : S.PosDef)
    (hx : X.PosSemidef) :
    meanPair S (T.apply X) (T.apply X) ≤ meanPair R X X := by
  obtain ⟨c,hc,hd⟩ := mean_psd_scale hr hx
  have hu := mean_contraction h hr hs (hx.smul (show (0:ℂ) ≤ (c:ℂ) by exact_mod_cast hc.le)) hd
  rw [T.apply_smul,mean_pair_scale,mean_pair_scale] at hu
  exact le_of_mul_le_mul_left hu (pow_pos hc 2)

theorem mean_residual_bound_psd (h : meanAdjoint T R S U) (hr : R.PosDef) (hs : S.PosDef)
    (hx : X.PosSemidef) :
    meanPair R (X-U.apply (T.apply X)) (X-U.apply (T.apply X)) ≤
      meanPair R X X - meanPair S (T.apply X) (T.apply X) := by
  rw [mean_difference h]
  linarith only [mean_contraction_psd (mean_adjoint_flip h) hs hr (T.apply_posSemidef hx)]

theorem mean_recovery_iff_psd (h : meanAdjoint T R S U) (hr : R.PosDef) (hs : S.PosDef)
    (hx : X.PosSemidef) :
    U.apply (T.apply X) = X ↔
      meanPair S (T.apply X) (T.apply X) = meanPair R X X := by
  constructor
  · intro e
    rw [h.2.2,e]
  · intro e
    have hm := hx.1.sub (U.apply_posSemidef (T.apply_posSemidef hx)).1
    have hz := mean_residual_bound_psd h hr hs hx
    rw [e,sub_self] at hz
    exact (sub_eq_zero.mp (mean_pair_zero hr hm
      (le_antisymm hz (mean_pair_pos hr hm)))).symm

theorem mean_metric_data (T : CPTPMap I J) (hr : R.PosDef) (hs : (T.apply R).PosDef)
    (hx : X.PosSemidef) :
    meanPair (T.apply R) (T.apply X) (T.apply X) ≤ meanPair R X X := by
  obtain ⟨U,h⟩ := mean_petz_exists T hr hs rfl
  exact mean_contraction_psd h hr hs hx

end QuantumCommon
