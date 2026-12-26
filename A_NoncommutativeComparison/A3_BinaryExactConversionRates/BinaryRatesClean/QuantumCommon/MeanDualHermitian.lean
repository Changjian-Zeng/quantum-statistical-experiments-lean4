import QuantumCommon.MeanDualMetric

/-! The weighted contraction and recovery criterion extend from the
positive cone to the whole real vector space of self-adjoint observables. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1400000
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {R X : Sq I} {S : Sq J} {T : CPTPMap I J} {U : CPTPMap J I}

theorem mean_shift_scale (hr : R.PosDef) (hx : X.IsHermitian) :
    ∃ d : ℝ, 0 < d ∧ (R - (d:ℂ) • X).PosSemidef := by
  let H := (1+X)ᴴ * (1+X)
  have hH : H.PosSemidef := posSemidef_conjTranspose_mul_self _
  have e : H - (2:ℂ) • X = 1 + Xᴴ * X := by
    dsimp [H]
    rw [conjTranspose_add,conjTranspose_one,hx.eq,Matrix.add_mul,Matrix.one_mul,
      Matrix.mul_add,Matrix.mul_one,show (2:ℂ) = 1+1 by norm_num,add_smul,one_smul]
    abel
  have hn : (H-(2:ℂ) • X).PosSemidef := by
    rw [e]
    exact PosSemidef.one.add (posSemidef_conjTranspose_mul_self X)
  obtain ⟨c,hc,h⟩ := mean_psd_scale hr hH
  have b := h.add (hn.smul (show (0:ℂ) ≤ (c:ℂ) by exact_mod_cast hc.le))
  refine ⟨c*2,mul_pos hc zero_lt_two,?_⟩
  rw [smul_sub,smul_smul,← add_sub_assoc,sub_add_cancel] at b
  rwa [Complex.ofReal_mul,Complex.ofReal_ofNat]

theorem mean_contraction_hermitian (h : meanAdjoint T R S U) (hr : R.PosDef) (hs : S.PosDef)
    (hx : X.IsHermitian) :
    meanPair S (T.apply X) (T.apply X) ≤ meanPair R X X := by
  obtain ⟨c,hc,hx'⟩ := mean_shift_scale hr hx
  have hh := mean_contraction_psd h hr hs hx'
  rw [T.apply_sub,h.1,mean_pair_polar,mean_pair_polar,mean_pair_reference hs,
    mean_pair_reference hs,mean_pair_reference hr,mean_pair_reference hr,T.apply_trace,
    T.apply_smul,mean_pair_scale,mean_pair_scale] at hh
  have ht : S.trace.re = R.trace.re := by rw [← h.1,T.apply_trace]
  apply le_of_mul_le_mul_left _ (pow_pos hc 2)
  linarith only [ht,hh]

theorem mean_residual_bound_hermitian (h : meanAdjoint T R S U) (hr : R.PosDef) (hs : S.PosDef)
    (hx : X.IsHermitian) :
    meanPair R (X-U.apply (T.apply X)) (X-U.apply (T.apply X)) ≤
      meanPair R X X - meanPair S (T.apply X) (T.apply X) := by
  rw [mean_difference h]
  linarith only [mean_contraction_hermitian (mean_adjoint_flip h) hs hr (T.apply_isHermitian hx)]

theorem mean_recovery_iff_hermitian (h : meanAdjoint T R S U) (hr : R.PosDef) (hs : S.PosDef)
    (hx : X.IsHermitian) :
    U.apply (T.apply X) = X ↔
      meanPair S (T.apply X) (T.apply X) = meanPair R X X := by
  constructor
  · intro e
    rw [h.2.2,e]
  · intro e
    have hm := hx.sub (U.apply_isHermitian (T.apply_isHermitian hx))
    have hz := mean_residual_bound_hermitian h hr hs hx
    rw [e,sub_self] at hz
    exact (sub_eq_zero.mp (mean_pair_zero hr hm
      (le_antisymm hz (mean_pair_pos hr hm)))).symm

theorem mean_metric_data_hermitian (T : CPTPMap I J) (hr : R.PosDef) (hs : (T.apply R).PosDef)
    (hx : X.IsHermitian) :
    meanPair (T.apply R) (T.apply X) (T.apply X) ≤ meanPair R X X := by
  obtain ⟨U,h⟩ := mean_petz_exists T hr hs rfl
  exact mean_contraction_hermitian h hr hs hx

end QuantumCommon
