import QuantumCommon.MeanDualPetz

noncomputable section
namespace OrderFamily
open Matrix QuantumCommon QCert BlockDiagMemory
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1400000

variable {I J L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A Q : Sq I} {B R : Sq J}

theorem inverse_square (h : A.PosDef) :
    mpow A (-1/2) * mpow A (-1/2) = A⁻¹ := by
  obtain ⟨p,q,_,_⟩ := mean_sqrt_products h
  symm
  apply Matrix.inv_eq_right_inv
  conv_lhs => lhs; rw [← p]
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (mpow A (1/2)) (mpow A (-1/2)),q,
    Matrix.one_mul,q]

theorem relative_trace {H : Sq I} (hh : H.PosSemidef) (ha : A.PosDef) :
    H ≤ (H * A).trace.re • A⁻¹ := by
  have p := (mpow_posDef ha (1/2)).1.eq
  have q := (mpow_posDef ha (-1/2)).1.eq
  obtain ⟨m,_,n,_⟩ := mean_sqrt_products ha
  have e := hh.conjTranspose_mul_mul_same (mpow A (1/2))
  rw [p] at e
  have t := (loewnerLE_iff_le _ _).mp (psd_le_trace_re_smul_one e)
  rw [Complex.coe_smul,trace_mul_cycle,m,trace_mul_comm A] at t
  have z := (Matrix.le_iff.mp t).conjTranspose_mul_mul_same (mpow A (-1/2))
  rw [q,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    inverse_square ha,← Matrix.mul_assoc (mpow A (-1/2)),← Matrix.mul_assoc (mpow A (-1/2)),
    n,Matrix.one_mul,Matrix.mul_assoc,mul_eq_one_comm.mp n,Matrix.mul_one] at z
  exact Matrix.le_iff.mpr z

theorem adjoint_bound (T : CPTPMap I J) (hq : Q.PosDef) (hr : R.PosDef)
    {c : ℝ} (le : T.apply Q ≤ c • R) :
    meanDualApply T R⁻¹ ≤ (c * Fintype.card J) • Q⁻¹ := by
  have p : (meanDualApply T R⁻¹).PosSemidef :=
    posSemidef_sum _ fun i _ => hr.inv.posSemidef.conjTranspose_mul_mul_same (T.kraus i)
  apply (relative_trace p hq).trans
  apply smul_le_smul_of_nonneg_right _ hq.inv.posSemidef.nonneg
  rw [mean_dual_pairing]
  have e := (Matrix.le_iff.mp le).conjTranspose_mul_mul_same (mpow R (-1/2))
  rw [(mpow_posDef hr (-1/2)).1.eq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,
    Matrix.smul_mul,(mean_sqrt_products hr).2.2.2] at e
  have u := (Complex.le_def.mp e.trace_nonneg).1
  rw [trace_sub,Complex.sub_re,trace_mul_cycle,inverse_square hr,trace_smul,trace_one,
    Complex.real_smul,Complex.re_ofReal_mul,Complex.natCast_re] at u
  exact sub_nonneg.mp u

def reflection (A Q : Sq I) := CFC.sqrt A * Q⁻¹ * CFC.sqrt A

theorem reflected_bound (T : CPTPMap I J) (ha : A.PosDef) (hb : B.PosDef)
    (h : T.apply A = B) (hq : Q.PosDef) (hr : R.PosDef)
    {c : ℝ} (le : T.apply Q ≤ c • R) :
    (meanPetzMap T ha hb h).apply (reflection B R) ≤
      (c * Fintype.card J) • reflection A Q := by
  have u {K : Type} [Fintype K] [DecidableEq K] {M : Sq K} (m : M.PosDef) :
      CFC.sqrt M = mpow M (1/2) := by
    have k := CFC.sqrt_sq _ (mpow_posDef m (1/2)).posSemidef.nonneg
    rwa [sq,(mean_sqrt_products m).1] at k
  have p := (Matrix.le_iff.mp (adjoint_bound T hq hr le)).conjTranspose_mul_mul_same
    (mpow A (1/2))
  rw [(mpow_posDef ha (1/2)).1.eq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,
    Matrix.smul_mul,← Matrix.le_iff] at p
  unfold reflection
  rw [mean_petz_action,u hb,u ha,← Matrix.mul_assoc (mpow B (-1/2)),
    ← Matrix.mul_assoc (mpow B (-1/2)),(mean_sqrt_products hb).2.2.1,
    Matrix.one_mul,Matrix.mul_assoc R⁻¹,(mean_sqrt_products hb).2.1,Matrix.mul_one]
  exact p

theorem family_return (T : CPTPMap I J) (ha : A.PosDef) (hb : B.PosDef)
    (h : T.apply A = B) {X : L → Sq I} {Y : L → Sq J}
    (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef) (e : ∀ i, T.apply (X i) = Y i) :
    ∃ U : CPTPMap J I, U.apply B = A ∧ ∀ i,
      U.apply (reflection B (Y i)) ≤ (Fintype.card J : ℝ) • reflection A (X i) := by
  refine ⟨meanPetzMap T ha hb h,(mean_petz_adjoint T ha hb h).2.1,fun i => ?_⟩
  simpa only [one_mul] using reflected_bound T ha hb h (hx i) (hy i)
    (c := 1) (by rw [one_smul,e i])

end OrderFamily
