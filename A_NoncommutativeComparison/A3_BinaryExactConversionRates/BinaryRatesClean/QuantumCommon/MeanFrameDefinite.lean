import QuantumCommon.MeanFrameRecovery

/-! The recovery test on a pair of positive semidefinite matrices.
Only their sum and the sum of their two images must be definite. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1450000
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A B V : Sq I} {W : Sq J} {a b : I → ℝ} {c d : J → ℝ} {s : ℝ}

theorem frame_nonnegative (hv : IsUnit V) (h : (pairField V a).PosSemidef) :
    ∀ i, 0 ≤ a i := by
  have he := h.mul_mul_conjTranspose_same V⁻¹
  rw [mean_block_diag_undo hv] at he
  intro i
  simpa only [realDiag,diagonal_apply_eq,Complex.ofReal_re] using
    (Complex.nonneg_iff.mp (he.diag_nonneg (i:=i))).1

theorem frame_definite_iff (hv : IsUnit V) :
    (pairField V a + pairField V b).PosDef ↔ ∀ i, 0 < a i+b i := by
  rw [← frameField_add]
  constructor
  · intro h
    have he : (realDiag (a+b)).PosDef := hv.posDef_star_right_conjugate_iff.mp h
    intro i
    simpa only [realDiag,diagonal_apply_eq,Complex.ofReal_re,Pi.add_apply] using
      (Complex.pos_iff.mp (he.diag_pos (i:=i))).1
  · intro h
    exact hv.posDef_star_right_conjugate_iff.mpr (realDiag_pos (d := a+b) h)

theorem frame_restore_pair (T : CPTPMap I J) (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hx : (A+B).PosDef) (hy : (T.apply A + T.apply B).PosDef)
    (hv : IsUnit V) (hw : IsUnit W) (ea : A = pairField V a) (eb : B = pairField V b)
    (ec : T.apply A = pairField W c) (ed : T.apply B = pairField W d)
    (hu : Function.Injective (fun i => b i/(a i+b i)))
    (hz : Function.Injective (fun j => d j/(c j+d j))) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    Exact (binaryRows (T.apply A) (T.apply B)) (binaryRows A B) ↔
      commonProfile A B s = commonProfile (T.apply A) (T.apply B) s ∧
      ((∑ i, framePure V i)^2).trace = ((∑ j, framePure W j)^2).trace := by
  subst A B
  have hc := T.apply_posSemidef ha
  have hd := T.apply_posSemidef hb
  rw [ec] at hc
  rw [ed] at hd
  rw [ec,ed] at hy ⊢
  exact frame_restore_test T hv hw (frame_nonnegative hv ha) (frame_nonnegative hv hb)
    (frame_nonnegative hw hc) (frame_nonnegative hw hd) ((frame_definite_iff hv).mp hx)
    ((frame_definite_iff hw).mp hy) hu hz hs ec ed

end QuantumCommon
