import QuantumCommon.ArcRootWordStep

/-! The shifted trace criterion is necessary and sufficient for faithful
experiments of arbitrary finite dimension. A single reference row suffices. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1800000
variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J} {R : Sq I} {S : Sq J}
    {T : CPTPMap I J} {U : CPTPMap J I}

theorem arcRootFixed_relative (hr : R.PosDef) (hs : S.PosDef) (ht : T.apply R = S)
    {A : Sq I} {B : Sq J} (ha : A.PosSemidef) (he : T.apply A = B)
    (hm : meanPair S B B = meanPair R A A) :
    ArcRootFixed T (meanPetzMap T hr hs ht) (indexRelative R A) (indexRelative S B) := by
  have hp := (mean_recovery_iff_psd (mean_petz_adjoint T hr hs ht) hr hs ha).mpr
    (by rwa [he])
  rw [he,mean_petz_action] at hp
  constructor
  · apply (mpow_posDef hr (1/2)).isUnit.mul_left_cancel
    apply (mpow_posDef hr (1/2)).isUnit.mul_right_cancel
    rw [indexRelative_inverse hr]
    exact hp
  have e : meanDualApply (meanPetzMap T hr hs ht) (indexRelative R A) =
      indexRelative S (T.apply (mpow R (1/2) * indexRelative R A * mpow R (1/2))) := by
    change (∑ r, (meanPetzK T R S r)ᴴ * indexRelative R A * meanPetzK T R S r) =
      mpow S (-1/2) * T.apply _ * mpow S (-1/2)
    simp only [meanPetzK,conjTranspose_mul,conjTranspose_conjTranspose,
      (mpow_posDef hr _).1.eq,(mpow_posDef hs _).1.eq,CPTPMap.apply,CPMap.apply,
      Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
  rwa [indexRelative_inverse hr,he] at e

theorem arcRootFixed_word (hr : R.PosDef) (hs : S.PosDef)
    (ht : T.apply R = S) (hu : U.apply S = R) (h : ∀ i, ArcRootFixed T U (X i) (Y i))
    (l : List τ) : (indexWord X l * R).trace = (indexWord Y l * S).trace := by
  have hw : ArcRootFixed T U (indexWord X l) (indexWord Y l) := by
    induction l with
    | nil =>
      change ArcRootFixed T U 1 1
      constructor <;> simp only [meanDualApply,Matrix.mul_one,T.trace_preserving,U.trace_preserving]
    | cons i l ih => exact (h i).mul ih hr hs ht hu
  rw [← hw.1,mean_dual_pairing,ht]

theorem arcRootFixed_rows (u : τ) (hx : ∀ i, State (X i)) (hy : ∀ i, State (Y i))
    (ht : ∀ i, T.apply (X i) = Y i) (g : Exact Y X) (i : τ) :
    ArcRootFixed T (meanPetzMap T (hx u).1 (hy u).1 (ht u))
      (indexRelative (X u) (X i)) (indexRelative (Y u) (Y i)) := by
  apply arcRootFixed_relative _ _ _ (hx i).1.posSemidef (ht i)
  obtain ⟨U,hu⟩ := g
  have e := mean_metric_data T (hx u).1 (by rw [ht]; exact (hy u).1) (hx i).1.posSemidef
  have f := mean_metric_data U (hy u).1 (by rw [hu]; exact (hx u).1) (hy i).1.posSemidef
  rw [ht,ht] at e
  rw [hu,hu] at f
  exact le_antisymm e f

theorem arcRootShifted_necessary (u : τ) (hx : ∀ i, State (X i)) (hy : ∀ i, State (Y i))
    (h : Exact X Y) (g : Exact Y X) (l : List (τ × ℤ)) :
    arcRootShifted X u l = arcRootShifted Y u l := by
  obtain ⟨T,ht⟩ := h
  exact arcRootFixed_word (hx u).1 (hy u).1 (ht u)
    (mean_petz_adjoint T (hx u).1 (hy u).1 (ht u)).2.1
    (fun e : τ × ℤ => arcRootFixed_shift _ _ _ (arcRootFixed_rows u hx hy ht g e.1) e.2) l

theorem arcRootShifted_iff (u : τ) (hx : ∀ i, State (X i)) (hy : ∀ i, State (Y i)) :
    (∀ l, arcRootShifted X u l = arcRootShifted Y u l) ↔ Exact X Y ∧ Exact Y X :=
  ⟨arcRootShifted_recovery hx hy,fun h => arcRootShifted_necessary u hx hy h.1 h.2⟩

end QuantumCommon
