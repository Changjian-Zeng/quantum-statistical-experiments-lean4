import QuantumCommon.ArcRootWordNecessary

/-! A common power deforms every relative letter before its modular shift.
This deformation is compatible with exact recovery and tensor products. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000
variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J} {R A : Sq I} {S B : Sq J}
    {T : CPTPMap I J} {U : CPTPMap J I}

theorem ArcRootFixed.mpow (h : ArcRootFixed T U A B) (hr : R.PosDef) (hs : S.PosDef)
    (ht : T.apply R = S) (hu : U.apply S = R) (ha : A.PosDef) (hb : B.PosDef) (t : ℝ) :
    ArcRootFixed T U (mpow A t) (mpow B t) :=
  ⟨arcRoot_dual_of_intertwine (fun r =>
    frame_intertwine_mpow hb.1 ha.1 (h.intertwine hr hs ht hu r) t),
    arcRoot_dual_of_intertwine (fun r =>
      frame_intertwine_mpow ha.1 hb.1 (h.symm.intertwine hs hr hu ht r) t)⟩

def arcRootLetterAt (X : τ → Sq I) (u : τ) (t : ℝ) (e : τ × ℤ) : Sq I :=
  arcRootShift (X u) e.2 (mpow (indexRelative (X u) (X e.1)) t)

def arcRootShiftedAt (X : τ → Sq I) (u : τ) (l : List (τ × ℤ)) (t : ℝ) : ℂ :=
  (indexWord (arcRootLetterAt X u t) l * X u).trace

theorem arcRootShiftedAt_necessary (u : τ) (hx : ∀ i, State (X i)) (hy : ∀ i, State (Y i))
    (h : Exact X Y) (g : Exact Y X) (l : List (τ × ℤ)) (t : ℝ) :
    arcRootShiftedAt X u l t = arcRootShiftedAt Y u l t := by
  obtain ⟨T,ht⟩ := h
  have hu := (mean_petz_adjoint T (hx u).1 (hy u).1 (ht u)).2.1
  exact arcRootFixed_word (hx u).1 (hy u).1 (ht u) hu
    (fun e : τ × ℤ => arcRootFixed_shift _ _ _
      ((arcRootFixed_rows u hx hy ht g e.1).mpow (hx u).1 (hy u).1 (ht u) hu
        (indexRelative_pos (hx u).1 (hx e.1).1) (indexRelative_pos (hy u).1 (hy e.1).1) t)
        e.2) l

theorem arcRootShiftedAt_tensor (u : τ) (hx : ∀ i, State (X i)) (hy : ∀ i, State (Y i))
    (l : List (τ × ℤ)) (t : ℝ) :
    arcRootShiftedAt (fun i => X i ⊗ₖ Y i) u l t =
      arcRootShiftedAt X u l t * arcRootShiftedAt Y u l t := by
  have hl (e : τ × ℤ) : arcRootLetterAt (fun i => X i ⊗ₖ Y i) u t e =
      arcRootLetterAt X u t e ⊗ₖ arcRootLetterAt Y u t e := by
    have eq : indexRelative (X u ⊗ₖ Y u) (X e.1 ⊗ₖ Y e.1) =
        indexRelative (X u) (X e.1) ⊗ₖ indexRelative (Y u) (Y e.1) := by
      simp only [indexRelative,mpow_tensor (hx u).1 (hy u).1,← mul_kronecker_mul]
    simp only [arcRootLetterAt,arcRootShift,eq,mpow_tensor (hx u).1 (hy u).1,
      mpow_tensor (indexRelative_pos (hx u).1 (hx e.1).1) (indexRelative_pos (hy u).1 (hy e.1).1),
      ← mul_kronecker_mul]
  have hw : indexWord (arcRootLetterAt (fun i => X i ⊗ₖ Y i) u t) l =
      indexWord (arcRootLetterAt X u t) l ⊗ₖ indexWord (arcRootLetterAt Y u t) l := by
    induction l with
    | nil => exact one_kronecker_one.symm
    | cons a l ih =>
      simp only [indexWord,List.map_cons,List.prod_cons,hl a] at ih ⊢
      rw [ih,← mul_kronecker_mul]
  rw [arcRootShiftedAt,hw,← mul_kronecker_mul,trace_kronecker]
  rfl

end QuantumCommon
