import QuantumCommon.IndexEntireFrameWordMap
import QuantumCommon.IndexEntireFrameSupport

/-! Weighted word traces for exact conversion with a returned factor. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {I J K τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] {X : τ → Sq I} {Y : τ → Sq J} {D : τ → Sq K}
    {U : Sq I} {V W : Sq J} {R A : Sq I}

def indexRelative (R A : Sq I) : Sq I := mpow R (-1/2) * A * mpow R (-1/2)

theorem indexRelative_pos (hr : R.PosDef) (ha : A.PosDef) : (indexRelative R A).PosDef := by
  have hn := mpow_posDef hr (-1/2)
  have hc := hn.isUnit.posDef_star_right_conjugate_iff.mpr ha
  rwa [Matrix.star_eq_conjTranspose,hn.1.eq] at hc

theorem indexRelative_inverse (hr : R.PosDef) (A : Sq I) :
    mpow R (1/2) * indexRelative R A * mpow R (1/2) = A := by
  rw [indexRelative, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (mean_sqrt_products hr).2.1,
    Matrix.one_mul, Matrix.mul_assoc, (mean_sqrt_products hr).2.2.1, Matrix.mul_one]

theorem index_word_faithful_at (u : τ) (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef)
    (hd : ∀ i, State (D i)) (hu : U.IsHermitian) (hv : V.IsHermitian) (hw : W.IsHermitian)
    (hvw : V * W = 1) (hwv : W * V = 1)
    (hs : ∀ i, (U * (X i * X i) * U).trace = (V * (Y i * Y i) * V).trace)
    (T : CPTPMap (I × K) (J × K))
    (ht : T.apply ((U * U) ⊗ₖ D u) = (V * V) ⊗ₖ D u)
    (he : ∀ i, T.apply ((U * X i * U) ⊗ₖ D i) = (V * Y i * V) ⊗ₖ D i)
    (l : List τ) :
    ∀ t, (U * indexWordAt X l t * U).trace = (V * indexWordAt Y l t * V).trace := by
  have hu₀ := (hd u).1
  obtain ⟨e,f,g,_⟩ := mean_sqrt_products hu₀
  have h₀ : (mpow (D u) (1/2) * mpow (D u) (1/2)).trace ≠ 0 := by
    rw [e, (hd u).2]
    exact one_ne_zero
  refine index_normalized_word_at hx hy (fun i => indexRelative_pos hu₀ (hd i).1) hu hv hw
    hvw hwv (mpow_posDef hu₀ _).1 (mpow_posDef hu₀ _).1 f g h₀ hs T ?_ ?_ l
  · rwa [e]
  · intro i
    rw [indexRelative_inverse hu₀]
    exact he i

theorem index_word_faithful (u : τ) (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef)
    (hd : ∀ i, State (D i)) (hu : U.IsHermitian) (hv : V.IsHermitian) (hw : W.IsHermitian)
    (hvw : V * W = 1) (hwv : W * V = 1)
    (hs : ∀ i, (U * (X i * X i) * U).trace = (V * (Y i * Y i) * V).trace)
    (T : CPTPMap (I × K) (J × K))
    (ht : T.apply ((U * U) ⊗ₖ D u) = (V * V) ⊗ₖ D u)
    (he : ∀ i, T.apply ((U * X i * U) ⊗ₖ D i) = (V * Y i * V) ⊗ₖ D i)
    (l : List τ) :
    (U * indexWord X l * U).trace = (V * indexWord Y l * V).trace := by
  simpa only [indexWordAt_one hx,indexWordAt_one hy] using
    index_word_faithful_at u hx hy hd hu hv hw hvw hwv hs T ht he l 1

def indexWordTrace (R : Sq I) (X : τ → Sq I) (l : List τ) : ℂ :=
  (mpow R (1/2) * indexWord (fun i => indexRelative R (X i)) l * mpow R (1/2)).trace

def indexWordTraceAt (R : Sq I) (X : τ → Sq I) (l : List τ) (t : ℝ) : ℂ :=
  (mpow R (1/2) * indexWordAt (fun i => indexRelative R (X i)) l t * mpow R (1/2)).trace

theorem indexWordTraceAt_one (u : τ) (hx : ∀ i, (X i).PosDef) (l : List τ) :
    indexWordTraceAt (X u) X l 1 = indexWordTrace (X u) X l := by
  rw [indexWordTraceAt,indexWordAt_one (fun i => indexRelative_pos (hx u) (hx i))]
  rfl

theorem index_word_relative_at (u : τ) (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef)
    (hd : ∀ i, State (D i))
    (hs : ∀ i, indexWordTrace (X u) X [i,i] = indexWordTrace (Y u) Y [i,i])
    (h : Exact (fun i => X i ⊗ₖ D i) (fun i => Y i ⊗ₖ D i)) (l : List τ) :
    ∀ t, indexWordTraceAt (X u) X l t = indexWordTraceAt (Y u) Y l t := by
  obtain ⟨T,hT⟩ := h
  refine index_word_faithful_at u (fun i => indexRelative_pos (hx u) (hx i))
    (fun i => indexRelative_pos (hy u) (hy i)) hd (mpow_posDef (hx u) (1/2)).1
    (mpow_posDef (hy u) (1/2)).1 (mpow_posDef (hy u) (-1/2)).1
    (mean_sqrt_products (hy u)).2.1 (mean_sqrt_products (hy u)).2.2.1 ?_ T ?_ ?_ l
  · intro i
    simpa only [indexWordTrace,indexWord,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      Matrix.mul_one] using hs i
  · rw [(mean_sqrt_products (hx u)).1, (mean_sqrt_products (hy u)).1]
    exact hT u
  · intro i
    rw [indexRelative_inverse (hx u), indexRelative_inverse (hy u)]
    exact hT i

theorem index_word_relative (u : τ) (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef)
    (hd : ∀ i, State (D i))
    (hs : ∀ i, indexWordTrace (X u) X [i,i] = indexWordTrace (Y u) Y [i,i])
    (h : Exact (fun i => X i ⊗ₖ D i) (fun i => Y i ⊗ₖ D i)) (l : List τ) :
    indexWordTrace (X u) X l = indexWordTrace (Y u) Y l := by
  simpa only [indexWordTraceAt_one u hx,indexWordTraceAt_one u hy] using
    index_word_relative_at u hx hy hd hs h l 1

end QuantumCommon
