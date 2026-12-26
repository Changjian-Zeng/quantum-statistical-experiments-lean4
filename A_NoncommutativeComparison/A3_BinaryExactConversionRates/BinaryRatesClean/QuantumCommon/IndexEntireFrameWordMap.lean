import QuantumCommon.IndexEntireFrameWeighted
import QuantumCommon.IndexEntireFrameWords

/-! A returned factor cancels in all ordered moments when the
normalized quadratic traces agree. The two spaces need not coincide. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {I J K τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] {X : τ → Sq I} {Y : τ → Sq J} {F : τ → Sq K}
    {U : Sq I} {V W : Sq J} {P Q : Sq K}

private theorem indexWord_intertwine {L : Matrix J I ℂ}
    (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef)
    (h : ∀ i, L * X i = Y i * L) (l : List τ) (t : ℝ) :
    L * indexWordAt X l t = indexWordAt Y l t * L := by
  induction l with
  | nil => exact (Matrix.mul_one _).trans (Matrix.one_mul _).symm
  | cons a l ih =>
    change L * (mpow (X a) t * indexWordAt X l t) = (mpow (Y a) t * indexWordAt Y l t) * L
    rw [← Matrix.mul_assoc, ← frame_intertwine_mpow (hy a).1 (hx a).1 (h a).symm t,
      Matrix.mul_assoc, ih, Matrix.mul_assoc]

private theorem indexWord_tensor (hx : ∀ i, (X i).PosDef) (hf : ∀ i, (F i).PosDef)
    (l : List τ) (t : ℝ) : indexWordAt (fun i => X i ⊗ₖ F i) l t =
      indexWordAt X l t ⊗ₖ indexWordAt F l t := by
  induction l with
  | nil => exact one_kronecker_one.symm
  | cons a l ih =>
    change mpow (X a ⊗ₖ F a) t * indexWordAt (fun i => X i ⊗ₖ F i) l t =
      (mpow (X a) t * indexWordAt X l t) ⊗ₖ (mpow (F a) t * indexWordAt F l t)
    rw [mpow_tensor (hx a) (hf a), ih, mul_kronecker_mul]

theorem index_normalized_word_at (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef)
    (hf : ∀ i, (F i).PosDef) (hu : U.IsHermitian) (hv : V.IsHermitian) (hw : W.IsHermitian)
    (hvw : V * W = 1) (hwv : W * V = 1) (hp : P.IsHermitian) (hq : Q.IsHermitian)
    (hpq : P * Q = 1) (hqp : Q * P = 1) (hp₀ : (P * P).trace ≠ 0)
    (hs : ∀ i, (U * (X i * X i) * U).trace = (V * (Y i * Y i) * V).trace)
    (T : CPTPMap (I × K) (J × K))
    (ht : T.apply ((U * U) ⊗ₖ (P * P)) = (V * V) ⊗ₖ (P * P))
    (he : ∀ i, T.apply ((U * X i * U) ⊗ₖ (P * F i * P)) = (V * Y i * V) ⊗ₖ (P * F i * P))
    (l : List τ) :
    ∀ t, (U * indexWordAt X l t * U).trace = (V * indexWordAt Y l t * V).trace := by
  have hU : (U ⊗ₖ P).IsHermitian := by rw [IsHermitian,conjTranspose_kronecker,hu.eq,hp.eq]
  have hV : (V ⊗ₖ P).IsHermitian := by rw [IsHermitian,conjTranspose_kronecker,hv.eq,hp.eq]
  have hW : (W ⊗ₖ Q).IsHermitian := by rw [IsHermitian,conjTranspose_kronecker,hw.eq,hq.eq]
  have h₁ : (V ⊗ₖ P) * (W ⊗ₖ Q) = 1 := by
    rw [← mul_kronecker_mul, hvw, hpq, one_kronecker_one]
  have h₂ : (W ⊗ₖ Q) * (V ⊗ₖ P) = 1 := by
    rw [← mul_kronecker_mul, hwv, hqp, one_kronecker_one]
  rw [mul_kronecker_mul, mul_kronecker_mul] at ht
  have hA (i : τ) := (hx i).kronecker (hf i)
  have hB (i : τ) := (hy i).kronecker (hf i)
  have hL (r : Fin T.krausLen) (i : τ) :
      indexNormalizedKraus T (U ⊗ₖ P) (W ⊗ₖ Q) r * (X i ⊗ₖ F i) =
      (Y i ⊗ₖ F i) * indexNormalizedKraus T (U ⊗ₖ P) (W ⊗ₖ Q) r := by
    apply index_normalized_intertwine hU hW
      hV h₁ h₂ ht (hA i).1 (hB i).1 _ _ r
    · simpa only [← mul_kronecker_mul] using he i
    · simp only [← mul_kronecker_mul, trace_kronecker, hs i]
  apply indexWord_cancel_at hx hy hf l U V hp₀
  intro t
  have e := index_intertwine_trace hU hW h₁ h₂ ht
    (fun r => indexWord_intertwine (X := fun i => X i ⊗ₖ F i) (Y := fun i => Y i ⊗ₖ F i)
      hA hB (hL r) l t)
  simpa only [indexWord_tensor hx hf, indexWord_tensor hy hf, ← mul_kronecker_mul,
    trace_kronecker] using e

end QuantumCommon
