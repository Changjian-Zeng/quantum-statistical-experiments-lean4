import QuantumCommon.ArcRootWordFixed

/-! The two Kraus relations of a Petz pair imply stability under the
half modular shift. Taking adjoints supplies the opposite shift. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1800000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {T : CPTPMap I J} {U : CPTPMap J I}
    {R A C : Sq I} {S B D : Sq J}

theorem ArcRootFixed.right (h : ArcRootFixed T U A B)
    (hr : R.PosDef) (hs : S.PosDef) (ht : T.apply R = S) (hu : U.apply S = R)
    (r : Fin T.krausLen) : (T.kraus r)ᴴ * B = A * (T.kraus r)ᴴ := by
  simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using
    congrArg Matrix.conjTranspose (h.star.intertwine hr hs ht hu r)

theorem ArcRootFixed.mul (h : ArcRootFixed T U A B) (g : ArcRootFixed T U C D)
    (hr : R.PosDef) (hs : S.PosDef) (ht : T.apply R = S) (hu : U.apply S = R) :
    ArcRootFixed T U (A*C) (B*D) := by
  constructor
  · apply arcRoot_dual_of_intertwine
    intro r
    rw [Matrix.mul_assoc,g.intertwine hr hs ht hu,← Matrix.mul_assoc,
      h.intertwine hr hs ht hu,Matrix.mul_assoc]
  apply arcRoot_dual_of_intertwine
  intro r
  rw [Matrix.mul_assoc,g.symm.intertwine hs hr hu ht,← Matrix.mul_assoc,
    h.symm.intertwine hs hr hu ht,Matrix.mul_assoc]

theorem arcRootFixed_step (hr : R.PosDef) (hs : S.PosDef) (ht : T.apply R = S)
    (h : ArcRootFixed T (meanPetzMap T hr hs ht) A B) :
    ArcRootFixed T (meanPetzMap T hr hs ht) (arcRootShift R 1 A) (arcRootShift S 1 B) := by
  let V := meanPetzMap T hr hs ht
  have hv : V.apply S = R := (mean_petz_adjoint T hr hs ht).2.1
  obtain ⟨_,er,fr,_⟩ := mean_sqrt_products hr
  obtain ⟨_,es,fs,_⟩ := mean_sqrt_products hs
  simp only [arcRootShift,Int.cast_one]
  constructor
  · apply arcRoot_dual_of_intertwine
    intro r
    have e := h.symm.right hs hr hv ht r
    change (meanPetzK T R S r)ᴴ * A = B * (meanPetzK T R S r)ᴴ at e
    rw [meanPetzK,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      (mpow_posDef hr _).1.eq,(mpow_posDef hs _).1.eq] at e
    have f := congrArg (fun M : Matrix J I ℂ => mpow S (1/2) * M * mpow R (-1/2)) e.symm
    simp only [Matrix.mul_assoc] at f ⊢
    simp only [er,Matrix.mul_one] at f
    rw [← Matrix.mul_assoc (mpow S (1/2)) (mpow S (-1/2)),es,Matrix.one_mul] at f
    exact f
  apply arcRoot_dual_of_intertwine
  intro r
  change Fin T.krausLen at r
  change _ * meanPetzK T R S r = meanPetzK T R S r * _
  simp only [meanPetzK,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (mpow R (-1/2)) (mpow R (1/2)),fr,Matrix.one_mul,
    ← Matrix.mul_assoc (mpow S (-1/2)) (mpow S (1/2)),fs,Matrix.one_mul,
    ← Matrix.mul_assoc (T.kraus r)ᴴ B,h.right hr hs ht hv,Matrix.mul_assoc]

theorem arcRootFixed_shift (hr : R.PosDef) (hs : S.PosDef) (ht : T.apply R = S)
    (h : ArcRootFixed T (meanPetzMap T hr hs ht) A B) (a : ℤ) :
    ArcRootFixed T (meanPetzMap T hr hs ht) (arcRootShift R a A) (arcRootShift S a B) := by
  have pos {M : Sq I} {N : Sq J} (e : ArcRootFixed T (meanPetzMap T hr hs ht) M N)
      (n : ℕ) : ArcRootFixed T (meanPetzMap T hr hs ht)
        (arcRootShift R n M) (arcRootShift S n N) := by
    induction n with
    | zero => simpa [arcRootShift,frame_mpow_zero hr,frame_mpow_zero hs] using e
    | succ n ih =>
      have g := arcRootFixed_step hr hs ht ih
      simp only [arcRootShift,Int.natCast_succ,Int.cast_add,Int.cast_one,Int.cast_natCast,
        show ((n:ℝ)+1)/2 = 1/2 + n/2 by ring,
        show -((n:ℝ)+1)/2 = -n/2 + -1/2 by ring,mpow_add hr,mpow_add hs,
        Matrix.mul_assoc] at g ⊢
      exact g
  rcases Int.eq_nat_or_neg a with ⟨n,rfl|rfl⟩
  · exact pos h n
  simpa only [arcRootShift,conjTranspose_mul,conjTranspose_conjTranspose,
    (mpow_posDef hr _).1.eq,(mpow_posDef hs _).1.eq,Int.cast_neg,neg_neg,Matrix.mul_assoc]
    using (pos h.star n).star

end QuantumCommon
