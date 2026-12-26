import PhaseValue

noncomputable section
namespace CircleRead
open Matrix Real QCert JointGrid CongruentForms PeakForms CircleLimits
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 900000

variable {L : Type} {N : ∀ W : Packet L, Sq W.D}

theorem label_pos (n : Compatible N) (y : L → ℝ) : 0 < labelValue N y := by
  let A : Sq Unit := N (scalarInput y)
  have p : A.PosDef := n.pos _
  have z : (fun _ : Unit => (1 : ℂ)) ≠ 0 := by
    intro e
    exact one_ne_zero (congrFun e ())
  change 0 < (A () ()).re
  simpa [Matrix.mulVec, dotProduct] using
    (Complex.pos_iff.mp (p.dotProduct_mulVec_pos z)).1

variable [Fintype L] {p : L → ℝ}

theorem label_le (h : ∀ W, N W ≤ ∑ i, p i • W.val i) (y : L → ℝ) :
    labelValue N y ≤ ∑ i, p i * exp (y i) := by
  let A : Sq Unit := N (scalarInput y)
  have l : A ≤ ∑ i, p i • (exp (y i) • (1 : Sq Unit)) := h (scalarInput y)
  have a : 0 ≤ ((∑ i, p i • (exp (y i) • (1 : Sq Unit))) - A) () () :=
    (Matrix.le_iff.mp l).diag_nonneg
  rw [Matrix.sub_apply, Matrix.sum_apply] at a
  change (A () ()).re ≤ _
  simpa only [Complex.re_sum, Matrix.smul_apply, Matrix.one_apply_eq, Complex.smul_re,
    smul_eq_mul, Complex.one_re, mul_one] using (Complex.le_def.mp (sub_nonneg.mp a)).1

theorem label_tilt (hs : ∑ i, p i = 1) (n : Compatible N)
    (f : ∀ y, N (scalarInput y) = exp (CircleLimits.slope p y) • (1 : Sq Unit))
    (W : Packet L) (y : L → ℝ) :
    N (packetOf (fun i => exp (-y i) • W.val i) (fun i => (W.hp i).smul (exp_pos _))) =
      exp (-CircleLimits.slope p y) • N W := by
  have e : degreePart p = p := by
    funext i
    rw [degreePart, hs, div_one]
  have a (z : L → ℝ) :
      N (scalarInput z) = exp (CircleLimits.slope (degreePart p) z) • (1 : Sq Unit) := by
    rw [e, f]
  let t (i : L) := exp (-y i)
  have ht (i : L) : 0 < t i := exp_pos _
  have q : weightFactor p t = exp (-CircleLimits.slope p y) := by
    rw [CongruentForms.weight_exp p ht, e, CircleLimits.slope, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by simp only [t, log_exp]; ring
  have l := scale_of_scalar n a W t ht
  rw [q] at l
  exact l

end CircleRead

#print axioms CircleRead.label_pos
#print axioms CircleRead.label_le
#print axioms CircleRead.label_tilt
