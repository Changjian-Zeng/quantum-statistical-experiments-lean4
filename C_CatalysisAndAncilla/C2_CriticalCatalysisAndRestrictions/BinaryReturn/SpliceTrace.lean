import SpliceFlux

noncomputable section
namespace FlagSplice
open Real Matrix QuantumFlags FlagSlopes
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2000000

variable {I J O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype J] [DecidableEq J]
  {X Y E F : Matrix I I ℂ} {U V B C : Matrix O O ℂ}


variable {n : ℕ}

omit [DecidableEq I] [DecidableEq O] in
theorem Piece.positive (p : Piece X Y E U V) (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    U.PosSemidef ∧ V.PosSemidef := by
  obtain ⟨R,fr,K,g,rfl,rfl⟩ := p
  constructor
  · exact (Finset.sum_nonneg (fun r _ => (hx.mul_mul_conjTranspose_same (K r)).nonneg)).posSemidef
  exact (Finset.sum_nonneg (fun r _ => (hy.mul_mul_conjTranspose_same (K r)).nonneg)).posSemidef

omit [DecidableEq I] in
theorem flux_im {Z : Matrix I I ℂ} {D : Fin (n+1) → Fin (n+1) → Matrix I I ℂ}
    (h : ∀ j k, 0 ≤ (Z*D j k).trace) (w : Fin (n+1) → ℝ) (t : Fin (n+1)) :
    (flux Z w D t).im = 0 := by
  simp only [flux,Complex.im_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  split
  · simp only [current,Complex.im_sum,Complex.sub_im,Complex.im_ofReal_mul,
      fun j k => (Complex.nonneg_iff.mp (h j k)).2.symm,mul_zero,sub_zero,Finset.sum_const_zero]
  rfl

omit [DecidableEq I] [DecidableEq O] in
theorem flux_real {D : Fin (n+1) → Fin (n+1) → Matrix I I ℂ}
    {A B : Fin (n+1) → Fin (n+1) → Matrix O O ℂ}
    (P : ∀ j k, Piece X Y (D j k) (A j k) (B j k))
    (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (a b : Fin (n+1) → ℝ) (t : Fin (n+1)) :
    (flux X a D t).im = 0 ∧ (flux Y b D t).im = 0 := by
  constructor
  · apply flux_im
    intro j k
    rw [← (P j k).mass.1]
    exact ((P j k).positive hx hy).1.trace_nonneg
  apply flux_im
  intro j k
  rw [← (P j k).mass.2]
  exact ((P j k).positive hx hy).2.trace_nonneg

end FlagSplice
