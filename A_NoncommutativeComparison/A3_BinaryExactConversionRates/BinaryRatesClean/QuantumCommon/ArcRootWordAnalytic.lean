import QuantumCommon.ArcRootWordPowered

/-! Analytic deformation through the identity. The auxiliary word trace
can vanish at the desired parameter, but cannot vanish near zero. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Set
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000
variable {I τ : Type} [Fintype I] [DecidableEq I] {X : τ → Sq I} {A : Sq I}

private theorem arcRoot_shift_entry (ha : A.PosDef) (i j : I) (x : ℝ) :
    AnalyticAt ℝ (fun t : ℝ => mpow A t i j) x := by
  simp only [mpow_eq ha.1,Matrix.mul_apply,realDiag,diagonal_apply]
  refine Finset.analyticAt_fun_sum _ fun k _ => AnalyticAt.mul ?_ analyticAt_const
  refine Finset.analyticAt_fun_sum _ fun b _ => AnalyticAt.mul analyticAt_const ?_
  by_cases h : b = k
  · simp only [ite_eq_left h,Real.rpow_def_of_pos (ha.eigenvalues_pos _)]
    have e : AnalyticAt ℝ (fun t : ℝ => Real.exp (Real.log (ha.1.eigenvalues b) * t)) x :=
      by fun_prop
    exact (Complex.ofRealCLM.analyticAt _).comp e
  simp only [ite_eq_right h]
  exact analyticAt_const

private theorem arcRoot_letter_entry (hx : ∀ i, State (X i)) (u : τ) (e : τ × ℤ)
    (i j : I) (x : ℝ) : AnalyticAt ℝ (fun t => arcRootLetterAt X u t e i j) x := by
  simp only [arcRootLetterAt,arcRootShift,Matrix.mul_apply]
  refine Finset.analyticAt_fun_sum _ fun k _ => AnalyticAt.mul ?_ analyticAt_const
  exact Finset.analyticAt_fun_sum _ fun b _ => AnalyticAt.mul analyticAt_const
    (arcRoot_shift_entry (indexRelative_pos (hx u).1 (hx e.1).1) b k x)

private theorem arcRoot_word_entry (hx : ∀ i, State (X i)) (u : τ) (l : List (τ × ℤ))
    (i j : I) (x : ℝ) : AnalyticAt ℝ (fun t => indexWord (arcRootLetterAt X u t) l i j) x := by
  induction l generalizing i with
  | nil => exact analyticAt_const
  | cons a l ih =>
    simp only [indexWord,List.map_cons,List.prod_cons,Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum _ fun k _ => (arcRoot_letter_entry hx u a i k x).mul (ih k)

theorem arcRootShiftedAt_analytic (hx : ∀ i, State (X i)) (u : τ) (l : List (τ × ℤ)) :
    AnalyticOnNhd ℝ (arcRootShiftedAt X u l) univ := by
  intro x _
  change AnalyticAt ℝ (fun t => (indexWord (arcRootLetterAt X u t) l * X u).trace) x
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
    AnalyticAt.mul (arcRoot_word_entry hx u l i j x) analyticAt_const

theorem arcRootShiftedAt_zero (hx : ∀ i, State (X i)) (u : τ) (l : List (τ × ℤ)) :
    arcRootShiftedAt X u l 0 = 1 := by
  have h (e : τ × ℤ) : arcRootLetterAt X u 0 e = 1 := by
    rw [arcRootLetterAt,arcRootShift,frame_mpow_zero (indexRelative_pos (hx u).1 (hx e.1).1),
      Matrix.mul_one,← mpow_add (hx u).1,show (e.2:ℝ)/2 + -e.2/2 = 0 by ring,
      frame_mpow_zero (hx u).1]
  have hw : indexWord (arcRootLetterAt X u 0) l = 1 := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      change arcRootLetterAt X u 0 a * indexWord (arcRootLetterAt X u 0) l = 1
      rw [h,ih,Matrix.one_mul]
  rw [arcRootShiftedAt,hw,Matrix.one_mul,(hx u).2]

theorem arcRootShiftedAt_one (hx : ∀ i, State (X i)) (u : τ) (l : List (τ × ℤ)) :
    arcRootShiftedAt X u l 1 = arcRootShifted X u l := by
  have h : arcRootLetterAt X u 1 = arcRootLetter X u := by
    funext e
    rw [arcRootLetterAt,mpow_one (indexRelative_pos (hx u).1 (hx e.1).1)]
    rfl
  rw [arcRootShiftedAt,h]
  rfl

end QuantumCommon
