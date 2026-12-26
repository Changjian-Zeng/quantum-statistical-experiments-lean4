import QuantumCommon.IndexBasic
import QuantumCommon.MeanDualPetz

/-! Analytic cancellation of a returned faithful factor in traces of
arbitrary ordered products. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Set Topology
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1300000

variable {I J K τ : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    {X : τ → Sq I} {Y : τ → Sq J} {F : τ → Sq K} {A : Sq I}

def indexWord (X : τ → Sq I) (l : List τ) : Sq I := (l.map X).prod

def indexWordAt (X : τ → Sq I) (l : List τ) (t : ℝ) : Sq I :=
  indexWord (fun i => mpow (X i) t) l

private theorem analytic_mpow_entry (ha : A.PosDef) (i j : I) (x : ℝ) :
    AnalyticAt ℝ (fun t : ℝ => mpow A t i j) x := by
  simp only [mpow_eq ha.1, Matrix.mul_apply, realDiag, diagonal_apply]
  refine Finset.analyticAt_fun_sum _ fun k _ => AnalyticAt.mul ?_ analyticAt_const
  refine Finset.analyticAt_fun_sum _ fun b _ => AnalyticAt.mul analyticAt_const ?_
  by_cases h : b = k
  · simp only [ite_eq_left h, Real.rpow_def_of_pos (ha.eigenvalues_pos _)]
    have e : AnalyticAt ℝ (fun t : ℝ => Real.exp (Real.log (ha.1.eigenvalues b) * t)) x := by fun_prop
    exact (Complex.ofRealCLM.analyticAt _).comp e
  · simp only [ite_eq_right h]
    exact analyticAt_const

private theorem analytic_word_entry (hx : ∀ i, (X i).PosDef) (l : List τ) (x : ℝ) (i j : I) :
    AnalyticAt ℝ (fun t : ℝ => indexWordAt X l t i j) x := by
  induction l generalizing i with
  | nil => exact analyticAt_const
  | cons a l ih =>
    simp only [indexWordAt, indexWord, List.map_cons, List.prod_cons, Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum _ fun k _ => (analytic_mpow_entry (hx a) i k x).mul (ih k)

theorem index_word_analytic (hx : ∀ i, (X i).PosDef) (l : List τ) (P : Sq I) :
    AnalyticOnNhd ℝ (fun t : ℝ => (P * indexWordAt X l t * P).trace) univ := by
  intro x _
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
    AnalyticAt.mul ?_ analyticAt_const
  exact Finset.analyticAt_fun_sum _ fun k _ =>
    AnalyticAt.mul analyticAt_const (analytic_word_entry hx l x k j)

theorem indexWordAt_zero (hx : ∀ i, (X i).PosDef) (l : List τ) : indexWordAt X l 0 = 1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change mpow (X a) 0 * indexWordAt X l 0 = 1
    rw [frame_mpow_zero (hx a), ih, Matrix.one_mul]

theorem indexWordAt_one (hx : ∀ i, (X i).PosDef) (l : List τ) : indexWordAt X l 1 = indexWord X l := by
  simp only [indexWordAt, mpow_one (hx _)]

theorem indexWord_cancel_at (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef)
    (hf : ∀ i, (F i).PosDef) (l : List τ) (U : Sq I) (V : Sq J) {P : Sq K} (hp : (P * P).trace ≠ 0)
    (h : ∀ t : ℝ, (U * indexWordAt X l t * U).trace * (P * indexWordAt F l t * P).trace =
      (V * indexWordAt Y l t * V).trace * (P * indexWordAt F l t * P).trace) :
    ∀ t, (U * indexWordAt X l t * U).trace = (V * indexWordAt Y l t * V).trace := by
  have h0 : (P * indexWordAt F l 0 * P).trace ≠ 0 := by
    rwa [indexWordAt_zero hf, Matrix.mul_one]
  have e := (index_word_analytic hx l U).eq_of_eventuallyEq (index_word_analytic hy l V)
    (z₀ := (0 : ℝ))
    (((index_word_analytic hf l P 0 (mem_univ _)).continuousAt.eventually_ne h0).mono
      fun t ht => mul_right_cancel₀ ht (h t))
  exact congrFun e

end QuantumCommon
