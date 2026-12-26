import GramDecision
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Ring.Units

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius NNReal

variable {I H A : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
  [Fintype A] [DecidableEq A]

def splitPart (w : A → ℝ) (T : Mat A) : Mat A :=
  Matrix.of fun a b => ((w a / (w a + w b) : ℝ) : ℂ) * T a b

theorem frob_sq (X : Mat A) : ‖X‖^2 = ∑ a, ∑ b, ‖X a b‖^2 := by
  rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
  exact Real.sq_sqrt (by positivity)

theorem splitPart_norm {w : A → ℝ} (hw : ∀ a, 0 < w a) (T : Mat A) :
    ‖splitPart w T‖ ≤ ‖T‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [frob_sq,frob_sq]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  have ha := hw a
  have hb := hw b
  rw [splitPart, Matrix.of_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (by positivity)).mpr (by linarith))) _

omit [Fintype A] [DecidableEq A] in
theorem splitPart_sub (w : A → ℝ) (X Y : Mat A) :
    splitPart w (X-Y) = splitPart w X - splitPart w Y := by
  ext
  simp [splitPart,mul_sub]

omit [Fintype A] [DecidableEq A] in
theorem splitPart_recover {w : A → ℝ} (hw : ∀ a, 0 < w a) {T : Mat A} (ht : T.IsHermitian) :
    splitPart w T + (splitPart w T)ᴴ = T := by
  ext a b
  simp only [Matrix.add_apply,splitPart,of_apply,conjTranspose_apply,star_mul,
    Complex.star_def,Complex.conj_ofReal]
  rw [show (starRingEnd ℂ) (T b a) = T a b from ht.apply a b,
    mul_comm (T a b),← add_mul,← Complex.ofReal_add]
  have e : w a / (w a+w b) + w b/(w b+w a) = 1 := by
    rw [add_comm (w b),← add_div,div_self (add_pos (hw a) (hw b)).ne']
  rw [e,Complex.ofReal_one,one_mul]

theorem quadratic_diff (X Y : Mat A) :
    ‖Xᴴ * X - Yᴴ * Y‖ ≤ (‖X‖ + ‖Y‖) * ‖X-Y‖ := by
  rw [show Xᴴ * X - Yᴴ * Y = Xᴴ * (X-Y) + (X-Y)ᴴ * Y by
    rw [conjTranspose_sub]; noncomm_ring]
  refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
  rw [Matrix.frobenius_norm_conjTranspose,Matrix.frobenius_norm_conjTranspose]
  exact le_of_eq (by ring)

theorem gram_fixed {w : A → ℝ} (hw : ∀ a, 0 < w a) (U : Mat A) (hu : ‖U‖ < 1/4) :
    ∃ F : Mat A, ‖F‖ ≤ 2 * ‖U‖ ∧ F = splitPart w (U - Fᴴ * F) := by
  let f := fun X : Mat A => splitPart w (U - Xᴴ * X)
  let s := Metric.closedBall (0 : Mat A) (2 * ‖U‖)
  have mem (X : Mat A) : X ∈ s ↔ ‖X‖ ≤ 2 * ‖U‖ := by
    simp [s,Metric.mem_closedBall]
  have hh : Set.MapsTo f s s := by
    intro X hX
    apply (mem _).mpr
    refine (splitPart_norm hw _).trans ((norm_sub_le _ _).trans ?_)
    refine add_le_add_right ?_ _ |>.trans (show ‖U‖ + ‖U‖ ≤ 2 * ‖U‖ by linarith)
    refine (norm_mul_le _ _).trans ?_
    rw [Matrix.frobenius_norm_conjTranspose]
    nlinarith [(mem X).mp hX,norm_nonneg X,norm_nonneg U]
  let K : ℝ≥0 := ⟨4*‖U‖,by positivity⟩
  have hc : ContractingWith K (hh.restrict f s s) := by
    refine ⟨show 4 * ‖U‖ < (1 : ℝ) by linarith,LipschitzWith.of_dist_le_mul ?_⟩
    intro X Y
    change dist (f X) (f Y) ≤ 4 * ‖U‖ * dist (X : Mat A) Y
    unfold f
    rw [dist_eq_norm,dist_eq_norm,← splitPart_sub,sub_sub_sub_cancel_left]
    refine (splitPart_norm hw _).trans ?_
    rw [norm_sub_rev]
    exact (quadratic_diff _ _).trans (mul_le_mul_of_nonneg_right
      (by linarith [(mem _).mp X.property,(mem _).mp Y.property]) (norm_nonneg _))
  have hz : (0 : Mat A) ∈ s := (mem _).mpr (by simp)
  have hs : IsComplete s := Metric.isClosed_closedBall.isComplete
  obtain ⟨F,hF,hf,_⟩ := ContractingWith.exists_fixedPoint' hs hh hc hz (edist_ne_top _ _)
  exact ⟨F,(mem _).mp hF,hf.eq.symm⟩

end MultipleDecisions
