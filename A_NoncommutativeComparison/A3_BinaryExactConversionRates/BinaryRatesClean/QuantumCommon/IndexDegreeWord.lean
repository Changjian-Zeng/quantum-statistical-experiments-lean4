import QuantumCommon.IndexPath
import QuantumCommon.IndexDegreeFamily

/-! A single list of row labels and parameters realizes a joint diagonal reading
in every dimension. The list depends only on the requested coefficients. -/
noncomputable section
namespace QuantumCommon
open Matrix
open scoped Classical
variable {τ : Type}

private theorem indexDegree_edge {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (a z : ℝ) :
    edgeSeg (x * Real.exp z) y a =
      x * Real.exp (a * Real.log (y / x) + (1 - a) * z) := by
  have h := mul_pos hx (Real.exp_pos z)
  rw [edgeSeg, ite_eq_left (show 0 < x * Real.exp z ∧ 0 < y from ⟨h, hy⟩),
    Real.log_div hy.ne' h.ne', Real.log_mul hx.ne' (Real.exp_pos z).ne',
    Real.log_exp, Real.log_div hy.ne' hx.ne', mul_assoc, ← Real.exp_add]
  congr 2
  ring

private def indexDegree_atom {I : Type} (r : τ) (S : Finset τ) (s : τ → ℝ)
    (X : τ → I → ℝ) (i : I) : ℝ :=
  X r i * Real.exp (∑ t ∈ S, s t * Real.log (X t i / X r i))

private theorem indexDegree_atom_insert {I : Type} (r u : τ) (S : Finset τ) (hu : u ∉ S)
    (s : τ → ℝ) (hs : 0 < 1 - s u) (X : τ → I → ℝ) (hx : ∀ t i, 0 < X t i) :
    indexDegree_atom r (insert u S) s X = fun i =>
      edgeSeg (indexDegree_atom r S (fun t => s t / (1 - s u)) X i) (X u i) (s u) := by
  funext i
  unfold indexDegree_atom
  rw [Finset.sum_insert hu, indexDegree_edge (hx r i) (hx u i), Finset.mul_sum]
  have he (t : τ) : (1 - s u) * (s t / (1 - s u) * Real.log (X t i / X r i)) =
      s t * Real.log (X t i / X r i) := by
    rw [← mul_assoc, mul_div_cancel₀ _ hs.ne']
  simp only [he]

private theorem indexDegree_word_partial (r : τ) (S : Finset τ) (s : τ → ℝ)
    (hs : ∀ t, 0 ≤ s t) (hS : ∑ t ∈ S, s t < 1) :
    ∃ l : List (τ × Set.Icc (0:ℝ) 1),
      ∀ {I : Type} [Fintype I] [DecidableEq I] (X : τ → I → ℝ), (∀ t i, 0 < X t i) →
        IndexPath (fun t => diagLaw (X t)) r l (diagLaw (indexDegree_atom r S s X)) := by
  induction S using Finset.induction_on generalizing s with
  | empty =>
    refine ⟨[], fun X _ => ?_⟩
    rw [IndexPath]
    apply congrArg diagLaw
    funext i
    simp [indexDegree_atom]
  | @insert u S hu ih =>
    rw [Finset.sum_insert hu] at hS
    have hu' : s u < 1 :=
      (le_add_of_nonneg_right (Finset.sum_nonneg fun t _ => hs t)).trans_lt hS
    have hp := sub_pos.mpr hu'
    let f := fun t => s t / (1 - s u)
    have hf : ∑ t ∈ S, f t < 1 := by
      unfold f
      rw [← Finset.sum_div, div_lt_one hp]
      linarith
    obtain ⟨l,hl⟩ := ih f (fun t => div_nonneg (hs t) hp.le) hf
    refine ⟨(u, ⟨s u,hs u,hu'.le⟩) :: l, ?_⟩
    intro I instI decI X hx
    rw [IndexPath]
    refine ⟨_, hl X hx, 1, indexDegree_atom r S f X, X u, isUnit_one,
      (fun i => (mul_pos (hx r i) (Real.exp_pos _)).le), (fun i => (hx u i).le), ?_, ?_, ?_⟩
    · simp [pairField, diagLaw]
    · simp [pairField, diagLaw]
    · rw [indexDegree_atom_insert r u S hu s hp X hx]
      simp [operatorPath, pairField, diagLaw, f]

/-- Every nonnegative vector of total weight below one is realized by one list,
with an implicit residual weight on the anchor. -/
theorem indexDegree_word_of_sum [Fintype τ] (r : τ) (s : τ → ℝ)
    (hs : ∀ t, 0 ≤ s t) (hS : ∑ t, s t < 1) :
    ∃ l : List (τ × Set.Icc (0:ℝ) 1),
      ∀ {I : Type} [Fintype I] [DecidableEq I] (X : τ → I → ℝ), (∀ t i, 0 < X t i) →
        ∃ M, IndexPath (fun t => diagLaw (X t)) r l M ∧
          M.trace.re = indexDiagReading (X r) X s := by
  obtain ⟨l,hl⟩ := indexDegree_word_partial r Finset.univ s hs hS
  refine ⟨l, ?_⟩
  intro I instI decI X hx
  refine ⟨_, hl X hx, ?_⟩
  rw [diagLaw, trace_diagonal, ← Complex.ofReal_sum, Complex.ofReal_re]
  rfl

theorem indexDegree_word [Fintype τ] (r : τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : τ → ℝ, (∀ t, s t ∈ Set.Icc (0:ℝ) δ) →
      ∃ l : List (τ × Set.Icc (0:ℝ) 1),
        ∀ {I : Type} [Fintype I] [DecidableEq I] (X : τ → I → ℝ), (∀ t i, 0 < X t i) →
          ∃ M, IndexPath (fun t => diagLaw (X t)) r l M ∧
            M.trace.re = indexDiagReading (X r) X s := by
  have hp : 0 < (Fintype.card τ : ℝ) + 1 := by positivity
  refine ⟨1 / ((Fintype.card τ : ℝ) + 1), one_div_pos.mpr hp, fun s hs => ?_⟩
  apply indexDegree_word_of_sum r s (fun t => (hs t).1)
  refine (Finset.sum_le_sum (fun t _ => (hs t).2)).trans_lt ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_div_assoc, mul_one,
    div_lt_one hp]
  exact lt_add_one _

end QuantumCommon
