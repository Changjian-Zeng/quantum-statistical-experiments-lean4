import QuantumFlags.MeasureChannel

/-! Classical stochastic maps and the common coherent preparation. -/
noncomputable section
namespace QuantumFlags
open Matrix
open scoped ComplexOrder MatrixOrder

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

private theorem read_point (a : I → ℝ) (i : I) :
    (labelState a * labelPoint i).trace = (a i : ℂ) := by
  simp [labelState, labelPoint, trace, diag, mul_diagonal]

/-- Prepare an arbitrary family of states conditional on the input label. -/
theorem prepare_labels (a b : I → ℝ) (U V : Matrix O O ℂ) (W : I → Matrix O O ℂ)
    (hw : ∀ i, (W i).PosSemidef) (ht : ∀ i, (W i).trace = 1)
    (l : ∑ i, (a i : ℂ) • W i = U) (r : ∑ i, (b i : ℂ) • W i = V) :
    CommonChannel (labelState a) (labelState b) U V := by
  have total : (∑ i : I, labelPoint i) = 1 := by
    ext i j
    by_cases e : i = j <;> simp [Matrix.sum_apply, labelPoint, e, Matrix.one_apply]
  apply measure_prepare labelPoint W point_positive total hw ht
  · simpa only [read_point] using l
  · simpa only [read_point] using r

theorem stochastic_channel (a b : I → ℝ) (c d : O → ℝ) (p : I → O → ℝ)
    (hp : ∀ i o, 0 ≤ p i o) (mass : ∀ i, ∑ o, p i o = 1)
    (l : ∀ o, ∑ i, a i * p i o = c o) (r : ∀ o, ∑ i, b i * p i o = d o) :
    CommonChannel (labelState a) (labelState b) (labelState c) (labelState d) := by
  have mix (u : I → ℝ) (v : O → ℝ) (h : ∀ o, ∑ i, u i * p i o = v o) :
      (∑ i, (u i : ℂ) • labelState (p i)) = labelState v := by
    ext x y
    by_cases e : x = y
    · subst y
      simp [Matrix.sum_apply, labelState, ← Complex.ofReal_mul, ← Complex.ofReal_sum, h]
    · simp [Matrix.sum_apply, labelState, e]
  refine prepare_labels a b _ _ (fun i => labelState (p i)) ?_ ?_ (mix a c l) (mix b d r)
  · intro i
    exact PosSemidef.diagonal (fun o => by
      change (0 : ℂ) ≤ (p i o : ℂ)
      exact_mod_cast hp i o)
  · intro i
    simp [labelState, trace_diagonal, ← Complex.ofReal_sum, mass]

/-- The same coherent component is mixed into every conditional output. -/
private def conditionalState (i : Fin 5) : Matrix (Fin 5) (Fin 5) ℂ :=
  ((1 - eta : ℝ) : ℂ) • labelPoint i +
    ((eta / 2 : ℝ) : ℂ) • vecMulVec flagVector (star flagVector)

private theorem conditional_positive (i : Fin 5) : (conditionalState i).PosSemidef := by
  have h : (0 : ℂ) ≤ ((1 - eta : ℝ) : ℂ) := by
    exact_mod_cast (sub_nonneg.mpr eta_lt_one.le)
  have k : (0 : ℂ) ≤ ((eta / 2 : ℝ) : ℂ) := by
    exact_mod_cast (div_nonneg eta_pos.le (by norm_num : (0 : ℝ) ≤ 2))
  exact ((point_positive i).smul h).add ((posSemidef_vecMulVec_self_star flagVector).smul k)

private theorem conditional_trace (i : Fin 5) : (conditionalState i).trace = 1 := by
  have v : (vecMulVec flagVector (star flagVector)).trace = 2 := by
    norm_num [trace, diag, vecMulVec_apply, flagVector, Fin.sum_univ_succ, RCLike.star_def]
  rw [conditionalState, trace_add, trace_smul, trace_smul, point_trace, v]
  push_cast
  simp only [smul_eq_mul]
  ring

private theorem conditional_mix (u : Fin 4 → ℝ) (hu : ∑ i, u i = 1) :
    (∑ i, (labelLaw u i : ℂ) • conditionalState i) = target u := by
  have mass : ∑ i, labelLaw u i = 1 := by
    rw [Fin.sum_univ_succ]
    simp only [labelLaw, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum, hu]
    norm_num
  simp only [conditionalState, smul_add, Finset.sum_add_distrib]
  simp_rw [smul_comm (n := ((1 - eta : ℝ) : ℂ))]
  rw [← Finset.smul_sum, point_mixture, ← Finset.sum_smul, ← Complex.ofReal_sum,
    mass, Complex.ofReal_one, one_smul]
  rfl

theorem prepare_pair :
    CommonChannel (labelState (labelLaw P)) (labelState (labelLaw Q)) (target P) (target Q) :=
  prepare_labels _ _ _ _ conditionalState conditional_positive conditional_trace
    (conditional_mix P P_sum) (conditional_mix Q Q_sum)

end QuantumFlags
